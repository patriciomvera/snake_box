import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s32816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 1022418281623388198) (lf 155653)) (node (lf 103915728511117) (lf 837768490630152197) (lf 846767996390572070) (lf 103915728511117)) (node (lf 14564335817) (lf 119858981978166) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 1144016568389730362) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3227975) (lf 990906273875329104) (lf 1812045835)) (node (lf 101716973740197) (lf 113258623778880) (lf 8117504244514963456060) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 126459138850916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676909) (lf 1135033558256894016) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 3441003) (lf 8117360104038119899150) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 1080977167783411717) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748119) (lf 9371972904725949218860) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 9371972926716181774420) (lf 8121131093) (lf 8121131093))) (node (node (lf 8412526037914533249156) (lf 16643981317) (lf 7969822184643240591382) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 1117019160485757030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 8043699249423435006004) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1022398488803180558) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138823) (lf 3227943) (lf 1022431476434206768) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 1026919677798285317) (lf 8117423173124600873008) (lf 91277957943850287122169894)) (node (lf 8043708269824413548682) (lf 13690830912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 8855419042361449857082) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 666609717644263436) (lf 81000834017446539126980612)) (node (lf 65425170178103) (lf 131948912050183) (lf 972885278631592004) (lf 65425170178103)) (node (lf 6107586579) (lf 981879282806931500) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 8486466156383682871372) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270046982567772170) (lf 3219847) (lf 8117243013746342936596) (lf 1270046982567772170)) (node (lf 68723839311931) (lf 1080980466318344197) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426882133) (lf 119852807749678) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 9298239994716249522262) (lf 16443547829) (lf 16443547829))) (node (node (lf 1035927981061849222) (lf 94562295316485) (lf 738675008263716890) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 1144050653854679160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1576329145188270158) (lf 9298113875234985246772) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1148555360443678910) (lf 1022407285298987028) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1220741) (lf 3506485) (lf 1022421581634715708) (lf 1220741)) (node (lf 131953275011240) (lf 981884780365135877) (lf 846777891995222072) (lf 131953275011240)) (node (lf 130305886822541) (lf 126457528238156) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 1080976068271767616) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 3342681) (lf 792710507210866700) (lf 3288473613)) (node (lf 100617327796375) (lf 963882479369502796) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 7527109346167288709164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 9298276018015710412876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832607387) (lf 1105925) (lf 792714905257377812) (lf 14832607387)) (node (lf 12685058221) (lf 1080981567373705302) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189211) (lf 1035947767908483118) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130743) (lf 9371981942711529554020) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416524453) (lf 1116987273641295877) (lf 6936768495413189017636) (lf 12416524453)) (node (lf 1630279) (lf 138550008840236) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 9298276004821570879540) (lf 1810649) (lf 1810649)) (node (lf 3162371) (lf 1022420479572934678) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598021) (lf 3244349) (lf 1022424880303865918) (lf 598021)) (node (lf 12550824099) (lf 981886979388424197) (lf 8117540271112959230008) (lf 12550824099)) (node (lf 122609573945547) (lf 131955623329876) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194661) (lf 1080981565829988416) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3457381) (lf 936825695286984716) (lf 14161240211)) (node (lf 94298575369917379513745432) (lf 1135019265344110668) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002018649834406084) (lf 7822338316140471222316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 9298185947122674466894) (lf 2007267) (lf 2007267))) (node (node (lf 1351717) (lf 12214919222) (lf 8117450179329202356244) (lf 1351717)) (node (lf 140200551866551) (lf 1144034161046044762) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718605909) (lf 7600896326860307644468) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641107641) (lf 1022398488668962828) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1417261) (lf 116557158711342) (lf 7674728330355460833316) (lf 1417261)) (node (lf 1646665) (lf 102266661453876) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 8043744286519220420662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 1022435873004388378) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3326231) (lf 1130507971215212582) (lf 155655)) (node (lf 6936768500368374268044) (lf 98960341893127) (lf 7969849215037097885734) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 139650191573046) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 9371864826031473524794) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3375437) (lf 1022438076188426328) (lf 9597722763)) (node (lf 101716973625493) (lf 116557292929088) (lf 8191327249606954909756) (lf 101716973625493)) (node (lf 14027448525) (lf 139653278580836) (lf 14027448525) (lf 14027448525)) (node (lf 1957999) (lf 1135043453861691456) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 3285391) (lf 7674674275065304383502) (lf 117657878806662)) (node (lf 94905178115550791936065562) (lf 1144027563506122757) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415255) (lf 9372026947921477763116) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 9371981933915436531796) (lf 8389566517) (lf 8389566517))) (node (node (lf 30239724216359) (lf 16912523388) (lf 7305757412386998288406) (lf 30239724216359)) (node (lf 13624713411) (lf 1144040758250029158) (lf 13624713411) (lf 13624713411)) (node (lf 2072797) (lf 9371864822732938641460) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 846754801915494414) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204363) (lf 3440941) (lf 124806381764656) (lf 1204363)) (node (lf 62126769446959) (lf 1080962875676033076) (lf 7674737344151785357360) (lf 62126769446959)) (node (lf 51132727140421) (lf 14630469696) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205487591464) (lf 8855464078357723643962) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758734477) (lf 3473749) (lf 6493992581253686394892) (lf 13758734477)) (node (lf 93696104730989123407855654) (lf 136348502523968) (lf 8117540278809540624454) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 6862999537914772619308) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 9371927886321861476428) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 3441021) (lf 6936714443421567451156) (lf 12550627467)) (node (lf 35738221977645) (lf 1117009264881107028) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900403601361141784) (lf 139646432968750) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8121147495) (lf 8855464095949909688410) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825541159) (lf 918828890909671468) (lf 792718203792261146) (lf 3825541159)) (node (lf 117111747289283) (lf 11543101484) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 8855419039062914973748) (lf 14967038159) (lf 14967038159)) (node (lf 8523849849) (lf 846758100450377748) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 188423) (lf 3473719) (lf 1022425979681292348) (lf 188423)) (node (lf 1466419) (lf 1116992772206690358) (lf 855785091249979448) (lf 1466419)) (node (lf 8707854109071898132620) (lf 139651667968076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 981897974504865856) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 3473755) (lf 828739304229896204) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 981896878013235276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 8855274919476792344620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 8486457150283939741774) (lf 958563) (lf 958563))) (node (node (lf 1548429) (lf 112159246352389) (lf 828743702276407316) (lf 1548429)) (node (lf 1135011022429913260) (lf 1144031961552699397) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357961242) (lf 1144034160575987758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 9372063007504822370404) (lf 16577781975) (lf 16577781975))) (node (node (lf 3020251171) (lf 1144008871808172037) (lf 8117360116132747804708) (lf 3020251171)) (node (lf 98531217821732469624815622) (lf 12482723886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 8043618185729653817398) (lf 1859683) (lf 1859683)) (node (lf 3293443) (lf 1022431474689376278) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3375425) (lf 1022425980218163268) (lf 335897)) (node (lf 33538661834789) (lf 1080966174210916410) (lf 7231979464182001549372) (lf 33538661834789)) (node (lf 122609573945487) (lf 119861129461846) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 1026940568519524416) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801155093) (lf 3408231) (lf 6936642382528994508814) (lf 46732801155093)) (node (lf 101717107974313) (lf 1144026464598868044) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002017000365523092) (lf 8412643133699505373228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023651) (lf 9372026966613175435342) (lf 2023651) (lf 2023651))) (node (node (lf 88253503491431971867082756) (lf 1105984) (lf 972858890352525332) (lf 88253503491431971867082756)) (node (lf 17047216314) (lf 1080989263820882020) (lf 17047216314) (lf 17047216314)) (node (lf 1567320846287716436) (lf 9297996781644673400884) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1121531563521802424) (lf 1022408384273760268) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33538124849165) (lf 119855827861550) (lf 936838889426518052) (lf 33538124849165)) (node (lf 7047028807) (lf 116560312827956) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 9371981917422762115126) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 1022413883442593828) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3359011) (lf 1022438072832983078) (lf 286739)) (node (lf 8707709974640019669132) (lf 927840488345157684) (lf 8191345251910836518950) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 116560715481146) (lf 13758980291) (lf 13758980291)) (node (lf 1108012517094375590) (lf 9150512904345811009594) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13624270987) (lf 3539277) (lf 124809334554716) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 119855827861568) (lf 8117450202418946539582) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 136355548954736) (lf 16174948557) (lf 16174948557)) (node (lf 7584210991) (lf 9298086866831360507980) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 3391859) (lf 8191201123528620867598) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 963886877416013908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804116066455) (lf 981883680853491758) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582645) (lf 9298276022413756923988) (lf 16980582645) (lf 16980582645))) (node (node (lf 88859811084653856798556166) (lf 17046683655) (lf 7674701301061115166742) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 1144046255673950320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980353229) (lf 8855364995867386429492) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 1022425976594284558) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1022421581366280248) (lf 1597587)) (node (lf 62126769446957) (lf 1144013270325116980) (lf 936845486496284720) (lf 62126769446957)) (node (lf 100344827939109294114947140) (lf 16643981376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893003) (lf 9372026955618059157562) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3408215) (lf 738667311682322444) (lf 9961593089371192508422)) (node (lf 101717107957911) (lf 139646432968711) (lf 990906274210873424) (lf 101717107957911)) (node (lf 14698569923) (lf 7822230229749414133804) (lf 14698569923) (lf 14698569923)) (node (lf 7584161841) (lf 9371972922318135263308) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269909) (lf 3383707) (lf 7010510426915794632724) (lf 1269909)) (node (lf 11658630518499585720364) (lf 1144030862511161428) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 136903762043081) (lf 981897974504865838) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 9371981937213971415130) (lf 8523800663) (lf 8523800663))) (node (node (lf 7046766629) (lf 981879282806915077) (lf 855768598575562778) (lf 7046766629)) (node (lf 125907840344261) (lf 112161729380396) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612367) (lf 8855464075059188760628) (lf 140202699612367) (lf 140202699612367)) (node (lf 8523817025) (lf 1022431474555158548) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1237127) (lf 3309881) (lf 972880880249536572) (lf 1237127)) (node (lf 3959873587) (lf 1144014369970962486) (lf 882806689014251576) (lf 3959873587)) (node (lf 52232238784583) (lf 126457662455886) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 981901273039798336) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 3162463) (lf 8117423153333391573004) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1035940073407561804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 918828887084367916) (lf 121510330785989) (lf 121510330785989)) (node (lf 974931) (lf 8486466157483194499150) (lf 974931) (lf 974931))) (node (node (lf 990895282450497676) (lf 131950455947269) (lf 7674692292762348781588) (lf 990895282450497676)) (node (lf 69823350956091) (lf 1026940568519524357) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1144050653250650158) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295513) (lf 9298276032309361573990) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959775267) (lf 98964972404782) (lf 7231952429390097743908) (lf 3959775267)) (node (lf 127008023060679) (lf 14227767342) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 1080963973643763766) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 1022439171270885398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3490115) (lf 1022439174357893188) (lf 1384583)) (node (lf 33538930286613) (lf 1135009369739460666) (lf 855787290273235004) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 138552827412566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 1135026961187029056) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645083369476) (lf 3178857) (lf 6493947546356924235790) (lf 10182981059645083369476)) (node (lf 101717040857256) (lf 963883575726948357) (lf 101717040857256) (lf 101717040857256)) (node (lf 52232775721031) (lf 7896161321232462676012) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 8412679184486756958292) (lf 2056403) (lf 2056403))) (node (node (lf 99517413499043) (lf 14630838362) (lf 8117306065240637866006) (lf 99517413499043)) (node (lf 4362592317) (lf 1117018060974129252) (lf 4362592317) (lf 4362592317)) (node (lf 16980353243) (lf 954862082686713908) (lf 16980353243) (lf 16980353243)) (node (lf 1024123) (lf 1022420478901846028) (lf 1024123) (lf 1024123))) (node (node (lf 90673421238057828838834188) (lf 131950321729582) (lf 7010555472807673069606) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 126455917625396) (lf 5973352521) (lf 5973352521)) (node (lf 1062975421309026468) (lf 9372062982216054931510) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293455) (lf 1022421580024102948) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1022421580829409328) (lf 1138821)) (node (lf 34637904994319) (lf 963869282075574277) (lf 8117396151526836600880) (lf 34637904994319)) (node (lf 14698537163) (lf 131953878499386) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498697) (lf 9371900854828492554298) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3178833) (lf 6936642381429482881036) (lf 1155085)) (node (lf 9002857885867424645268) (lf 126452763508800) (lf 990896378606223422) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 139654620758136) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 8855392030659290234956) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155865) (lf 3539315) (lf 936826794798612494) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1026937272199315540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076770979996205891734) (lf 102258876825646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 8855419057754612645974) (lf 16980549861) (lf 16980549861))) (node (node (lf 819747502366670982) (lf 810742499852582956) (lf 8117540252421261557782) (lf 819747502366670982)) (node (lf 55530505183301) (lf 1135043454599921784) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 8412670159695316156468) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 1022439170734014478) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3309873) (lf 990893079735795768) (lf 172037)) (node (lf 91882494649641645491159056) (lf 918834384642424837) (lf 7010609525898806263864) (lf 91882494649641645491159056)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 954875276826345536) (lf 909387) (lf 909387))) (node (node (lf 13825597574) (lf 3211609) (lf 7674638245168773726220) (lf 13825597574)) (node (lf 101717107859607) (lf 927853682484691020) (lf 999920070535397468) (lf 101717107859607)) (node (lf 51133264076869) (lf 8855247897879028072492) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507191877809) (lf 9371981929517390020684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094669) (lf 3506559) (lf 7674638249566820237332) (lf 10403094669)) (node (lf 139100906021045) (lf 1026938369496236037) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711885001) (lf 1080980466318344238) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 9372063002007264231514) (lf 7986667575) (lf 7986667575))) (node (node (lf 11342766245) (lf 1035922481221517356) (lf 6936723459416915230756) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 119858310889516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967054545) (lf 9150620987438333214772) (lf 14967054545) (lf 14967054545)) (node (lf 8389533761) (lf 137998642249748) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 335879) (lf 3440955) (lf 999902478013808700) (lf 335879)) (node (lf 12148170899) (lf 918836587491065914) (lf 8191246182614638837816) (lf 12148170899)) (node (lf 52232104501263) (lf 139651802185806) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 1117009263874179136) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 3514795) (lf 8191237151226128269324) (lf 10403111059)) (node (lf 66524279136309) (lf 1117004865827602437) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 1080958476085624876) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 8855419053356566134862) (lf 679987) (lf 679987))) (node (node (lf 11208532131) (lf 1089582) (lf 846758100785922068) (lf 11208532131)) (node (lf 34638576148527) (lf 1117012562409111557) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224362949183415074970) (lf 9297978767246163886132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121032761) (lf 9372081028500401651824) (lf 8121032761) (lf 8121032761))) (node (node (lf 11611234443) (lf 9060220974) (lf 8117414159328276348964) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 16643981358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 9298077847537477845046) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 1022420479841370138) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646761) (lf 3293509) (lf 1022438074980466758) (lf 1646761)) (node (lf 93091568025198314593337380) (lf 1144016568994218042) (lf 7969885255928744820796) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 1117018059967332416) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295670933) (lf 3309929) (lf 8117315068041846112270) (lf 14295670933)) (node (lf 136351858458792) (lf 981897977524863054) (lf 136351858458792) (lf 136351858458792)) (node (lf 65427317907527) (lf 8043744281021662281772) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056518695862450) (lf 9371927890719907987540) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 125906229469349) (lf 15436144742) (lf 8117360108436166410262) (lf 125906229469349)) (node (lf 35738222010417) (lf 1144039658604183652) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103053766861) (lf 1080962874132135988) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 1022435872064864268) (lf 2072827) (lf 2072827))) (node (node (lf 95119232770189) (lf 138547391594542) (lf 7010591501604692099110) (lf 95119232770189)) (node (lf 14027399367) (lf 139650057355316) (lf 14027399367) (lf 14027399367)) (node (lf 65428391796839) (lf 981886979388473402) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277077) (lf 1022435873675477028) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 846767996055027750) (lf 286725)) (node (lf 130304812916909) (lf 837768495797583924) (lf 7231979452087373643814) (lf 130304812916909)) (node (lf 972891882211819716) (lf 131953610063926) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 108203214782563847118798918) (lf 8043699252721969889338) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885787659) (lf 3260743) (lf 1022438075651555408) (lf 2885787659)) (node (lf 101716973740181) (lf 113258757996608) (lf 8191291220809935880252) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 131956697071716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484301) (lf 1144040757645852736) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 792711606722494478) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 1117005966346223694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 8855473077860397006892) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 8855473099850629562452) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113556504708) (lf 16644087928) (lf 8117396137233185439766) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1135033558256893959) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 8412634130898297126964) (lf 1810645) (lf 1810645)) (node (lf 8389501021) (lf 1022399588314824718) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1204359) (lf 3309863) (lf 1022435874480783408) (lf 1204359)) (node (lf 1450033) (lf 1026919680013271092) (lf 7674728336952530599984) (lf 1450033)) (node (lf 1679437) (lf 13825065024) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 9150566947541339553850) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 6493929530858903093260) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 131950455947328) (lf 8191345268403510935620) (lf 31339772698647)) (node (lf 14430150867) (lf 1080958476085477420) (lf 14430150867) (lf 14430150867)) (node (lf 16175194319) (lf 8412697194487219961932) (lf 16175194319) (lf 16175194319))) (node (node (lf 1270064574753816586) (lf 3375485) (lf 675621314945531924) (lf 1270064574753816586)) (node (lf 33539064504365) (lf 1080980467727859796) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691760790363645214744) (lf 125351036977198) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443416757) (lf 9298276023513268551766) (lf 16443416757) (lf 16443416757))) (node (node (lf 1384489) (lf 94566925991980) (lf 6789194537325686030362) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1144052852743716988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070935) (lf 9371900851529957670964) (lf 14967070935) (lf 14967070935)) (node (lf 1148555360443547838) (lf 1022408384810631188) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1351813) (lf 3522869) (lf 882808887701962812) (lf 1351813)) (node (lf 16107577516) (lf 1026920777309929477) (lf 7305766438277950718008) (lf 16107577516)) (node (lf 8707854109071898132676) (lf 131955086458956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 1117004865827602496) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957261) (lf 3359067) (lf 7231952416195958210572) (lf 5435957261)) (node (lf 105015642742935) (lf 963882479503720524) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 7600896322462261133356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919390896) (lf 9372062994310682837068) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220749) (lf 94567060045829) (lf 7231952420594004721684) (lf 1220749)) (node (lf 139100905971885) (lf 1117010363385823237) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909905995) (lf 1080983764853276718) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783975) (lf 9298240002412830916708) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416589993) (lf 1116987274514333740) (lf 7231916400593078714404) (lf 12416589993)) (node (lf 56630687948871) (lf 139649520484396) (lf 56630687948871) (lf 56630687948871)) (node (lf 1810641) (lf 9372062981116543303732) (lf 1810641) (lf 1810641)) (node (lf 3195139) (lf 1022421579084578838) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3277117) (lf 1022431477373730878) (lf 204817)) (node (lf 12550824083) (lf 981886982274367546) (lf 8191327247407931654200) (lf 12550824083)) (node (lf 122609573945543) (lf 136353669906516) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 1117010363385823296) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 972854492306014220) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 1144026463994478597) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8117540287063797563540) (lf 8855355984270085161004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007251) (lf 9371972923417646891086) (lf 2007251) (lf 2007251))) (node (node (lf 55528894275619) (lf 12483354682) (lf 891794097059708948) (lf 55528894275619)) (node (lf 12819316918) (lf 1144034161180262490) (lf 12819316918) (lf 12819316918)) (node (lf 68725718605901) (lf 7822257255745224917044) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905708437720) (lf 1022399588180606988) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 33538393350181) (lf 117656804573230) (lf 7969876235535350530084) (lf 33538393350181)) (node (lf 4899528773) (lf 12080119860) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 9150566945342316298294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 1022438072027676698) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 1022424878693253158) (lf 155659)) (node (lf 8707709976289488486564) (lf 98965106720820) (lf 8117423167627042734118) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 12482773050) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 8043708259921224646714) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403029131) (lf 3440973) (lf 1022439175700070488) (lf 10403029131)) (node (lf 134702591025317) (lf 117656804573248) (lf 972880880585080892) (lf 134702591025317)) (node (lf 132505178595533) (lf 131956831289446) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 1144050653250650176) (lf 7584211047) (lf 7584211047))) (node (node (lf 117659959222406) (lf 3441009) (lf 8191183109130111352846) (lf 117659959222406)) (node (lf 94905178124557991190806554) (lf 1144027563976278094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631447) (lf 9372062976718496792620) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 9150666041026793046100) (lf 7852564565) (lf 7852564565))) (node (node (lf 30239724199971) (lf 16912539772) (lf 7969840199041750106134) (lf 30239724199971)) (node (lf 14161584323) (lf 1135039055815114757) (lf 14161584323) (lf 14161584323)) (node (lf 139103053717709) (lf 8043708256622689763380) (lf 139103053717709) (lf 139103053717709)) (node (lf 1139548161054703836) (lf 1022420479036063758) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335435) (lf 3457325) (lf 846777891659677752) (lf 1335435)) (node (lf 35737416605737) (lf 1116991671687872517) (lf 7969930285327948841008) (lf 35737416605737)) (node (lf 44535388872717) (lf 15301640256) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 9150611983537613340730) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918828891447050372) (lf 3490133) (lf 7231862344203410636812) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 138547391594560) (lf 8191345269503022563398) (lf 93696104730989123407855638)) (node (lf 14698602707) (lf 810742495222071340) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 8486529206778466173004) (lf 1974385) (lf 1974385))) (node (node (lf 14698111115) (lf 3473789) (lf 738671709728833556) (lf 14698111115)) (node (lf 68723839311925) (lf 1135023663256404052) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564384981) (lf 981896874993221678) (lf 14564384981) (lf 14564384981)) (node (lf 8121147479) (lf 9150612001129799385178) (lf 8121147479) (lf 8121147479))) (node (node (lf 7046766631) (lf 927836086473162757) (lf 6936804518712649908250) (lf 7046766631)) (node (lf 125907840311491) (lf 98967589650476) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 9150566944242804670516) (lf 17114587351) (lf 17114587351)) (node (lf 8523849841) (lf 1022420479438716948) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 319495) (lf 3522871) (lf 1130512370738184252) (lf 319495)) (node (lf 3691421747) (lf 1135007170581987382) (lf 7674728341350577111096) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 116562057658446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 1080977167783411776) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 3490139) (lf 7010609501709550452748) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1026932871938015237) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400518164) (lf 9150422824656682041388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 8855392031758801862734) (lf 958547) (lf 958547))) (node (node (lf 1810573) (lf 116557292929029) (lf 7010609506107596963860) (lf 1810573)) (node (lf 1564735) (lf 1144031962022789206) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1080989262411497518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 9372081021903331885156) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959791659) (lf 1144008872278605868) (lf 8191147092427720228900) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 524334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 918834384642506806) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 1022435872735952918) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3408193) (lf 1022431477776384068) (lf 598041)) (node (lf 33538661834773) (lf 1116994970222804997) (lf 7674701321951836094524) (lf 33538661834773)) (node (lf 122609439662223) (lf 125358687682646) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 1035947767908483136) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 3424615) (lf 7674512145478718750734) (lf 10182836929063844724740)) (node (lf 136901614297269) (lf 954876376337989637) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002018649834291348) (lf 8486430109994477797420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023635) (lf 9372062995410194464846) (lf 2023635) (lf 2023635))) (node (node (lf 88255274378863047984037892) (lf 13691314252) (lf 8191345242015231868948) (lf 88255274378863047984037892)) (node (lf 17047216310) (lf 1080989263955099748) (lf 17047216310) (lf 17047216310)) (node (lf 1567320846287667276) (lf 9371783757939645825076) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 136905708208312) (lf 1022413881831981068) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 90671650296583557193433100) (lf 125353251864622) (lf 8191345250811324891172) (lf 90671650296583557193433100)) (node (lf 5436416069) (lf 117659824472116) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 9298239977124063477814) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 1022418281489170468) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3424547) (lf 124805710676006) (lf 548883)) (node (lf 8707709976289488437388) (lf 954862082686615557) (lf 6936804530807277813808) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 119859250413626) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 9371873833230728282170) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3408207) (lf 124809468772446) (lf 11476885643)) (node (lf 9002857885867424759956) (lf 125351036977157) (lf 8117459209618201296958) (lf 9002857885867424759956)) (node (lf 16174948553) (lf 138554572243056) (lf 16174948553) (lf 16174948553)) (node (lf 8523735143) (lf 7896161338824648720460) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 3424627) (lf 8117423154432903200782) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 963886877550231636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571270) (lf 1026919677798285358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 9372062998708729348180) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120682653817520134) (lf 17046757502) (lf 8117459187627968741398) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1144046255204073479) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9150512901047276126260) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1022431474152505358) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3457327) (lf 1022424879901212728) (lf 1597603)) (node (lf 62125695672337) (lf 1144013270459334708) (lf 8117540266714912718896) (lf 62125695672337)) (node (lf 100344827885064449117683724) (lf 16912449600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 892971) (lf 9298276008120105762874) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 3424599) (lf 7010510422517748121612) (lf 81605370723237347941498886)) (node (lf 105015777091751) (lf 139647037456448) (lf 999913473465630800) (lf 105015777091751)) (node (lf 14698569875) (lf 8043591158634331406380) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 8855473095452583051340) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269901) (lf 3408255) (lf 747678908983590932) (lf 1269901)) (node (lf 11658900736126696718380) (lf 1144030862041055239) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14564368585) (lf 1026933971449659438) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 9298239996915272777818) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825606697) (lf 981879285692973100) (lf 936833391868379162) (lf 3825606697)) (node (lf 125908377215173) (lf 113261241024556) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202699579599) (lf 9150611980239078457396) (lf 140202699579599) (lf 140202699579599)) (node (lf 8523751489) (lf 1022435872601735188) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1368199) (lf 3326265) (lf 1022435875286089788) (lf 1368199)) (node (lf 12282405043) (lf 102258876825605) (lf 7674737348549831868472) (lf 12282405043)) (node (lf 44535523106831) (lf 131955220676686) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 1026937269984591936) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 3277151) (lf 855760901994168332) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1035940073541779532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 954857684640202796) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 8855401038958056620110) (lf 974899) (lf 974899))) (node (node (lf 1335331) (lf 139647037456389) (lf 7969840197942238478356) (lf 1335331)) (node (lf 35738356211759) (lf 1035947769988956250) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029675210) (lf 1144052852273938478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295481) (lf 9372063008604333998182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959775243) (lf 102263507337262) (lf 8117396144929766834212) (lf 3959775243)) (node (lf 127008023044291) (lf 14630469678) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1116992771199598646) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 124804636934166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3178821) (lf 124807723941956) (lf 1646727)) (node (lf 31339638464533) (lf 1144016568389681157) (lf 7969876248729490063420) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 139652339056726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 1144034160575987776) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645284720644) (lf 3211625) (lf 6936714440123032567822) (lf 10182981059645284720644)) (node (lf 136351858475188) (lf 963883579015348302) (lf 136351858475188) (lf 136351858475188)) (node (lf 65427317923927) (lf 8855392013067104190508) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859795) (lf 8486466160781729382484) (lf 1859795) (lf 1859795))) (node (node (lf 125906229436579) (lf 15301640197) (lf 7674593214670058078230) (lf 125906229436579)) (node (lf 35738356228145) (lf 1135032459349426276) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810651) (lf 981883680853590068) (lf 1810651) (lf 1810651)) (node (lf 1040507) (lf 1022424876948422668) (lf 1040507) (lf 1040507))) (node (node (lf 90673421238059478307602444) (lf 131950455947310) (lf 7674638259462424887334) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 131953475846196) (lf 7047094345) (lf 7047094345)) (node (lf 1099004218327990436) (lf 9372080996614564446262) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178773) (lf 1022424878559035428) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1022424879364341808) (lf 1204357)) (node (lf 25841409253391) (lf 981883680853491717) (lf 8191183127821809025072) (lf 25841409253391)) (node (lf 13893197963) (lf 136351925076026) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 8043744288718243676218) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3211601) (lf 7231790286609372577804) (lf 42334217707533)) (node (lf 1499191) (lf 126452897726528) (lf 7969930296323065118788) (lf 1499191)) (node (lf 6107603027) (lf 139654889193596) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 9150539935839179931724) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 3252619) (lf 8191345238716696985614) (lf 1269787)) (node (lf 1548349) (lf 1026937272333533268) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 1144016568389681198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 9150566962934502342742) (lf 16980549845) (lf 16980549845))) (node (node (lf 1035920284480454790) (lf 810742499986800684) (lf 972859989864153110) (lf 1035920284480454790)) (node (lf 55531042054213) (lf 1144050653250650117) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364418639) (lf 8486457135990288580660) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388927) (lf 124804100063246) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 303109) (lf 3375413) (lf 124806918635576) (lf 303109)) (node (lf 91882494649641645356941328) (lf 918834388467810358) (lf 7969840217733447778360) (lf 91882494649641645356941328)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 981896874993221696) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3227993) (lf 7969786150348663422988) (lf 1140973581)) (node (lf 135802102669479) (lf 954875276826345477) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076821) (lf 9297969755648862617644) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057660081) (lf 9150666036628746534988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684845205) (lf 3539327) (lf 7969786154746709934100) (lf 12684845205)) (node (lf 12685107373) (lf 1026938371845161046) (lf 12685107373) (lf 12685107373)) (node (lf 1117012018962530504) (lf 1117009263874179118) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17114800375) (lf 9372081016405773746266) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879653543) (lf 1080958476085460997) (lf 7010510435711887654948) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 125355869110316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 9371981916323250487348) (lf 1827033) (lf 1827033)) (node (lf 8121098305) (lf 1022407285433204758) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 139269) (lf 3473723) (lf 103361073143868) (lf 139269)) (node (lf 12550856883) (lf 927843786880041018) (lf 8117504242315940200504) (lf 12550856883)) (node (lf 100949364644900102929465414) (lf 117661971955796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 1135023662652096576) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3375461) (lf 891789699013197836) (lf 12013723795)) (node (lf 66524816023607) (lf 1117004866700378188) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 1116987273641459756) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395718072385586) (lf 9150566958536455831630) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476967587) (lf 1105966) (lf 8117423157731438084116) (lf 11476967587)) (node (lf 69823216705591) (lf 1135026961791287386) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 9371765743541136310324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8120901689) (lf 9372081032898448162936) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550758563) (lf 112159112134702) (lf 8191201135623248773156) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 16912449582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 8855364996966898057270) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1022424877887946778) (lf 3293449) (lf 3293449)))) (node (node (node (lf 109962438164612) (lf 3342661) (lf 1022439174492110918) (lf 109962438164612)) (node (lf 93091568025198314593337364) (lf 112155286831109) (lf 8117459208518689669180) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 136354072559706) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 1144039658134208576) (lf 16175177901) (lf 16175177901))) (node (node (lf 954862087049461892) (lf 3342697) (lf 6789194530728616263694) (lf 954862087049461892)) (node (lf 1531963) (lf 1026933971449659397) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 8855419034664868462636) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8486529211176512684116) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 16107044869) (lf 792716004769005590) (lf 125906229502117)) (node (lf 4362575929) (lf 1144039658738401380) (lf 4362575929) (lf 4362575929)) (node (lf 14832853197) (lf 1135006070465888308) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 1022438071088152588) (lf 2089211) (lf 2089211))) (node (node (lf 103915728511141) (lf 138547525812270) (lf 7231952430489609371686) (lf 103915728511141)) (node (lf 14564270279) (lf 102266795671606) (lf 14564270279) (lf 14564270279)) (node (lf 61029942616103) (lf 1080966172667019322) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293461) (lf 1022438072698765348) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 1130506871703568422) (lf 548869)) (node (lf 103915460010125) (lf 98960341893125) (lf 7305766428382346068006) (lf 103915460010125)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 8855355991966666555450) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812062219) (lf 3293511) (lf 1022439175163199568) (lf 1812062219)) (node (lf 103916265447589) (lf 116553870213125) (lf 936852083566051388) (lf 103916265447589)) (node (lf 12396716465226540187664) (lf 136354743648356) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980484269) (lf 1135039055815114816) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777044238822162438) (lf 3506539) (lf 7010591488410552565774) (lf 10256777044238822162438)) (node (lf 94905178124558541550665754) (lf 1135020364721520718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881943) (lf 9371981911925203976236) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 9150621005030519259220) (lf 8389566565) (lf 8389566565))) (node (node (lf 8412526040113757855876) (lf 16644104312) (lf 8191183113528157863958) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 1135033558995271782) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353229) (lf 8855355988668131672116) (lf 16980353229) (lf 16980353229)) (node (lf 8389500989) (lf 1022407284896333838) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335431) (lf 3326247) (lf 990888681689284656) (lf 1335431)) (node (lf 35737416622125) (lf 1080962874132037637) (lf 8117450194722365145136) (lf 35737416622125)) (node (lf 51132458688581) (lf 14227767360) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807456308923179341512744) (lf 9298140900131284402234) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3391829) (lf 675616916899020812) (lf 11610988683)) (node (lf 34638307581975) (lf 136347495432197) (lf 8117504250012521594950) (lf 34638307581975)) (node (lf 14698586323) (lf 1135001672419229740) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 8855419052257054507084) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 3391869) (lf 6493947549655459119124) (lf 12550627475)) (node (lf 68723570860085) (lf 1080980467862077524) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048106303450790821912) (lf 131948912050222) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023543) (lf 9372062999808240975958) (lf 2023543) (lf 2023543))) (node (node (lf 2751782949) (lf 94567060209708) (lf 7674638252865355120666) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 1144052852273938439) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967070927) (lf 8043744285419708792884) (lf 14967070927) (lf 14967070927)) (node (lf 1148555359906676926) (lf 1022413882368851988) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1613957) (lf 3408183) (lf 1022424880169648188) (lf 1613957)) (node (lf 16107577512) (lf 1035927978913873974) (lf 7674701319752812838968) (lf 16107577512)) (node (lf 8117504253868195217548) (lf 136353133035596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 1135019264605519936) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3391835) (lf 7674674273965792755724) (lf 5436219409)) (node (lf 135802505322647) (lf 981896874993221637) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632852) (lf 7822257251347178405932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124760752) (lf 9372081008709192351820) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1548437) (lf 98965106622469) (lf 7969822183543728963604) (lf 1548437)) (node (lf 16980091061) (lf 1117010364392734806) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 1117012562409111598) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783959) (lf 9372026978707803340900) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400875) (lf 1135001673023848492) (lf 7305703376888051138596) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 12080021550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1777873) (lf 9372080995515052818484) (lf 1777873) (lf 1777873)) (node (lf 3227907) (lf 1022424877619511318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335889) (lf 3309885) (lf 1022439173955239998) (lf 335889)) (node (lf 1482805) (lf 1080966172666970117) (lf 8191345261806441168952) (lf 1482805)) (node (lf 131405666967751) (lf 138552693194836) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194637) (lf 1135024762163740736) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3539301) (lf 8191345237617185357836) (lf 1220629)) (node (lf 94300641436780481776779288) (lf 1144026464464650316) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 9003002018649834406036) (lf 9150503889449974857772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007219) (lf 8855473096552094679118) (lf 2007219) (lf 2007219))) (node (node (lf 55528894308389) (lf 524293) (lf 8117504222524730900500) (lf 55528894308389)) (node (lf 139650796044470) (lf 1035953267681312868) (lf 139650796044470) (lf 139650796044470)) (node (lf 68725718556749) (lf 8043618184630142189620) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905708437688) (lf 1022401787203895308) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 26941055082509) (lf 119852807602181) (lf 8117450188125295378468) (lf 26941055082509)) (node (lf 5436416071) (lf 112162266251316) (lf 5436416071) (lf 5436416071)) (node (lf 107598382910851810972958756) (lf 9298140897932261146678) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260685) (lf 124804905369626) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 1022431475763118118) (lf 286731)) (node (lf 8707655931444491223180) (lf 918833285130780677) (lf 936839988938145830) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 112162668904506) (lf 6107521035) (lf 6107521035)) (node (lf 1108016365720846534) (lf 8412643141396086767674) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403045515) (lf 3457357) (lf 124809066119256) (lf 10403045515)) (node (lf 134702591025301) (lf 119852807749637) (lf 8191345264005464424508) (lf 134702591025301)) (node (lf 16174948559) (lf 136354877866086) (lf 16174948559) (lf 16174948559)) (node (lf 8523751535) (lf 1144052852273938496) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870385950048390) (lf 3482023) (lf 7969840194643703595022) (lf 963870385950048390)) (node (lf 105016045559979) (lf 1144027564110495822) (lf 105016045559979) (lf 105016045559979)) (node (lf 118211661586583) (lf 9372080991117006307372) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 9298239993616737894484) (lf 7852564533) (lf 7852564533))) (node (node (lf 56628540203047) (lf 17046683653) (lf 8117414151631694954518) (lf 56628540203047)) (node (lf 13624729795) (lf 1135039056553410672) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 8412643138097551884340) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703804) (lf 1022421578547707918) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3506477) (lf 1022420481854636088) (lf 1597579)) (node (lf 62125695672361) (lf 1116991672560844852) (lf 8117504237917893689392) (lf 62125695672361)) (node (lf 51132727140365) (lf 15435874368) (lf 51132727140365) (lf 51132727140365)) (node (lf 893027) (lf 9371972912422530613306) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3539285) (lf 8117306059743079727116) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 138547525812288) (lf 972891875701358672) (lf 93696104730988573316399126)) (node (lf 14430134467) (lf 7527082324569524437036) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913489) (lf 8855464088253328293964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698373275) (lf 3506557) (lf 6494001592850987663380) (lf 14698373275)) (node (lf 68723839311917) (lf 1135023663390621780) (lf 68723839311917) (lf 68723839311917)) (node (lf 136903762043093) (lf 1135019264605519918) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147447) (lf 9371972930014716657754) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288670245) (lf 954857684640038917) (lf 8117396139432208695322) (lf 3288670245)) (node (lf 125908377182403) (lf 102266124582956) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587343) (lf 9371927873127721943092) (lf 17114587343) (lf 17114587343)) (node (lf 8523849793) (lf 1022424877485293588) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 581639) (lf 3178809) (lf 936852083230507068) (lf 581639)) (node (lf 3959857203) (lf 1135007170716205110) (lf 7969876246530466807864) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 117661569302606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 1144027563506122816) (lf 1941675) (lf 1941675))) (node (node (lf 5570207763) (lf 3539291) (lf 8117414146134136815628) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1026932874152804428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 9297996777246626889772) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 9150539936938691559502) (lf 1007735) (lf 1007735))) (node (node (lf 1810621) (lf 117656804573189) (lf 7231970434992514236436) (lf 1810621)) (node (lf 35738356244535) (lf 1144031961552699399) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 1135039055815114798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577650871) (lf 9298240003512342544486) (lf 16577650871) (lf 16577650871))) (node (node (lf 3020251147) (lf 1144008871808172039) (lf 792723701350400036) (lf 3020251147)) (node (lf 118210990497987) (lf 13690830894) (lf 118210990497987) (lf 118210990497987)) (node (lf 843875) (lf 954863182198341686) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 1022438071759241238) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 1022435875822960708) (lf 79791760605869320014184452)) (node (lf 29140480991253) (lf 1116994971095728186) (lf 7969849227131725791292) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 131955757547606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 1080983764853276736) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 3457383) (lf 6493929531958414721038) (lf 10182981044251920580612)) (node (lf 136901614297257) (lf 954876379626373198) (lf 136901614297257) (lf 136901614297257)) (node (lf 1761367) (lf 9150512896649229615148) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 9372081009808703979598) (lf 2023603) (lf 2023603))) (node (node (lf 88255274414891845003001860) (lf 13825531982) (lf 990873288862040084) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 1117018059967332357) (lf 139650796044470) (lf 139650796044470)) (node (lf 14832853205) (lf 918833285130879028) (lf 14832853205) (lf 14832853205)) (node (lf 136905573990584) (lf 1022418279878557708) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 90673421238059478307651620) (lf 125353386082350) (lf 990882084955062308) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 119858847760436) (lf 5973286981) (lf 5973286981)) (node (lf 1099008066820260036) (lf 9372026953419035902006) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 846766896543399972) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3457315) (lf 846773493613166640) (lf 548899)) (node (lf 34637904994343) (lf 954862085975212084) (lf 7231952435987167510576) (lf 34637904994343)) (node (lf 13758980235) (lf 125356808634426) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 8855392020763685584954) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3440975) (lf 6493893502061884063756) (lf 13624369291)) (node (lf 9002839869819446395028) (lf 125353251864640) (lf 8117504245614475083838) (lf 9002839869819446395028)) (node (lf 1080978823360118984) (lf 139654083887216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7449927759) (lf 8412670172889455689804) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 3473779) (lf 8117459183229922230286) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 981901273039798277) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191327264458147414166) (lf 1080962874132037678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114389) (lf 9372081013107238862932) (lf 16712114389) (lf 16712114389))) (node (node (lf 88859811120685952419553286) (lf 94566925844524) (lf 8117504223624242528278) (lf 88859811120685952419553286)) (node (lf 55530505150531) (lf 1144046255808168048) (lf 55530505150531) (lf 55530505150531)) (node (lf 52232909938767) (lf 9298086853637220974644) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 1022435872199081998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 1022431476971077688) (lf 7158066364012550996100)) (node (lf 62126769446929) (lf 100064484130870) (lf 990888682024828976) (lf 62126769446929)) (node (lf 100344827939107644646129676) (lf 17046683712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 9372062984415078187066) (lf 909411) (lf 909411))) (node (node (lf 9597698182) (lf 3473751) (lf 747674510937079820) (lf 9597698182)) (node (lf 105015777091735) (lf 927853678659469317) (lf 8191345279398627213400) (lf 105015777091735)) (node (lf 8043744303020015894674) (lf 8412526040109193527340) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7583965233) (lf 9150621000632472748108) (lf 7583965233) (lf 7583965233))) (node (node (lf 1548443) (lf 3441023) (lf 6789194534027151147028) (lf 1548443)) (node (lf 103916399665325) (lf 1144030862645379156) (lf 103916399665325) (lf 103916399665325)) (node (lf 16711885013) (lf 1035941170838618158) (lf 16711885013) (lf 16711885013)) (node (lf 7986798679) (lf 9372026973210245202010) (lf 7986798679) (lf 7986798679))) (node (node (lf 7046832169) (lf 1026915279751708677) (lf 6494001601647080685604) (lf 7046832169)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144036915530088654) (lf 9371972909123995729972) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 8389599345) (lf 1022438071625023508) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1630343) (lf 3359035) (lf 990895278759051324) (lf 1630343)) (node (lf 12550840499) (lf 102263507386426) (lf 7969885253729721565240) (lf 12550840499)) (node (lf 61029271347279) (lf 136353267253326) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958059) (lf 1035944469373550656) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 3318163) (lf 7674728317161321299980) (lf 12013707411)) (node (lf 1515577) (lf 1080976068271767557) (lf 1515577) (lf 1515577)) (node (lf 121510599237829) (lf 981879282807078956) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 9150548944137946316878) (lf 811091) (lf 811091))) (node (node (lf 2617548835) (lf 11543085061) (lf 8117414150532183326740) (lf 2617548835)) (node (lf 69823350956087) (lf 1080983764853276677) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675162) (lf 7822239241346715402292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440164409) (lf 9372081023002843512934) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11611234467) (lf 102263641554990) (lf 828752498369429540) (lf 11611234467)) (node (lf 127008023109831) (lf 15301640238) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1135007169977516086) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 1022407285701640218) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3195205) (lf 1022431477910601798) (lf 1384581)) (node (lf 33538661720085) (lf 1144016568860000314) (lf 8117450201319434911804) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 125358956118106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 1035953265466703936) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925139) (lf 3228009) (lf 738668411193950222) (lf 12147925139)) (node (lf 1116994424628740264) (lf 981897974504865797) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232775720983) (lf 9150539918246993887276) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 9150548947436481200212) (lf 1859763) (lf 1859763))) (node (node (lf 99517413531813) (lf 15301910628) (lf 7674638250666331865110) (lf 99517413531813)) (node (lf 4362592313) (lf 1135032459483644004) (lf 4362592313) (lf 4362592313)) (node (lf 139103053766869) (lf 1026919677798383668) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007707) (lf 1022425976460066828) (lf 1007707) (lf 1007707))) (node (node (lf 97318390292645) (lf 136348368306222) (lf 8117360117232259432486) (lf 97318390292645)) (node (lf 7047159881) (lf 136351522422836) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 918836583665762362) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195157) (lf 1022425978070679588) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 882802292242808880) (lf 1335429)) (node (lf 34637770711055) (lf 981883683739484212) (lf 828759095439196208) (lf 34637770711055)) (node (lf 14698504387) (lf 138550948364346) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 9371909862027747311674) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652990688889487364) (lf 3244369) (lf 7674512144379207122956) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 131948912050181) (lf 8191291225207982391364) (lf 34638441930791)) (node (lf 6107619411) (lf 810742494416715820) (lf 6107619411) (lf 6107619411)) (node (lf 7449731119) (lf 9298113888429124780108) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738707987) (lf 3449251) (lf 6493929535256949604372) (lf 50031738707987)) (node (lf 35738222026805) (lf 1035944471454072916) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798001593970114710) (lf 112155286831150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 9298140915524447191126) (lf 16980549813) (lf 16980549813))) (node (node (lf 8486322021408760414342) (lf 837764097616855084) (lf 8191345243114743496726) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 1144050653720461432) (lf 55531042086981) (lf 55531042086981)) (node (lf 1576312102422495310) (lf 8855392017465150701620) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 140204310257855) (lf 1022399588717477908) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 565253) (lf 3424565) (lf 138001058168888) (lf 565253)) (node (lf 132503030833321) (lf 927841587856785462) (lf 8117414170323392626744) (lf 132503030833321)) (node (lf 114912724033677) (lf 119860458373196) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 1026932871938015296) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 3277145) (lf 8117360102938608271372) (lf 3288473615)) (node (lf 135802102669463) (lf 954875280114745420) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 9371756731943835041836) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990160) (lf 9298239989218691383372) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12684845197) (lf 3277185) (lf 8117360107336654782484) (lf 12684845197)) (node (lf 139100906021037) (lf 1035945571099918422) (lf 139100906021037) (lf 139100906021037)) (node (lf 1794139) (lf 1144030862041055278) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 8855473108646722584676) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416524455) (lf 1080958477495304236) (lf 747687705076613156) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 131952938975276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 9150666023434607001652) (lf 1827025) (lf 1827025)) (node (lf 1729451534465302640) (lf 1022413882503069718) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 204805) (lf 3506491) (lf 124807187071036) (lf 204805)) (node (lf 12282388643) (lf 954865384510095418) (lf 8191291218610912624696) (lf 12282388643)) (node (lf 100949364644899552838074382) (lf 119860995244116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023323630321834) (lf 1144030862041055296) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3391845) (lf 7969930265536739541004) (lf 14161207443)) (node (lf 35737953542169) (lf 1117004866834595916) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206597) (lf 1135001672419377196) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 9298140911126400680014) (lf 2023669) (lf 2023669))) (node (node (lf 11476983971) (lf 12080021509) (lf 855765300040679444) (lf 11476983971)) (node (lf 69823216705583) (lf 1135026961925505114) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 837768491032854580) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 138001326563388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550758539) (lf 112159246352430) (lf 8117423166527531106340) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 17046683694) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 59930430971941) (lf 9150539923744552026166) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326217) (lf 1022425977399590938) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3162439) (lf 124807858159686) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 112159112134720) (lf 8191246184813662093372) (lf 93091568025196665124454420)) (node (lf 44535523155985) (lf 138553095848026) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484325) (lf 1080990361923141696) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3359083) (lf 7674638246268285353998) (lf 1237015)) (node (lf 34638710399003) (lf 1026933973798649934) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 9150566939844758159404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 8855464092651374805076) (lf 8389599349) (lf 8389599349))) (node (node (lf 6641602578041397330052) (lf 16107217008) (lf 7305739397988488773654) (lf 6641602578041397330052)) (node (lf 4362575921) (lf 1080990363332509798) (lf 4362575921) (lf 4362575921)) (node (lf 16980353243) (lf 1144013269854847028) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 1022439170599796748) (lf 2056411) (lf 2056411))) (node (node (lf 97318390243469) (lf 139646903238702) (lf 7674674288259443916838) (lf 97318390243469)) (node (lf 14027399365) (lf 12214337590) (lf 14027399365) (lf 14027399365)) (node (lf 65427989127239) (lf 1116994970222854202) (lf 65427989127239) (lf 65427989127239)) (node (lf 3326229) (lf 124805576458276) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 1022421580158320678) (lf 90119)) (node (lf 130303739076749) (lf 98964972503092) (lf 7674701309857208188966) (lf 130303739076749)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 108203214755541699262988326) (lf 9150503897146556252218) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2885804043) (lf 3342663) (lf 124808529248336) (lf 2885804043)) (node (lf 103916265447573) (lf 116557158711360) (lf 8117540273311982485564) (lf 103916265447573)) (node (lf 12396716465226405969936) (lf 138553766936676) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906480301) (lf 1144046255204073536) (lf 15906480301) (lf 15906480301))) (node (node (lf 100065692762246) (lf 3539307) (lf 7305739393590442262542) (lf 100065692762246)) (node (lf 94905178124558541550600218) (lf 1135020364855738446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 9298239971626505338924) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 9298194957620464107604) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368103) (lf 16912449541) (lf 828744801788035094) (lf 1368103)) (node (lf 13356277955) (lf 1144040758115811430) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 9150503893848021368884) (lf 1810637) (lf 1810637)) (node (lf 8389369917) (lf 1022413881966198798) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597575) (lf 3375405) (lf 1022438073504071728) (lf 1597575)) (node (lf 62125695688749) (lf 1080962875541815348) (lf 882802290967740464) (lf 62125695688749)) (node (lf 51132458688525) (lf 14362001472) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 9371927876426256826426) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 3424597) (lf 7674539165976971395084) (lf 13758472331)) (node (lf 65425170161703) (lf 136348368306240) (lf 936857581124190278) (lf 65425170161703)) (node (lf 14295916739) (lf 1144008871808188460) (lf 14295916739) (lf 14295916739)) (node (lf 16040911055) (lf 9150566957436944203852) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 3416479) (lf 693635713455046676) (lf 14698111123)) (node (lf 68723570860077) (lf 1117009263874179077) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900403601495359512) (lf 138546787123246) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 9372081014206750490710) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288670247) (lf 918828887084204037) (lf 8117360110635189665818) (lf 3288670247)) (node (lf 125907571876035) (lf 1144052852877934716) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587355) (lf 9371909858729212428340) (lf 17114587355) (lf 17114587355)) (node (lf 9408965512754617893054) (lf 1022418280415428628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122887) (lf 3424567) (lf 891816086956720188) (lf 122887)) (node (lf 131953275011240) (lf 1080963975053443126) (lf 8117423177522647384120) (lf 131953275011240)) (node (lf 8707800064226900869260) (lf 138552156323916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 1144026463994478656) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 3440987) (lf 8117396131735627300876) (lf 1204243)) (node (lf 135801968320663) (lf 981896877879017548) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974708232082422267924) (lf 7896044227642150830124) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506990543024) (lf 8412670173988967317582) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1810581) (lf 9060220933) (lf 8117396136133673811988) (lf 1810581)) (node (lf 16980091053) (lf 1135024762902249558) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 1135026961187029038) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783927) (lf 9298276031209849946212) (lf 17114783927) (lf 17114783927))) (node (node (lf 3154485291) (lf 1135001673158066220) (lf 7674638258362913259556) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 12214255662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122060556402896) (lf 837769590544482358) (lf 122060556402896) (lf 122060556402896)) (node (lf 3260675) (lf 1022425977131155478) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3350935) (lf 124807321288766) (lf 598033)) (node (lf 31339638579221) (lf 1080966174076698682) (lf 990893080071340088) (lf 31339638579221)) (node (lf 114912858267791) (lf 139652204838996) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 1144031961552699456) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801122323) (lf 3359079) (lf 6493920524759159963662) (lf 46732801122323)) (node (lf 94300641436780481642561560) (lf 1144026463994478599) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9002984002601856041108) (lf 9371864818334892130348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056439) (lf 9298194954321929224270) (lf 2056439) (lf 2056439))) (node (node (lf 55528894341157) (lf 1089600) (lf 936830093333495828) (lf 55528894341157)) (node (lf 139650796044470) (lf 1080989262411497477) (lf 139650796044470) (lf 139650796044470)) (node (lf 1567303803656110156) (lf 8412553066105004310580) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1121531563521802424) (lf 1022407284762116108) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33538393350157) (lf 119855693643822) (lf 8117504231320823922724) (lf 33538393350157)) (node (lf 5973286983) (lf 113261777895476) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 9371927874227233570870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326221) (lf 1022408385884373028) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3277083) (lf 1022435873809694758) (lf 548875)) (node (lf 8707709976289488486540) (lf 918833288956182580) (lf 972868785957175334) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 113262180548666) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720846502) (lf 8855364999165921312826) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11476787339) (lf 3490125) (lf 1022439175968505948) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 119855693643840) (lf 990895279094595644) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 138553901154406) (lf 14027432137) (lf 14027432137)) (node (lf 7584211023) (lf 9150512914241415659596) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 3359091) (lf 8117414147233648443406) (lf 1677910037)) (node (lf 105016045559963) (lf 963886874261880837) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 98960341893166) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 9372026969911710318676) (lf 7852433461) (lf 7852433461))) (node (node (lf 88858040197222780681601030) (lf 17046741118) (lf 8191201127926667378710) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1144046255204073477) (lf 14161600707) (lf 14161600707)) (node (lf 16980353237) (lf 8486430114392524308532) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 1022424877082640398) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3522861) (lf 855785090914435128) (lf 1335443)) (node (lf 35737416605713) (lf 1135006071204577332) (lf 8191291214212866113584) (lf 35737416605713)) (node (lf 51132458639373) (lf 16107044928) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007725) (lf 9298239979323086733370) (lf 1007725) (lf 1007725))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 8191093036038052151308) (lf 9961448974183116652550)) (node (lf 105015777091763) (lf 139646903238720) (lf 8191345275000580702288) (lf 105015777091763)) (node (lf 14430134419) (lf 7600869300864496861228) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 9150611993433217990732) (lf 7584161873) (lf 7584161873))) (node (node (lf 981886983751221386) (lf 3359103) (lf 6936723450620822208532) (lf 981886983751221386)) (node (lf 68723570810925) (lf 1144030862041055237) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711885015) (lf 1144026463994478638) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 9298194960918998990938) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825541157) (lf 954857687928700972) (lf 828747000811290650) (lf 3825541157)) (node (lf 117111747322053) (lf 11543248940) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699612375) (lf 8486529193584326639668) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523817073) (lf 1022425976996937748) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1171591) (lf 3277113) (lf 1022431477239513148) (lf 1171591)) (node (lf 3557187619) (lf 1144014369836744758) (lf 8117450199120411656248) (lf 3557187619)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 963886874261880896) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3342685) (lf 8191201122429109239820) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1026932874287022156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530389) (lf 9371783753541599313964) (lf 119311307530389) (lf 119311307530389)) (node (lf 974947) (lf 8412679181188222074958) (lf 974947) (lf 974947))) (node (node (lf 12684796045) (lf 119855827861509) (lf 7305757411287486660628) (lf 12684796045)) (node (lf 35738356244527) (lf 1144031962157006934) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 1144046255204073518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 9372026979807314968678) (lf 2039929) (lf 2039929))) (node (node (lf 3959808043) (lf 1144008872412823596) (lf 6936804524210208047140) (lf 3959808043)) (node (lf 118211393167559) (lf 13825065006) (lf 118211393167559) (lf 118211393167559)) (node (lf 811075) (lf 981884780365217846) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 1130524462816133142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3359043) (lf 1022438074846249028) (lf 1106053)) (node (lf 33538930286629) (lf 1135009369605242938) (lf 8191210156016643063868) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 136353804124246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 1117012562409111616) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 3539303) (lf 8117243010447808053262) (lf 83418980840614172431630340)) (node (lf 136901614280873) (lf 954876379760590926) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232775721043) (lf 9298086849239174463532) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056419) (lf 8043744303011894837332) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044227608580) (lf 14362402902) (lf 693636812966674454) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 1117018060839911524) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832853197) (lf 927840484519837748) (lf 14832853197) (lf 14832853197)) (node (lf 2056315) (lf 846753702403866636) (lf 2056315) (lf 2056315))) (node (node (lf 90673421238059478307651596) (lf 131948911902725) (lf 6789194543922755797030) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 125356405981236) (lf 7047028805) (lf 7047028805)) (node (lf 1099008066820260004) (lf 9298276005921082507318) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260687) (lf 1022420480512458788) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1022420481317765168) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 954862086109429812) (lf 7674674293757002055728) (lf 26941189316623)) (node (lf 13893198019) (lf 126456320278586) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 9150539925943575281722) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 6493920523659648335884) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 125353386082368) (lf 8117540274411494113342) (lf 9002857884217955877012)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 8486457149184428113996) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 3506547) (lf 8117504219226196017166) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1026937269984591877) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061571222) (lf 100059853537326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114357) (lf 8486484176279750525014) (lf 16712114357) (lf 16712114357))) (node (node (lf 127005875314855) (lf 94567060062252) (lf 936831192845123606) (lf 127005875314855)) (node (lf 55531042021443) (lf 1135043454465704056) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451415) (lf 8043735278220454035508) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523604031) (lf 1022438071222370318) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 106501) (lf 3211569) (lf 1022435875017654328) (lf 106501)) (node (lf 91882494582086001678942224) (lf 100064618348598) (lf 999895881279586352) (lf 91882494582086001678942224)) (node (lf 114912724082885) (lf 113263388508236) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007727) (lf 9372080998813587701818) (lf 1007727) (lf 1007727))) (node (node (lf 113259295359110) (lf 3178841) (lf 7231916387398939181068) (lf 113259295359110)) (node (lf 135802505339063) (lf 927853682350473292) (lf 990910672257384536) (lf 135802505339063)) (node (lf 1744981) (lf 8486313016404165951532) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 9298194953222417596492) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1810587) (lf 3473791) (lf 7305703368091958116372) (lf 1810587)) (node (lf 12685107381) (lf 981902372551442437) (lf 12685107381) (lf 12685107381)) (node (lf 136903762026697) (lf 1080977167783411758) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798647) (lf 9298276025712291807322) (lf 7986798647) (lf 7986798647))) (node (node (lf 7046897705) (lf 1026915281966759980) (lf 6789149506826970382372) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 117659287601196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 8855473082258443518004) (lf 1827037) (lf 1827037)) (node (lf 8389599297) (lf 124804502716436) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 204807) (lf 3391803) (lf 1022438074309378108) (lf 204807)) (node (lf 12148170915) (lf 102263641604154) (lf 8117459206319666413624) (lf 12148170915)) (node (lf 52232238784527) (lf 138552290541646) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 1080980466318344256) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 3342687) (lf 8117450174931155845132) (lf 14161191059)) (node (lf 35737953558581) (lf 1080976069681348684) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1035922479140831276) (lf 134704738771141) (lf 134704738771141)) (node (lf 811059) (lf 9298122896727891165262) (lf 811059) (lf 811059))) (node (node (lf 87650737709102135901454371) (lf 11543830572) (lf 8191201126827155750932) (lf 87650737709102135901454371)) (node (lf 69823350956079) (lf 1080983766262743130) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956933029609626) (lf 8043600170231632674868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032793) (lf 9298276037806919712880) (lf 8121032793) (lf 8121032793))) (node (node (lf 12550774955) (lf 8926003246) (lf 7969840206738331500580) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 16107044910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 1144014369366474806) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 846761398985261082) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3260741) (lf 1022435875957178438) (lf 1646725)) (node (lf 93089501971846011145191444) (lf 1144016568389681159) (lf 8191237177614407335996) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 126458467762266) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1080989262411497536) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295408787) (lf 3260777) (lf 7010510423617259749390) (lf 14295408787)) (node (lf 136351858475176) (lf 981897977390645326) (lf 136351858475176) (lf 136351858475176)) (node (lf 48934106488855) (lf 9371900847131911159852) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 9298122900026426048596) (lf 1728691) (lf 1728691))) (node (node (lf 125905692598437) (lf 15435874309) (lf 7969786155846221561878) (lf 125905692598437)) (node (lf 4362592305) (lf 1144039658134208517) (lf 4362592305) (lf 4362592305)) (node (lf 14832853205) (lf 1035926877187342388) (lf 14832853205) (lf 14832853205)) (node (lf 1007675) (lf 1022431474018287628) (lf 1007675) (lf 1007675))) (node (node (lf 103915728511147) (lf 136348502523950) (lf 792724800862027814) (lf 103915728511147)) (node (lf 13490512069) (lf 138550545711156) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 954865381221597242) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 1022431475628900388) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1022425978875985968) (lf 1597573)) (node (lf 61027123585063) (lf 981883683873701940) (lf 8191201142220318539824) (lf 61027123585063)) (node (lf 14698504331) (lf 139650460008506) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 8412697184591615311930) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797105876965343236) (lf 3260753) (lf 8117234002149041668108) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 131950321729600) (lf 936856481612562500) (lf 34638441930775)) (node (lf 6107586627) (lf 94562295332908) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 9371900864724097204300) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738707979) (lf 3187075) (lf 6936651393026784149524) (lf 50031738707979)) (node (lf 35738222026797) (lf 1035944471588290644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 116553870213166) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 9371927891819419615318) (lf 16443547861) (lf 16443547861))) (node (node (lf 1035927981128999046) (lf 837764097751072812) (lf 990874388373667862) (lf 1035927981128999046)) (node (lf 97926090784102505085681668) (lf 1144050653250650119) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1576329145188302926) (lf 9150539922645040398388) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 1148555360443678942) (lf 1022401787740766228) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1155205) (lf 3473717) (lf 855787289937690684) (lf 1155205)) (node (lf 11879678120) (lf 954863185486839862) (lf 8191201146618365050936) (lf 11879678120)) (node (lf 121509793800333) (lf 125358016593996) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 1035940071326974016) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 3293529) (lf 8191147079233580695564) (lf 5435957263)) (node (lf 105015642841239) (lf 963882476215304197) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995510293) (lf 837764092986343468) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990128) (lf 9372026965513663807564) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14832328845) (lf 3342721) (lf 8191147083631627206676) (lf 14832328845)) (node (lf 16980091067) (lf 1080981565829988357) (lf 16980091067) (lf 16980091067)) (node (lf 52233044189267) (lf 981902372551442478) (lf 52233044189267) (lf 52233044189267)) (node (lf 16712130775) (lf 9298194966416557129828) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879653541) (lf 1080958477629521964) (lf 6789194542823244169252) (lf 11879653541)) (node (lf 8412670172896167501956) (lf 136350985551916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14832836817) (lf 9372026952319524274228) (lf 14832836817) (lf 14832836817)) (node (lf 1729451534196801600) (lf 846759199962005526) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 335877) (lf 3522875) (lf 138001326604348) (lf 335877)) (node (lf 12282388627) (lf 963872580610506757) (lf 936849884542795832) (lf 12282388627)) (node (lf 114912858300615) (lf 125358553464916) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 981902372551442496) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3424613) (lf 8191291194421656813580) (lf 12013756563)) (node (lf 66524816023605) (lf 1135019265209892940) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 1144008871808335916) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056437) (lf 9150611994532729618510) (lf 2056437) (lf 2056437))) (node (node (lf 8338730055520019054755) (lf 12080685108) (lf 7674728321559367811092) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 1144034160575987717) (lf 69823216672815) (lf 69823216672815)) (node (lf 51133398294605) (lf 7527109350565335220276) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905775325369) (lf 1022395190134030348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 837764100167843978) (lf 113258757996590) (lf 855774096133701668) (lf 837764100167843978)) (node (lf 8486466157489704943750) (lf 100067638165556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 9371900852629469298742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 1022431474957811738) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 1022435876628267088) (lf 1006739467)) (node (lf 103916265447603) (lf 112159246352448) (lf 7969930291925018607676) (lf 103916265447603)) (node (lf 62127843418185) (lf 139652607492186) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676941) (lf 1117019159478976576) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632912558071889926) (lf 3391851) (lf 7969786151448175050766) (lf 10256632912558071889926)) (node (lf 33539064422427) (lf 1035941173053407310) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038389123694614) (lf 9371927868729675431980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 9150611997831264501844) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412490009117514285188) (lf 16107233392) (lf 7674674279463350894614) (lf 8412490009117514285188)) (node (lf 4362543153) (lf 1080990363466727526) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 7600977391653600460852) (lf 14832804045) (lf 14832804045)) (node (lf 2056379) (lf 124803965845516) (lf 2056379) (lf 2056379))) (node (node (lf 130304007577765) (lf 139647037456430) (lf 828753597881057318) (lf 130304007577765)) (node (lf 14564270277) (lf 112162400469046) (lf 14564270277) (lf 14564270277)) (node (lf 65427989127207) (lf 1135009369000771642) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162391) (lf 1022413883576811558) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p32816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a595cb4f0f5a2a2a579c7ad15052a465388cbf064a32aa538c327065e3572501c03d097a280c0768a3791721fd649087f4945f32f41928cce94070fb429449c780da027432887d4933f13ec22c8af2922703240804847923a211a481c70d1177247448986da916b246c45d489b923e1fa242fc85f1dae3c7242fc5970b363b723f0d38910b51dbe39a84fd116a180a373c89b0ca324843f04543933e4eac3be877b0dce194436f86bf0d7a1d8c3b281c30a86217c03d8b5d174e009c2ed84910b7212342df853515c20ee4583876f1659217e36f86e70ec61df43bd804516b62e8c24885b9091a16fc29a8adf160a2cac3b7c39d0b32157c95145438dbe1b9c3b1877d0ef6150c3b78045155e2a3c24885b9091a16fc29a8a7d15022a1c1ce85630b324a8a3b7c0450f5a2d8424885b9091a16fc297853515ca2c2c5a5876f1661150e38286690dbe1b9c3b281c30b9601ec2a186e70dbe1d8c3be877b004e176c3d68b63092216e424685bf0a5e14d41dc8ae9161a2d3c59a876f873a158c2ca92a28a87194437786e72602183c0e1807b15361dec559872f0d261df4548877f14ae1dbc4ec835d039e271c1758a0b064a0934181885b10b2217c486891d10da240c489893b0c861b6c2a18798938f1dec559877f14ae27641ae8365146e0634804499fa7561bbc37386510efe1b7c9cb93a10d7e17b43b285ef0386011403d930100aa183c4e3899f14ae2a6c8028327064a26940bd8a0a933f194437786e70c1e01543bd877f133e40143d68b88933f0cb41958321133e05ec50149c78ca21bbc373860f00aa1dfc5c28a71155a401418f831d138e05ec5175005a0be4014300904aa7434eac32893a727424eb60e186bea7571b9c32886df0d7a4ea62008762a74f1b9c36f87649acf0cac1908d66a72f1b7c37393970ec94e86643877b27414e9640b87d4a7474b4c42253a1a73a4e843d68a94a7434e7403d87ad152d1f6603687d911794e6e9cd87d6a73f22ec9cdc91b11394e5e9cb8c870ef61b9c32886df0d7e1af43b181c308024e6c9cecb7916f601ea9cdc7ad152a2a5c9cd53978dde19443bf86df272e1afc2f781fb06914e6e0e19399892601ea76bc5991dad4e5e37786e70e2e1d9414285ee860f072c193830689d70b4c06c810889c7138c37184eaa59b0cec966539584c60984208539390be21b446653918ef61d0c35287a0a65f1df4997532d8ef24cb29bad3750f4122ce48e88b2a71f070c03d538d90da217a9c5c8492713243447653358c864cd442d53338eee0d6c9995387a5d2248a9c2c777069a4cca99cc5cd26714e0e32b86f30ab14e061e1860287530ea401a5343867e1dfc9a1537f8cee1e329bec1c305f14dee12d836aa69f1dfc95f831725820984131934e9017247c40553798fb201b295fc77f0cb6076c0ee92be90a3235442847d18fa2209a9bbc6790d794dd63768310a6e7240c32153718d421e7a9b7c5710f1e1b8c2a9534d8efe1bdc1308263269a156a9b6c67b092211229b5c6e50dee13929b3c68726cd4da60eb833b26cf02a410748c39262230a9b2c71b0b1e1e3a9b1c33f0efe4b729b0c6a10f494d7e06c810ca6bb1c6c272451b894e12a401a45158a361bac28a46098b9a18229adc7450f3d4d660dc85eea6af17542ec819a91fb1f4447e864291ff190c11088ff124e20c29aac643124624c447e535389221082465c1bb047d1f363e688caa6a302a410848c5924e23129a7c41f269b107401a4411882a104401a47cb8f9623129a5c6150c094d2699e8934a68f175c2ec8034a68b24ac446c90d11194b762c292dca68716243c853418936157c2a353278ba61c6433e85ee925f174c3409302906b4c9c49747cf8f9e20d299fc37905514cf648e88eaa677073c11052cba596190a99cc3c30c1122d6476890d11694cde32188c9266b2434481533384a20c0a998c49909f94cbe38d85750f154cb62c0871b0f154cae4618931111148de35a86af246d4ca646193279262248a992c90d10654c8e06880faa643014c0cc531f86e60b8298ec2e500da213c3ecc9090fb14c6e1c383d8a633010c0dc815903010a6615a82f0851f0a3c3728298a62f014c0dd8198a62b12ac2aa531381ae035437c531184aa0c42987c1070e9a0422232c3f908ca1252986c5bd0d854c2e020807a8c171754305865ca61305640bf817d0e420a4a983c15902fd4c162e985d707714c0e3bf81d70cb94c0602981bd00f54bfe17b82f10e2e0a5a97ec131026a0a5a97dc14302920a5a40bc921102d4be60dc805302b206728eac1b923a921f648f887ca5ef123c03d413f83ae084409f8316a5eb1de433e87190f194bce38387730e621264978d2ef0f12248c3e88855121e0c0c31f86daa5df18b431986db06064bb6489891d10b14bae252856d25b31df42d292d8a5d324c442a47cb8f9624ca95ed2bd0ab54b3e2e5870d0cda4b3a973c255052d4b96461849b073a1f4445184c0a5c71de434283470e221e32970c5d30bd94b7e401891b0fd94b763418790a5b70ffc3b152d98832154a96bc5d3076a17d296ac93325a7249c42b52d1849a0c0a967c1670bcd4b360eb8314a597249c47f52c98eea126c2b08546a58f0e1c1fb87130e2a0eea962c931125d4b0e38d8792a583156437b8316a57f156495ec4b1096600d295dc7470f4d) (ReplayFast.packedGroup 6 0x25662e686970e6e06343024855822a4c72186c041008a0c323e8c7d110a9249637185010ecd23b641d827905aa1d92435c7050cd2172c3b888db1076248c2f3827d097e1e2242bc5d5133920ae39d93a08fc3088c35f4425907e0e06486882a861b14d42714199807e0114248844c80df26243b8804520120104021854303321b842ea86f500de0c342128a9513ae295454c8381140e19a438293b3052e0a5451a831b05aa0d64128818d0e6e1e2415485c9908e24a2212c6e90baa46e41b193a10f5a1f82186c06f0332262402290090a860c3438486e90ee22a544eb8a550cd20c941c08789124624c442a8b0b06960d749d08aae8703195c37986e1008200fc022855d089613a453e8565150d0c364ac8989065601bc0cc86e90baa011480480430a860c349d087ad170e29d41a78ff120c22de42ef8424861b26243d681990cb2010c01f806f04ca26241868349041a088c37486570de617242ea86e1008a40240208543029a04d49c1844b09d20e04337866915990e061a5832b0e121dc447693710b761d9c16a838110d6249c49288570f122c2c531856114b923b65c38b6115ca10249e8430d8c9e196401f804300ea084411f86be83bf102c964406f80de01d40cc93570baa00fc02181df13ae2a641868a07276647e419a8a35047e268c0c68fff1ed207947f3430d833217540ef8a9913ae01bc03a93570082010c132830d146a0bc40c690011f4609cc7f3430d83be150c0cc86e924e220cc55741df83321ba432786591312150c0ef87ad238a4dc401f804300ea4c349d3823e83bf06644c4854303be1eb437086e904ca01d41788767008a40242ea91b70b764dc20efc98903321ba402290090a8649c43d6832b16f2077c19d89fd008601d411f89cb02ce08947f441df8cb200fc0218fef0422059c4e5419993120114804804100de007402180750a86077c186879521e61eb454a89d714aa281c2e5869b039e0d749d98199146a0d944ce873304a22a640c692032376177c30288e911da249c486885710924ccc154831b05aa0a3a879d0f3140e0cdc8fcc04100861c5c97350f38f5a0c368dc830d23f243cc55751f9861a01bc03a801d237206644ce8045201243cc3f0c06f00ea00740cc8043008a293c4fe8b79170e0d9453a83530b961a5c39b818d240646ec19081cf0bbe4e143f08604861b471439d93a10e764dc435080750082010c4af871704aa0a5c19a830d047e19749a986c2a38b01040218a310e2e4f0a8dcd3b312bd077e4c4804100de0074021807504ca077c0cc82f1133a46e43d689d7146a2a641af818d238a1e541b551c5a3f244c413991baa37301bc03a801d03be06644ce8045201200fc00c801f0a8646dc39d93710d424e842db930d0b4e16f42d6823f089a10849818362a36f099403a82f100de00740cc8a4f155e27f45bc8b8705ae46d60c691b6a1e71cec1b193a09617073c968499d8e7a4e6a0efc1df1067262422fc7ad12cd077e2a1874108be011480481df16f1117e03a93710d4249c4585823f2619077e3a0826513120064037801d008601d42a185cb0cd2267422f823f06924f4c0cd81df065e059c8dc91c11066275c10b80b521e520ce0b3832f06ee20cc9b886a12619117e2a1899d0e822c2c22f8aae9617010401f801b0032007c02293710d42169c2de930d0b6e16b4097844d02a210844dcc1f70cb9117e4c4832b0a8626743a089fd14ea0d3c419836908be2c2c8fd499d8e8201bc00e801f008601d403b9271155e27f49d5823f13964f4c0b38225277a066c5c391b50d8e180424683d92389077e00e801903be1dc44e5899d134626544dc86a10642073c126834f0d2e1974181840526694f56351848d0d854f4e34f86bea4e30d849d048338cd2172c384877113fa29d40e7824d0606215449888db1076248c2f3827904fa1e2416a84bf0eca1c54598445f86561dc43d691fb04464e8402289fd14ea0d3c22f81f7106649c244bc90d112d2c2e19586690b961dc402289fd14ea0d3c9e9842503ee20ce2ef9268884b19a42e587090ee200fc0228a7527a227f40e7824d0606101442a893111b6248c2f087890aba10942258ae488bf29d45c389fd039e0934181869f0c1a4e6c305885b0d7a117c0c3890d161620cc34e8220a7a700fc02293d1080a197435186b91616111c9e9535388c2006400f85a726a54f4e2038ae4a7a329d44fe81cf049a0c0c34b9334a79f059c9de53cd849a09e29d9c71727654f2e3bb81cf06b20c0a9e4d38b27714eae01f804327554f1e2c184e8a78b010402193c384aa0cdc14b53c184f22386470890d107d4efe0e5831f27094ef638685cb0cda08940e383290bc607b49ddc8df123a20a29dcc24b05ae0aa29dbc6550d854ed6992885aa5db4bb436d53b38082010c12982eb05294ec60d29012a75f09cc13a8380a757075c9d3c33b04214e9624886bca7431a843d051fb807e010c35f8655041946de0218045236e47fc2ef91faa7371a7c30753978d46123435e505f8e7e14bc3b150098ba64022475c8eb123a2252825c25b0595402638985eca00b243447047e9808e1fa2058c04701611fa648f87e901611f5e48d87d700d93b5e242939b00d935765e58cbf86ba302a5aec06d274a05a25adc8df123a24a25a5c8b70fff247c3ff4b2da7122322488c9271222)) (q (ReplayFast.packedGroup 6 0x4ff638c92e0a7f716243c753f98d061e2a9fbc08d016d4fd62a993f38c961e2a9f8c489081e11b29f7c73b0f3d4fb629a876aa7d717849f4c4c127cf22ac47143b58cfe1c7c1da92e0a7cb19f499653e38d524d6a2c5c6830b161e2a9f0c6830f214f7e34185910f154f7624e8563278710242a353bd8ade154a9c0c6a927794dd6329879ea6e706fc0c2536f8e221d929a8c67d0e324d062c4878aa63f126c984c40b0a8d4bc626088a7118d4bbe018810684771f5441c823aa583145428984af020d4af62d184ab0aa549c61ce85e09f4719a43c44b0b8e7629c6354879e933b1aa49e14895912a22cc27e493f838e237a237c65308dd24c61c383da924f1f043e348f5881223d2476c70d11d902460268090827f1dfc09f49258ee24bc2047c04f011d1dbe2e6876e89d7267427549218efa4af248fc043261118be31792ee8bdb174c2f6491d8e6a4e0248dc77d26dd24663bd9374922f06cc98f49158efe4b02489c32d14e1243e3758924921b1df47d149098ef649c2483c777161524160248912860f1ddc18348f78d0e4d4247ac7752681181e2e686068bc3172c2f040eb807203aa301c5cd0c0505ae01d816a82db00ec0b64169807605a21d2c03d07490e8601e83a0873f00f41cf43a3807a0e8a050c0370141027601b809c813f00dc04f40a3806e028a081c049020504060248100820b012408240ff809203fa077c03901dd02be02380ae8167011c0594191809606420c9c04b0325063e025818e81e700e4079416f807605ba0cac04b032903c601c80f081db00e407643c7809a0f1a1e4c04d07910f1602683c4879701341e546058b9a1812452c9271149237649388dc90df24c44374811926220423edc9310fb5239e49888e6915f24c445740179212005a43bc90910ed206648488188fcb24243f248d9921223da3f7c9090fdd227e484889e9107242444147c592361f12440c91b11e9208648d88209007246c40147f792361fda436c91b1101212e436884a908721b4421482f90da20ba1c2c8d9070922ae46c88aa911f236444748df921a4dca0abc90d02ad1f7648e87dc907b247441e48a7923a229a46bc91d11bd219e43388d6919f219c467487b90ce21ea47dc86711f5230643388c09143219c45048f990ce24fa443c867110d235646a88f890cb2354432483991aa20e2411c8d51045206e46a881a8f8724843e14875924221d23e0c91f0f81234648f88d0903b247c40e46db92321b6a480c9170db521c648a86da90df243c36d4643920e190a40ac9050c85204e4808642870b21c41c2481190de0e120abc81502ad1f7640981568fb720440ab406d8fba01b23eac7db00d91f4e3ea806c8f8f1f4c03640178f8e005a3e4c7c9002d1f163e280168f871f0c00b53db873a19ac3858435013208449ecc1610bcd24ee49d8798a6971a2c2e6934a86071ddc181430b8eee0c2a182c77706090c263bb83088f131dc43c447998ee61e622a5c7750a95153e3ba854e8a8f1dd42a345498eea15222a6c7750a99178e2e585e28bcb172c2f245e78b96179a8ddc5d7237520ae3bd882aa7431dec9d0539b8baa4e6a7f8c48b1fe14da63439368833319e40cc45438ef2150a966c77f25994d863bd9360a6ff1de49bf53718ef64dc29adc77b26b54c3e028930ea7af06e499052c38ef24b0a9b2c77926c94d662e99358a6470104991531b80aa4c6a9afc05126bd4b763bc92dca62b1df498a53118efe4c42983c1b9260d47560de91d48337014c0cd419d80a606720d0c05303410f6e02a83da87bf01541ef43d980aa0f621ebc05507ad0f7602a83dc8f471dec3d147a18ef61e823d2c77b0f491e7e3bd879e8f4f1dec3d352bb8ef64aea0cfc053033d05fe021817e8aaf1df42ab45558efa155218cc77f0631156e3be855a8aa71df42a945598efa15623c7c7790f1d057e2ec815e8723175c1c846138baa184a084c05102110436028810c8217014408540b9809e02e205ac04f016902de02780b6815700fc05540fb808203ea083c051020d17be2e985ee8be7174c2f946118baa1842307c5d50c1d18362ea860c82fb010c0be4185808606120c0c0430301060e0218182877301141dc43b7808a0eda1dec04507790eee02283ba877f01141df43118efe0c42189c77f06250c563bf8314862f1dfc18b45f18ba617c22fac5d30be91e4e3bc87928f231de43c8478d8ef21e323c5c7790f1538963b88e2494c7010c53153d18cea40229c1c77d27054d5e0299356a60b011498252c7808a4b1a9dec77b27791f063e08016a7871dec39d93bd8b5a1e7a048c3e51dad023e05a808f01221972683c6b11a0d353635791749a0f1ad49064ca59a0e3294693822719b9329611482311949341e7428d4d044a341a9d3c3db0bae0e3c37c53538df2038c04b53358cb207740ed86f9263b12b42578034812f196404b4a03822e280a04bc657012e4d1a986c6e10dd21d8a712c7750eee3892968c7130ba617bc3b281c121e54ae63898762a40719b40b381eca3f7015428a51f98b96173479f51c5a57247ac2ef92a28bdb1c4c96d85ec8edb075c19d8133041d1dae3b586dd0ed946ee1fd83ff072146e629c807aa36f1bb437290f385e21d927f8c6a3081e11ca7d1c715094a1be25bcc2ed00f52d863a082ed0ec9298e038802503012676028805305a5) (ReplayFast.packedGroup 6 0x5640be458b8e36162a689c7090e0a344a130c26103b60c421d5c67f075617d2ac5c6870421552637f9548a3b7433c8ed81e5243d562635d86b90cb9561e209856f0aad4d3637b934c9243196c0ed81dd1241561624e854ea5770d8495d45e1873a1782ac1c1c1030956060178180aaff215c46593d2aafb139c21f84e4a9230ce4a48549b8946526aa38d3dd0ac651c2a42c1672ab91b1e38a94848d8b1b1c32286c4a74b19e49d2491d8b9a24729bfc71126fd55ee357845aaaf3169ca3c534d8ab6107c9a655778956144a1eac3d50e92144aa4fc741293d55d6340820ea93f1dfca4f54f183aa0764a7852d78e3e4b5a98ac5a3262955ce20c846caae306fc11f556f8b464ef2ab6c25926260a5aab5c23103d94f3616f93ccaad3096c1885567886211e435e55658d3e1af2ab1c6a126b5558646f8870aabf16b4a20555da9c2092c36d555ba00a23222f0c5e10862556644788e2a5b74b6c1df55578b4e1e7aaaac24b10dd554e3758762aaa3225c22d554f8ef61d1caa6c2530df1552e0e58302a88b1bdca9d9445062d552630e85e0aa8f096407a8292aa8b12942bb945aaa8718542f0545583ae51529ecc39327b151be340946eaa8308740c7553f81ba036c37c553d805602d2226c50702111116226864b088954ee13081db062d54e6075953785c221443fd55358c020642a99c6810bdd54c601b80c30f8d53d6a7a87d2aa5f193432d8448aa5b0a2407d552b8e4217d223ac887101111be237847490731a943d342378faa20e411b5529873e21ec3f35527880201e417b82f12a4b1c5c3b1551daa3a03b2a91c24503861daaa90c6dd0dd61392a8fc6450ca611222c6c58d09c9547643d87fc8fd302143f4551b837e0842a8cc3e90fad545e03c8244aa2b094ca6f55138e8e1e8aa88c68505a31c743c942c985a21bb4164550f822e032427b8102aa1b133426b86f8aa174e24438550989120f5a06fc0df0df1541e06480ecaa0b01f404e550381d65406005809ca9ff0af415886f8a9fb0dfc17354afa95e03b2469c0cb01d91fbe3f788d2a9f7118c28783d6a9f32414a7bc80129eb1fd407654ef80fe53baa79c6510fd553c612c8034a9df02c4a7787ea901b033c091810110062032a77c651013d53b604480b6a9d71bd437482cea9d306fc0c054e78e4603e4a72c293052e538e0e0817ea9c3092c16b8278a9bf1d0416554dda6f201b440288870206004c1e24d699af633741918dfe997735a418f8cba999b0ca418e8ccca9b7022405554d98b0e50fa719c70b0e1a1bfc6cf4ccb9c66332aa6bd2ed120d53561288924a9a70adc159939aa9a30a1c17c54cf810a02c2807d077201e180484654cd897603b2a65c2b5021553263ea88d50c55531e15a82f699970c846654e33865a0c7c71954c5a98a370c3878f12a98b1c043818da292630fdc49854c382aa05a2654c1fd02fd2a467db82751ff9244e548891306420cac65454c183ae0c52a5fc7ad1cd952f607587f5100152ee34d8798a973193418b54b78496519aa5ac1b126f151d63839474a80f1c1ca0354b384b60d84a5094a2a9630c4c18a86ed0caa1e82a41c66b290552be3f287f8a95b093418e8304a957102421a54a98e221d8aa45c7412915028606184870dce0282a53c0d902114ffe17593fea94b075c19d8310a9471d1c1b087a0a943195418c549f84b61be2a4ec51f0ec5522e38b948aa9371c8c37c54998d4e1d241ea860ca92f059c38685e2a92b1b4c3cc5493864a241a9ffc25327fd524638e878ca91f1c443b3548d8e5222eaa45c2eb0ecd522612982eb0521521e0b38278a8d719bca35454989361522a42c73b0a6a1d8aa41c39d0bcd52060bd8296a8cb0daca325311866e4c42a32c33728c9516607c9458a8ff06fc122547d88161a7422e540b8e42502aa3dd335062d51763d187a50dda5172a34c72125c118f631e854691631c243389468914b229445854798e761e8aa3bc0890069383e2058e0ea8eb19bc3c454738a421302a38c66f265151be0bd85eea8db0634110546b8ce2338a9c5d38b055151a61978788a8cf173439b88baa8cb0954189493f8d3a24faa31c72301f2139aa30c8610fee03aaa2fc65b041d1b6e42186da833f06f40cf545d8caa0c42a2dc72301f21392a2cc7230525515e27b92aaa8ab05ec47b545384aa0a4aa0fc33b283d51460bd86810be9513e34283470f25513624c84c0a897095437c544985be09eaa23c1d7262151160ee851aa77b104c9de544387160edaa20c7430d4a1e7aa1fc68701521122a1ec70f117550ee80285e0a86b0f0427e48af873a1c2c24c84c1114622bc27e83c10c194d6630686110c8a4d64a1a5439894a13829a7c12d269d50de455892ca86b4c840ac85eea8670e1c1eb43a981f2095c1d484e8a8630e742608431285f2234454542d8dfe12742909424a85716242e354298cfa1c643c5542787f61d8a1d8c67f07624b829fec67d27f950961ce92f0a847023405a542183820bdaa0fc1d7062d507619b8316a837070c17854198dba1baca0bc58309c9505624e85212592504e27e88b3118d5046994854a91db059c476540f8faa20e411c540d8c2e49c63359270a5e3157c97888f4a81705ec14854099266231447a5329a6521e22a03c6710f11501601680b4a8071f0c3f55401867e0d8a9ffc7170525))) (q (q (ReplayFast.packedGroup 6 0x58461fb9610abfb044cafe55dd834a5772ad2c67b2b4953be05d94eeaa6b06aca9a5455866e5152408c5cf10211f762e887dc82af17440ab47db8ba21f6a1c2c5cf070911a623480b888770ff421d5669868a59a2a61c1a5298555263309548abc3191caf0551585d6545248ec695123956ae33a9564a9f70fe4a7d4ca9837e32a2a35c66328d52416087890492131d1c484487787ee21daa28c3ff2b5520e63a18838a8671c84a28464987ee50ca2a1c6490a854f5e0ac93d6a6370fdc98d530780864c1ab45c7430c195a261b095688bd309642f4539588224e540928316a79b1c0c9e64a37822e28dab43c3470f210eae39d937083b31c840bd88f7075607640ea803504b203d414b56858b2250a29c9d393061114961dc802d01551446089838309ee0e8c2888524ad07244442282a8ac870edcb2183baad03100429d566da83e08faaf8c31d2cd9137e1fc846307b9134e26984df0df1537601580aa8207013427b94dd2be200044028102acff012408987d6a8d305f4a34817eacfb01e411f567b8e2617ba007c00f016559e623493f6a99b032c08b94ccacef19ec3605675885e53baaf6c2172bd959ce3228655041559c604f87e7119e159a049c095012619722f4c257006910ee21d85e9077159be351840f0cf21972b36c24d27c656cc13d53a38cde10242b18430855b094415693a3060558e61f584b908520e7eb1c839eacd71d149d0544b8efe512a31dc6410c76225c9c4845b0d5e180ab34c59105a1599ea0f93032ccb04a409293469fe319e40478ff0a89b1594a265663880e10c2b30c71127bd597e2eb85d50de61ba4289965d87f20f62b2dcc7318b2165463f46cd8cee4cb2321c6cf0d9a190ab2cc5cd0d1623f2095c67d0255595e80285e6acab175c2e983baaa871984aa1450b8a16529c2ac5653895616bc2a956518dd61b8c3b1476f878618543b7564f8786185c3b754f7819253dab10c3eb07061144b105507821e541ab26c50f0211592e15a8106ac934de445e85269de3177c77840e1887a02aa06fc0e101bd591e216964580fe591296bc67f25ad591605d809eac8719fc2f741f983f21972b16c4512c5916762a0859cac8300a405a563f880201eab05c0852c1558f63af8761262558ee3ab85288427221c036420984121934109447588ea0f22b1cc5110a4556d6ada87fcac6f0fec03d563582fa56440c0563387fe01ea3f7c38707ee0eda2cfc0bf08ae150405887ef0b3d58c6061842b013d58be040809eac5b0f941e2562b8aee572e2528558900f214440354f7821e53dcae556298e8e1e82b13c1bd05e1589633a86beac4754fc08442bf857e0b1437c562189f60f12b0fc0d10211587615b82af0df1264e2528554931f264c4c7807aac371aa43d256198f6e30baa8cc04d2a31585e00d802300f50a2e00c802100f50a0614582810df1540e3289502ac2b10bc04f5613922223a4304428d8e7e1cf41ed428381f60a0c14686f8ac230e1c49883d70d4e183ab07c505294d583610e80aeab1b06e4ac6560b88a602c2b04c079015600b41db54f5807253d2b03c039022e0fc4a7a56058e361e3ab01c03f00f54f8e18e834f120d16ce2d993e2aa230d0ca88560187160ef2affc675272d57f627b810083e7032c13980ea83d707ac31981f2abf700cc0c055f98196045c25d8a3781da28dc291450b8a16037408455f781b2041aafac1a502aa05b2af9c1c10bdd53e608780c929f157c64419379000a0f12af7c3f708d650caaf6c085015d57ae34286e1068e1e32af4c4f71fa5579e46e88e8abcb02349a355e3873a41caaf0c6592bc15736175959aa05b014402994ea9f4f57347f5902d04ea3e9aaf0c21129d2083a77dc61b1df5577e08795cb819203fa782c61b1ce93aee2ea95cb1e0a0e7475d8eb58c2a3ad2ae5c61d0c2e3acc1ce8f02ab93572483983eb210d4ec6ae593b11ff9577613a94c2abb70ae40ce55d98ff203b2aebc08901695756021803f0421574e040809ca9d3174c2ec94e8aba3031405e8f92ab9f09d46cc55cdab9a3eac1378fa0ab9b09c41398feeab9706c40d58fe6ab930fcc1f7906a96bb05545ae55c78fae1f4c3f195038fea540aae2c2892b3508de3598236ab87570c81481a72025570e0da81ab1ffd140e1fd8502ab833ebc27b8f9cab7f032c50155bd80f20be2addc5c30f153c162e985d51e163a5e77f86151e093a5674d8e970c2e3a52adcc1011696148a6dec6151cfd36e66dc8db30c2a36f2adbcdb10c2e36daadac8c10a51566e2e985d92b3556ce974883aab63119c1ec4ef38ba6175477986171de156be37486f30baa175c28c851708c60f62ad6c4bf1b3140dead687570eb240daad6d03b0eb642329f5c66b073a4faa982c5d30bae0eec2c59304ab57174c2eb84d50775140e2ea85d70a060f6a11bc217046d4f2639b835312b206349e455a98872569e1fe83b8ab4b08f435f559580825652ad1cffd1f6e09cc81d55a18ba617547808f0f0c2a3c22acfd0870d6a40a2acec19b059d4ea637486e12751509e37486e1284d566e0e08180ab331c342ef82789fa341ec84584f71fa1565e0dd819aab2b034c0459346ab271b843c5412b8e321e4a093c12b024e00d2a37c72128dd1f663ec8522ab231a04970558f87f614ea43bc3870775144643b88bc8a1b143428886f8ab1b) (ReplayFast.packedGroup 6 0x1c741a2878cab174cdcac553e7873a49c49f3944caee31a7420388fc860f0c9c1839406ae4f102cb93576f8caa083abb6c67b041d18263498608aed704b4a0f55ed817a57b2bb4c12d2d5d0d0e38e868506861e32bb3c7450df15d9633b878a860f4e1c18353758aaa155c375937482e717d40b9576387fa11b2bb0d2d32e7a4b2aa36c1c7044a51b2b29c57d0f1e1b8c37297608b5f594c32985aeaec304b42be83172acf196c2ac53dba5d2552a47fc5cd0d2e063447f41c5911a40142e5866b038a4f6a9f0c66b073a1024350867726e2164c47a88c9111a559a2bcc57927c15d7e2cc931eaea31ddc96997508e971d2c9cd47cbad4e19b40b383772dfd14563e59308895b145c28a84ad07b15d762d88a70aeb7164ca205759866e5a82b84c5cb2e115d5e1a796a6acd31a0cb34575586964e82ba9c6e10f194afe09692be8b5f16bc9ad5751ae7a24429cac34104aa075cb3388f702e24e52b88c3fd077d52f6064810f297920e6b888838ae9f0d34b53568983ae5a22aaac72d2aa95d36352860cae970ffc1df430b89360c2a2fac045008617d20b9c1730bdd509624d9424adb7126cb6d44c589321312ba4c69d2e515be624886790ade104c224552b88265362a46c5cd29194cd60bd952b2df2520298ec74d2669143602a931d0a1a038aba3c36b29495d162b285611d515bbe22496ef08955d0e32b86f8ae4b09443839724a8170d04a0557418e0e1dc4b9fc4992ded5cf631f86d706055c9624c9724ae771f043ef573981fa061c1695737813207bab9ac4f311755cce2ca81de8a9315842a44f258ac23c92a0ec25528395cc63718558ae5f0e74b31572d8e7a1832b95c0a904855ca620388deae4f1a7446f57258e722492b91c05300aa184aa6ac72d29a95c865de822517ad562e24d958aae3f0564167468b8d16186c3948604ae3b0cdcab7571b8d0217c2b8cc573025a4c52a5ed4bd01fd5c5e01c803d09915c562d088d111315c4e12d836129424aeab7bc5cd2ded5c462c988f48f93208c3e4570f883216942ab570d88f6598ab85d3e70bcd5c263bb8251277e1ce49765707873a1c2c2e584090abe1994802888d11be49c43568430a9131c5ca44552fa85e13229b3c341015254bc9b357058d3e59daaacd55929555c0e26088ab12014f36339831d0e02059c1ce93cd11c2179aabbc5a32aed52ae2af94aaae03046c18456ff83960c740f68425279951ce24c9472ad6b1c04b5a56fd873a5522b7dc31d27995be61c980e509914316862842921854e4e9c99146a07340e4976430b8616451ab7bc73511754bde2c380a925ed5ad62e687292d695ac612b96b0adeb1a943a1860e898b148426241c5838a237ab79c0d301f50c2e3bb88c7119a22ec9c6863f06155b5e1ff83b6a28f157cb6b5145822e59226f7d1451bde451aac5c40b0a994bde34386552a3e562caea817525ed5ac60ea96b0ade3010c01f8208ab0f169cac356ef891e0eeab76c4892dd7103c22456e9806204bab73c0df025d5b9660e831f178152063909480a18f496c21590c6ada7157cb6956db8b9a5b6aa23c40708694d360e1823ea49b05c41085145a28e12ec25f924ca287324c1148bda9bdf450c25c91449b830cd4a234d599ab2370416b8dee9ab30b6c6ac4f57a346486c2a09218924324849a683169e9b3d5c7a186171e995b8e30e8f50adc31bac2ad56df991e301c0c68bdaadbb173439b96db831a5a0ab69c70b073a5b4cb6bc49b2dad5b66802888d27b55b5e204854cadab21bc46d56d3aab6179ab68c6452d9f194c221438987120ef2b66c1c305ed5b2e1ff83baad931cf4307417382e600d2b5cd2e12d720edab63c389076d5b161b583129a9f228424045f38bde17cc1fb83870cfe0eda653cd4f194e34226adcd5b1b860b5c6f856c3837a066a931d3370a99495630a8f549a9f08c41128d4ea303498c8c084fb24a95b0630d8f40ad7f02540458448a28f49848a384bd249d356e16f82db1ab53c9624d854c9dd73ce477585951e49329e1148ca6ad7b041c28e56bb805a02dab5cc07902fa17bab5bcc0706a62f6a208c4450892011420856b58eea126c4884d5985be3562992c2f7052948ce919913d097a4892424c1cf04a206341548221264a21222f1c7b70f5a3c4a259c6690e0a178a20fc573083a049c2aa85570966107c01a441d896210742a956b385ee0a421c7c38f2d155ac60b8815e963f175458f9346ad5f0954a0f53d9892202a4a97844527b223dab56c6a30b4a11cab55c67b2d53075c10556a7863a059caa595b3279955ae18e86612ad61f44aa556a58cee1a1467956a3865208940e39202ad43528c32a9688ad3f0b5c1a69238ad3b1cec3d0569b831a4e2cb4cc61712b155ae0b381cb2ad55a5e244840f29b155be2b9934e895712acab754118812158ca08491b8f22192c48d56958b8a1b12aa5c24d0646552ab49c70d10b62164802883d0bc61d6413c4efb8c3a3beab36c25b2cd9584e2e69612a8f71dfca3d410387ce040a1cfc3ed073d5a462669552aa730454a9c550988025422a0ac72b28294cd63bf9334a74f01549d341d986820762288c3e70a2159d605d9674a89b1c1ca26459f810a167a665c78119954bc624d92f0a84b1c2ca12491f8372247ab45c6a52d155a3e33b9686ad1b014403d41f3822a07cab05c0bf2c15)) (q (ReplayFast.packedGroup 6 0x50ee32985529e434f346db4e659cca1eec79047e18fc221229fad7f1279b2ec42c492c92f7650ec9a882fb05364fd4a6a8c2918ea2fb49e68bb8a9ab18c461e53f58b4e5fa436e86eb27e950eea6a86772ee61624a1492c92875523616d82d91af950eebc897fd17f140e63dd8f349a031c0481c4bb1ad0e34045d8849b0e021cb412887772ac650ec63885212db6164c47a88c711665234a1a8c8eadb70bec14d968f86c64d82a1dc631188d348e691978d1ce92ec633b97730c624d442c497652d1e1b749b893a10b260d2c5d8855f27c223d46158bbb119a4e349df4bb197622f92680d7911936126c31887010e5a1d3c128877705365eec2c4942925920bccb6d855f1a0240e62e59703073a19aca1d4d01af221cb412887771cf6340416d9039277d5b6ebc88e471b123ac4ba78ce697632ec4be48c3ead0f36dc24d86310e5a09443bb93510b124b24b4398010f763084b7e8c2aad0f5eecb8454d5af225eec2c4868b28525ff4964c6852d0d1a2e6df87bb1af918c634596992ffd18b624d85610c7a1e2431686311176231c964468badb61ed4bff868b04a2535463c85a7095651046368c8b17ae5d041ac885929255356b6d87b50d160c94380849b0ac25f8ca6a56dbafb65fd4bff84b70e9e558cb6d85a7300631f2bedd7f52ffe0bec14d97db18f21eec61457f5affe5a64bfa58038b0e4b740a497faafeb36dc24d97ff0d161c0439682510eee0bec14d935125ba4f7c1a386dd2fd216b4c0087bb18562ebcbfa8c22b00330bc641974f17795ffe692979119361a2c2c892dd28520d1cbfed791186a3224ba78bc2aff71244a8f93a4aff31ac480a57f79d1a1eec7ac57f58b961984347840b03965582bf5c4910d855f6e2b797da9d030ffc29d4c9d8b4e3272345ce812d321a2cb844e818d165e445fc4c9da6e21bac9de468b8d16157417d829b1d021edc2b08c9d18525f6e20985a72fd6154abe1c5ab0e8a5fa2345c68b2d325f0cb84cbe30f762fca345c5872f861a2c24c87012f225c246e287b71af95c2696e9429068e36d46be970919795f0e3458c9d1d021ed43db84ed0e021cb4be185ad0b4e30bc2488c29093209443bb8c232e66231cba088bb185a172cad58c2aaf871ed43db84b70e9e5b6c6174e819d023272b6dc4910b0e5f0c2e34e819d025a6635093a49d0359a46dbcc930f7630ca64ecd251939349ebc88c349a4b5e44bf94c9dacd25fc2345cd2717d61a2c3c08d248d173a04692859125ba50a418d83470e8a0944ab185ab28821e8c1a5868b11d24b4c18193cb19391a2e6db87bb1a1e1a2c6bb4db79b623454b4c8db69d035e443a782fb053637142c882f31afa0b6c1a68367248d349eb348d2718e21edc6134d27acd2349625587010e5a09443bb97f50e8a558c2d587a328820d2cb6d82db0eb2349c3da8e6d1cfa5f6c6924d2784a21ddc7388d271d025f6e24d8958adb71c0439682510eee5f6c3db87b51cda39f4b6d8d24afb71c0439682510eee324c3dd8e711a4e3a0424d97daafeb5e44bf897f38f6e30d2bf8d79119355fbe2d393bcafdb0c8c68657eb8dd65fa61b187a28be74f5c2f9574d82ba0682a1ac74328825d342c99434afcf186c30b8db0af770d14bdd542fa85e10d2bf2c49b09323c7abf1c35917ad17d633e85f4afc3192c3c957df90b20c22beec08510195f6e30d8958a79709449e557d99cf6187474355638b56558abebc1cf06055f561c383b8afa71a8c23857d18aee264aadcc1132b715f3e51097b716715f3627284e90a660ee2b94c66f2e515f2e329844aaf931bfc12882d902ce552c191979f10b15f1e3bb81cb0cce237a64ec1cb19395e463d887a92f2230cabe1d7c30a755f161ff84e8af8719e424883ff2d9f5b3c9d25409a8121e6228ad7ab0b321452be0cc8f2b56321abdfc39309d15ef6462854aaf231ebc3d8979106b6162497a87910f1e1c7432f86770d0a35e473b969319b15eee38e93faaf731624bbd491b8ae2246a66eccdd1af55ede2c184a30a56516a66ec34119b90f5625183d4af6b19dc9ea43d58a560f52bd9d4290f1619dc73b57b1868a35e2bd7d4290f1619dc6d857918f625e44bd6c7a9186550ee438875728755e461a283470b1250a43d88baf0f622f8cbc88c2aaf1f1a8cbc757ab8d3216643cc53f38aaa155c37193f2af531a642cd8798af33192c32986be83ff07d40ff865caa17124436249598b9a542c4ac4749a71225621e8c7490d3e0f4430657038b960e74b814415814e1054224557583ae55d2baec1d7047d5bf638085cb2df905ce3908172adc3073cbd255e7af321e2aa06d6992bce50327f8c6a31fe116c62d884192dc25d72bd3c67b0d7d5e961819387a70e1e22bd1c69f2c495e86371864b0ab15e7e41e8278898b1c04262579d83864c2abcdd2e10fde4d62b7ed6d52df95e663718552af2f1b749d05795838259ccad25793831a216442382a8af230d6cbc0463d9252248c45d88c30c795e3e2459376af1b1cb40c689590eb20aa2bc5c1cf2ee15036380940c8d1706343455307a60e0b3abc4c661044e525cbc3d3bb24055e16126827caf0709340e58167061256cead9827caca70cfcb2957818cda5a4a168c34505a15dfe45d977d918e151ab49c24d0646552c0b39692aef719dc3c8577986125dde97488daaeeb1c741a2878eaee7) (q (ReplayFast.packedGroup 6 0x1b2436786d7124955ee49590051229508633587050ac61e229dac5cb0cd6101c40a422186b24f2c0c693b5044150560e2829728420a4a9acc1c7044a23fa99cc69526714cd68028f20a64b022c01a4609a7121822965c6950786173440992cb267a224cabd891ca4e7071403a804300824c926dbc231175117ce3a186a50be65a2a391d3590be717cc3074721a2a612fc939471d8d2a593a0e2c1c50e3a1edc3da8721266a1b7461794d518511c8639181c50e3a1edc99a86dd2702601424c872b0a42308cb99840b0b2a231ca0a88b3078650d4616471d838a1c746db93350dba1c8c0e2872129aa4dc42c9980d2fe24cd4350871d274a311ac06c71d18f9602e30e86171cf960266e882ff1bf537ae6f582ff1c5d60160e298050f6e601499a980903892d760258b5cb013309cab187b5185d601638e8c71038a4cd438e95631b6d5ebe35093768e475ebc0e287b70e46309299ac1c5300a1edc99a8c34927f172c49f578b8eee5e2a2bdc4130af5601e3db8e72ab17102cac552bd8ae64af2c02d3350e3a326ac01c7b71c8d371e1ae835f1b8d60063d88e7098b731742cb8c5aafff1a8c23657fd83e203040f657f58aba0aaabf8c8f5284a23243ab90051a4924fe336893eaacf15cc096956728394cd60e287a9038a1c74bf8441988324cd2bf8c7b118655ebe38e872318c95e563d78f0c8e2f156c2db8558838b071438b8c30838b5ebc0e287170f5a3262b9cd73909fd5c9e0e79726838b5e5435097af0e421c5c39186fb0dba555c9b893810b2607129ecc1df0ac24ca20e2c6690ee2172c6318c5518f6077c2b0840b11921f34802892d0f120c6cbf88bbf0cf62f6434e81c527b23112bf8c771127e2f629ecc58727b15fae24d839d0abe13222bdc57b088552563b98699080e237c42d8937292a0c0aaacc39d2ab23c82bf1c819109d4cce3b9825125da4ccabf0c61519195f6e3d58c90af93185448e57af8e3a1c5c64b57958e3a1c5cbca8c96af53185494f579faa2e1252bcac71719221c5c3dc8c30af2715cc96c57918aca34945ad87889e070e7469286af27451c8639087171e063212bc6c6872f193c0e78187210f6e30aabc6d2f727295d062c380a92ff5535635095569e871b8c36e85a729aa555a785c7af1e853c0e390871d190d3bee77e8f0b0c2e3c0a74bcefb1d2d3b2e72b8e530c3a3962763cecb1d9a187476357098c3618547a357038a6a1c543b356fd8d425b9e39d9556ad6b1c4cb5a56dba58a49c2b5ac6a10e7617b2b56c8f52ab63c82a95c4912a555a7e236969b87f60f6a2f6c6752c4a17b4b47d38f0ec9024e04996e6ad0f1c449a055f1894a15b42a955e78e3e1cfcad2c52d0ec553c60dd815d26412d760d28b5c815f01fc05754c585f214dcb1e80faa91b042c083873f2a7d521633b92c38e221e2a95fcd25073a5562817c7bb1c613c9e1949484881f103c693c48b0885211e0c68e828f0b1e142be92be8fc3005c40781208e930dac18c468b825a5c3a2b5c8b1065e059cbcf89288ad3051c2e343d5866e03e439194528687160ca2d42ab893a16549844001ab7200043ec42a98b2a51c20b5c16b1a4d062633c97ea82d75e4417d874f05361edc0b5818905e60aa46e28349063a0d9cb4f42a98f6e06243f087bb0e361a2c2c787030dfe5eba0c4c7b72f220bfc0c48c9b03170d149b24189af763c520b5c2db069a1edcbc8825105fe1ddc17d872d0e9e0a6c0f0834305e60d9481787e11aee37146a98583063a1c0c48395f1039e491c3a4885b10b23d5441e8847117609e415582a92a0e062c0c487f90ffa2064467816b0ad215ac335849d2e4e3c9c1ea8eec8fc35e4417f874f298a1a2c78a434385b60d343db979104a20bfc396874f053609941a197f71e2a52346a9969b1eaa1a7c07c872306821f84147829327ae1bb49cd43ad868203e4a1992c329020eb4a785497819253d2a46cd771b8a51bc7a554838812237aa33ccdf02ce35f29fac325064235f29e6c88d27454f0611e9794a66b1234b5643d58b520f52938c7312f513c8638594828c131cbc3044d258e1649c248ac66d292d1e162be833f025a0c5c37297e112290ea637283a88d170bfcbc8868b0cee4cb4bb98e5d1b460d342c492c92852349467b468b85fe5e4412893350b1e35dc9b2942906360d143c2948d0d163c8430e8ea50f76337a99ace5d0f763c3a961c681068203e4a19817b042252041d680a50bd13c86bc88e871b7e5d3c6844ea58cda525c0b393c09aef163c1a3868525853496b538f009a47321c647940d17b51d2639693cb1a02216c3ac87489a030944bc993ca99af169c2b88c9f0f16579c36e86532aad327e2d386450c96555c3758552976316ac9ad49018b2a4bc2422d46710251e1673d87bb1e8918c62b085651d490bfe17d829b1a4a3c8417f85a72d1d0bfe5d887b71852349479082fb05362ec41b193a10dda4e443db9563184e0bfc185c35917950bfe24c8d251e421a845d887b70e021cb43a782510eee0a6c2b0972506361e1419283270c6210241858d0105fe335c2e696b51202558442288e911561a5c6918d0f193e19d499a4cd79aee335c73a940b0fc3569417b46318c621c0439682510eee334468e8e3f0cf61a5c4ac87590fc13c865d887b52c3134966928bb197624f349fa8f2118fa169cb6d54d58ae6) (ReplayFast.packedGroup 6 0x28bc19783271ad50d2655980410cb21bd42ec85d72b2a0c5c700832719be03d4052803486870d0c1a48ba727ce610c32786470d7e1af40e1987e86870d249f382eb1b8a57341a198233086193c3238b2b1522419c82e4b2b86924f9c1758dc5174e0d0cc119595029e196437a905d062e0c7471b434986864f9cc1198430cb21bd47fe93a905d604e4595849330ea0d2482e831706560c846b54b2b85d600fc5958b78a753193c32393ad0cb21bd4a6882f920ba0c849b68a7902720c5a9b6c03f0cb21bd4aca831728c6029407a93469ffb0d0c9f398430c9e191c7fe906786921afa7fec343007e608cc21864f0dea174c32385d90dc241741958321065a3ff414b8ca90d7d3ff632786570dea191c6b58a332cce32f21a4c20126990d0e9f3936d27520d241a1828505120994c11905d06e20a6c7db9067056a52f47e94343a7ce4db49d4834905d2608cc32834329a23ff2c40c7b71d85518e190832d199d3ff67bf8ffd20ba07a46868321199d0d0ec3298430686193c32385c50d790d0e9b693a90692518c379834330f7174c2eb9655077a161cc1c54638de64db49d4834928c64f9c1749823308661ec7db908d20e612f459a987fb04e4e62c3dd3e73086193c323934d0d8561969b693a906921964323834104215e46334979086934f9cc1186590c8e566c1a4937d04190d261a4987b30914ea6c2193e730ca2e9c9d45865b0ca4f9a9d4c64700de4ea2c3dc91320b957566a987b71aa14db69b693e7308607849a69862a6db4db419d8bc2a6db1bd432c83173046610c32b8647025a04dcc3d95d52cca42449b68ba716c6158c574587d842261ee4e789cb2cc961e60dd9356b0cf01d411f53e78baa17649f3959730cd61262e98e8d1a1a371471b831f30923fbac33d3e730ce40b4c1186e90c9e195c32c86f50c8e0b2cc3c987b06d208fcaea9666b0f704d4b368368b0f3196437a807506d2599418b941d028a568c5fc5877acca0c5ac3ac64f0c8e1b0ac33c043205a1ba432786570dea174c32385d927ce06fc0bf93570596599c1b453e7b0c6610a298c531088e4f9ac11c6e90dc2608c3b298669fd33fa42ef901ab0e710f41dc5871808606fc03d586f8baa175c28383dab0db3f9c2ef900ab0cf174cc3685d30baa619cc178f52b0d71364c2758678c2e3262c31c64f0c8e1afac11d8430c9e191c35f98670386618cc21864f0c8e175435e986f30d6608c9cc586fb0ce174cc36c5d5305e3d22c35cb890c2e2e822bfc57f077161a678486171e25619ec319865b086191c1758b2b00de6192595d8430c9e195c3798647156628cc19587090d7a4c3424693a50a5e16e42df8b0d15d22cac2a982a916c56196c2193a98c9e191c35e93a916f1618ec21864f0ba6191c2ea86e11e962e9c5d18f550c2e3d6c35e8b61275201eac30c5d50bb2565ca75585b828604c404b5851a4aa3d2aba9c6472ea561267a581671a19611e2ec85d730a14d0632386e12681610ec219847192a174c32386e130920bb43dc985b26823d2ac2dd85b30c207841188247205161869868535309e41ccc308ba7174646e2c30d5eb2cc233dc1ce8ce6b0b7191c2ea86e10c2a4d047aa5849b0863254af1d8490ba6191c2eb86e10f765fdc7a4932d27be3c4c1de95e31d85610ec238c950c8e616c17597733085616ec238c9530b657acc2182ed15662abcc2fd1b926196176126832504f1616e6be959b309a174c73d8cdf02ce3ff2c2ccfa5097a406ac2bc6470dc205240a58792b0ab01dc03986e90de61bd437786e1028e04dc9a958538296110a9f3ce7b1d1a39747338e470e0a4f9ac23c6470dc24d04c2358498baa6122c28c1272705613e1ff9654b09b174c2ea8e7b0c2a3a0ac25cd29044e337ac24d6c10c3a18547a956c18ba61754b605847b0665fdab60d6c11e9107ee2e985d903f661160df817eb0873a2c3da8e8cafb35f64745584182ce3422c1fd6f710b160f6126870d0396059c901842504f160ee7fd85df20dd60e632b86f30ba6191c2eb86e107fa0ffc22484e5077960dec1b834526f960de6488e870f6e3d62c1ac31f06423424af58f58abcb0364af258338dd21b843b2583184e209cc8ec5789838e5e22c17d82f1d061edc7aa582f8c2e39ec3db8f4ab05b14bca54582b9cba1ee478758298c9a195435f57f7b0525fdc7ad5829b0521ee43da8e8ab05358dc7435827b0462e8abedc7a92fb55e56bca8f10ab17173434a958ab04b1cbc28a5823955e1edc5ce582189464d72c0fc28705e1607636e86e32d79446e957911b08a64aaac0dc6a50e865c8a9fcc71127f11186351864b08c21af2c0cc3fb080211b2c0bcdfb1bfe1ed46fe5671897659c2c0ac1bd264103be077801102d95af602880550a39500e37696bc8163500c05858138f5a37ea2f9c7130be558de3db8c90921b1d044864a87950e2a2403d533f81a2041a969c0552c6d212e34e8251069a1ce40c6933911d223bc96987cf10964f2c99f933ab0232cb499c5155a4ea455425e92868fa34f8c3e896a2801f01b43eb88870fda003c1e3568385ae5a0a110c69704414cd699a8936b01f16ac3d1580d8b4e107ac02c3f907b55d0e12687092f494ce639a9338ac9f1df4ba1855a8f331cbc3cc45518dd615443cf4d018e6e3402a1ec49b2879451606191448c87190cbd546d58daa))))) (q (q (q (ReplayFast.packedGroup 6 0x1548168a4520d218048394df1826203446f84f5385360a8c0838fc49e9f09bc7d6814520893d060a490449e17195c323985329b537ce3ac90728f4f0d2c3d34df180a2025a6efc1a90546063a6ddd0710f4f1e9c3cb83489acf17542ec960d0342402a6adc04130b535461f08647265a324437985d30dc213841fe959f1a0a5c240508d671cf1346ebed8f0b1e8d341630b861519210d261a1834917ba0d4c61a436d869a307a1a1c34318110d261b6834306924d046f9434986860db46eb83490dd21b843b287b71be10db6682836d1a5134161a486e90dc21d949a0836d2ba906762ea85d903760672069c0410bb2175c04680d30069211e0e597a48e9314bc0854531945e38dcbf68dc486db0d0c2ea85d903421d241b290070a62063468d836d20820c8418f8f552bd634121b6c5d50bb20d0c0d0874906ca401c0c68349206214c416b8dbb06360db41a28f5486db17541a185d903421d241b29007069240c429882db1aa206341b68d1a8e93196437a87491bbe0c5c0fd88471ab606342ea85d31e821bd432c831706920cdca0f8dbb1a0a0b5c0b38fea9ab7211c37a86591bbe0c5c2ea85d9068606841a486e90dc2400419b87651ab5211e1a186590dea377c3a4831703f617542ec81a10ba639ec4238fe7066e507ca334ddf8baa17641a181a11bbe0dac8034ddf868617547a7818d170e59923a4c3431bbe1d241b590192846085c7c647498686196437a87489bbf17542ec834303423ffc61a85d50bb20d0c0d0834906fe40021b6c5d50ba63d041a486e90dc21d9c0e7825105f60d0c32b86f30e0a19a4bd2855d1bbe154c9c1960f06da3f0c15190309bbf0d241a186e90baa3cc42b097031bbd346e60b818d1a35212639b869706b221226a8cf531be206346a8434986860d2492a9017209e5fdc7f49028a09f14d498650178dd21b84c2796550ec601e417b4f7180f20bc2653cca730963a1a050d05d20ae3fbc80b8f71209e10b40f286b301414d1e2e986470bae1b8499693df077949561a4930506920d0c37486e100f20ffc3b182f6a0272a4483a4e838ba6175cad44a91a10e1804806490187de0fd4836434992020d0c1a4981f15210d261a4864f0c8e4eb2548c3490686193c32386bf03863a0cbb985d50686176432383490c9e1afc0e1819d120207ec37486bd2a4e2a442e985d70dc2404c9a38763305e3d247a9939724aa61b49e3c60107b241a29a3c5d50686176432383490c9e1afc0e1819d120207ec35e86e92a4e2a442e996cd2c2e0a2c9ce806f268e61b49698b890c024db683485df1fe9404e32383490c9e1afc35e81c306861ba4a938a9120265b34b0b828b00de4d1c7f48b34a0271ba437986e109ce1d8c80952558bbe3fe425e8fa0a1e73dcc7bc84bd1ec124064808349068640a6374864f0c8e1b8435f87632d99404e2e985d530d23c02480c34906861ba432786570de6174c32385d90bae1b8428f90130d7a1afc3c693a5272e549c2dc85bf03865b342a9961705164e74037852f006a2e9c59a8b4f15d22c345b18707073a2402809c34906863fa632786470a6a5b3435f4a9186920d0c32786470d7e070c74197730baa0d0c2ec86470692193c35f81c3033a404c7a786470c9e1afc0e183430dd21af4a93938f00de2a427a7ca51171206344ff4e838dd21b8487982f2869317642e98349038205fcaf5959b05123a0c8398fb71e9e5fdcb33930d097e17048484f4f8692566c14486f30dc24f1a741c3492b360a2437986e1278e17642e98349038205fcaf58e830692010cacd82850bb2174c0e0817f2bd63d3cad082890cae191c5ca8f451d0e3d64a68839d1c623afc19080a9088e58fcc114f4fa08a3a0c5ca8e87306a53447184e838ba61754c2687b930a10d261a48e83038640a47a7905d1fd260da7a7c5d31e8a2e545c885d51e9e185cc2f8c90a0531ba437a86e11d0630d4af1930d0a721bbc2ea852f274e0d0c2ec81c3033a174c3dc8fe90d5e40a48068ff720ea41ac30085df1e8140a62e986470baa1b842df939d0f1649527f4c3430dc23a0c0e186e921e60d2482e8341048d3a0e61a83430dd21bcc32386e11d061d8c17997f729221e3414384e72bc637b46488e3105fe3c3a741cfe90692195c37985d30c8e3a0c7a293412fee3d642e085c50b7614d422185532cce5e44ba2983a9fd3174c32386e120523fa47a296c10f721abc9868f4b204216fc3c54e838d6a1ac42e2908686930d0c37486590dea191c370831b0f1a0d2414b82f321e601c403a81c30416534474143498c8e0c6c32c83490386082c03880410dc21e34a688e8305de5fda741c31b12266122298c8471a510d261a182f105ee1ba41a4952726164db4559434986861b8418d82f7261a147c17886470f1a195c2e985d501f24db473d8ab31d063a1c746930b0c2a0d24298536da61a0104370864706361e349b68ba723714db618d86590c8e0cb4190984114f2518c9b68210b083196437a8647062e04e4c3e582b9d7e1ee47625823a0a6411425e8faaaf233d147ac8ebf2eef1c2cbc85667b0563c52ae6d859204556567a298411b7d534632c86f530ed377e784818d1bbd211e4238dd6a7cf585cb2553a99c020d646eb5067922a5ddcaa54ffd8ba61764c224b2b9ee610b48354343a6820d0c61a4a918c9e191cc3f86bc945f) (ReplayFast.packedGroup 6 0x82e3d38ff3024e3f6c065800d2066045411c80eb0ff21f9480d820b1ee60794234420ba0361e9c7f981271fb6032c0069033022a08e407587fb10a20694105884f03c63d02427c5d30baa32d465b884f20e5082e3d386590c8e0524105484f801a40cc08a861729f91e9e0938fdb019600348198115047203ac3fd88510ff21f940d280e50ba617647c68183203641cc0f084691ee6081482283790eb20b9a234c0810182027211cc1271fb6003481981a5022a039401c86e90de61bd437785d30baa17642eb86e104e609c47f9904500863e340c08a6303064c64102901b00f241cc0f0900b1ee6030402595d30fc61f5ca8c890120d256c49a94127801a40cc0938271026a4112093c00d01ca195c37986f50c8e17642eb86e102663dcc11c8ff3052a04d482295e103d2266c4cc8137024e41bc274844b196632c42af8cac847304cc00680e50cb2174c32385d91f1a08e40c18135041d08e600686f501ca1b8409a8292834b06dc839400d88d2406c11c81a5001a194407286e90de61b8409a8133026e41147b9906f09d2079c060809d00fa01fc7c7967920e202dc23385c520d2144c83684f109760df472747498dd2193c2de87a720e111a611c846902663dca234c469001a19443a48f8f00fe213c04e474988d2069411c87490dd21bd437085c525fa1d8c9be446988d2069411c800d0fea1ba43798063017603ac7c780c7019259e40468fc5016e04242e284670a2511a6132959b1fe609d48228135047308e40068fdb019606943fa8dbb01d508e600686511fb608e47b984691ace406a6ddc1170b8a41b2234c0c108d2574a6b3c265034a4df42e2930c84733f6c11c901b1ace3d04065800d0fea03ac13282752b363fca6b3c1a5007e003440b8117021e41b47e2840126025a3480581c11fe6052482281e32bb908e60d2803f019600343fa81c3047203ac08b810f20da3f14200968c847317642e98ca91fe609d47a041a58472406c0068817034a402c17e906b0ca2193c3238d671ee6615c0a4814b208a41bc361837d0d6a1e1c7424d67813211a4ae980a31fb62cac09b906e88d3174c2ec81e103ca538c7f94239801a205c0d2900b05fa194411c8f8f1ace3dcc03f809d03c23ff42348ff29acf070c6b38201047d359e2ec85d319523fcc0d2900b001a205c82295dd109f07849a64239801a205c0d2900b05fa1d2411c47eb965605060a0906e8e93013c0e1800d0ca2174c2ec80432b3605fc654826503c23dcca8195d3021e3f6caf28fc48473003440b81a520163fcc11c8f7308d311a482281e92bb911a67b9800d102e069480582fd0ca204d40a68fdb20de2cacb17423982923c2c11c904485fb41ac2e985d9018a02fc061901b1f1e3dcc0a48ca91e1641147f9823983c25772006c00d034b06f49ab400d9002039401c900b00960bf40068fc5021e3d3c0d287d3047241ac06187491ee508e60068fc5019208e4400840107f211a483647498dea174c2ec80c52036070c654814925fd08e60068fc51002032437486f50dde1754370823920da56bc9d38469abfa41a211cc00d1f8a20044828df30b7241c20d2cfc50baa175c1f0907307d241a41ed84ed1209003617e800d1ee61fac234400d801a418411c87492036213c1f081c305fa0bc4805804b103e00e42e985d919523fcc0aa81a5032241cc300906907f60fe4836906b022e36ec3e947eb8fd608e405d80ae909f070c9f347498e92030405e8837909e3dca3a4d00b034e0bf40258039106e359c3e981170e9241b26b3c90120e520de006906105fa1964afb8363283a0bca11cc2fd201608e480d821708d33e3c1a1d641020d08e6006906105fa0dac73f86e90c9e1e7a006c2fd20160d2c0068215203608e41a1834903860d2c9a682f11b82371a1a1c6e90c9e1e8211cc1c306960d4c1ab96cd048a20ac1a1400da01620dc7f3901b034e003483580c506ee1ad411c400da0163f9c80d864f06960bf437487a106921e5c8389073103e1fac2eb94fb08d241a47c79535017a00346b34fe786961ba43278fe70f420d227f3c79720e239fe0e182fd2016012c479803905e20bdc73f906b1b763f9c836811707e23d3c3e94fe7a0d61d3c281906920e6572430081ab0d5e18a273fc1c305ee1ba4a93930d2c2e14140864dbb8dea174c2ec86e101863dcc65492fa85fb402c374864f1cfe0ad48308dbb05fa045c2dd906c85fb0ad4830829b103e00e42e985d91e9e41cc4808a451fd205547f980432b3607040bf82851b82411417e8f8f017a02ec7f342fd80a217542eb95e51fb60bf460b860120d211ac28783de9fd355040c98f8f0c0202e423590689fcf3dcc654901a9e9f06ac8394e7f85362004aef8fc49be713b42ea85d709ea13ec836969b20d1291602581ab0fa507ee0fd829b05460a747a98fc520c2006c011836302160daca68833b2ac6090a0fdcdf30352191c2ea85d703f63fcc0aa90731e9e0b8c522884d03c22074121823f03264e5c03c93c6948b0b8cbf18168909f575c7c741fb8352174c2ec804303f606fc65494e9208a3dcc13282e3109e39fc01b81a905aa012c8398601148a41a403d83e107f24de4061906a9cff0b5437486e106f61d942ea8e7e92030f8448083e91f8761bc8344f8d8dea1b840fd829329d13d3e13294e91fe609cc7a74a458baa)) (q (ReplayFast.packedGroup 6 0x55f4a838f770ff21f94b22400f815a001c20a80b3001e06760a181471201003e059908707d2195c1e0864f015a11c42ea8fb11006418c00786c1033a404c806821d1a6906760229301033a0ffc14d82b920fe3f24a8794f71002194421f46c1a0c6421c32785d30c8e17543609021043234cc69a86151a6d003e8318fb10072421c1f486570782193c0568471008e174c81a81b7022a213c81095d104320dcc007940f0c2a34ca427d0351f62421c02286e90dea174c2ea86e11f1a3fdc14a82731b1e36345088a910c2e06ec6c996330ed1200e7d886570c9e02b423886f50baa176437088032b2e404c42790351f1a3fdc14a82731b1d213e2ea8aff1f6201142e985d7271e0ffc83f884f077a3b2425d85872105213e37986e1282d200e01c9087008e02b432786470d824084ae881b51006213c83f81170fae1f8c21f87ed29ea3f24063964a887f174c2eb84b709760ef48418423087e59147bb484fb09e12dc3f68fc90a56532a401d087206a1ac41bf8e4a816702cc2e985d707fa213c1dc40b387fa59543f58e831efe31447b580b3100604c47b048038de61b8407287f18b8a13923f6c10f292d02ce05e83fd2caa12dc3f580451eca02cc7b194cf0fda1fdc4018cac81673d9404281b5017a0fa402380ad00a25a3404b80c701a23d84a7a81151eda4c040e08f691ece085c0aa80b32a6a208c3f84c518fd63dfc3f58e8307fa174c2eb83b90c8e1754c3c8f690c025bb4628480d8a8213ec4064cb18b7a3df2657c13109c932b6a8380cf1ec257f4c358f78909f108ca774415882a213c0034b2ba11213dc7e64a63864e1e22522c4990991213e32b83c10c9e02b423c84710ba6175c42789011336160c1de4a09896e1bd42e985d50bb205fca738a63148a3fbc7fc8a092c0e3e9caed93b0948b2914829905d0362581a531cf611f563e840f48a0919de0c94661499b815a161c480484f8cae196437a85d30bb21b84099814b30ae05240a1831720ae3ed44cc943f29ca174c2ec8183148a3fea20ac6570782193c056847908e20f9405f8047000e196437a85d30c8e17642ae884f120204ccc2b814902860c5c7ec8f9f13321054a1f899b2caa539c0c18fd5148b09d4504cd611b2a0c9c657499b808a174c2ec85d700e601e41ff803502fe3f947f080c71faa045c25d81b129e9266637985d30bae1b841de83b907fe1392480c6570ba6191c2eb8449077a0ee403988993071213e2ae86f3015a174c2eb86e1109e108c1de83b900e60ffc272889981ee356a427c3e5017e120444c889b2c151fa63f48898906f5f6c42f47eb8ba6175c1fe98728f4f423c83c84fb1f991d2611c82fda10a114c83d423b9fa208ec27884f51f8d08ee83b84fb1f9508e622b845920e908dea79809c840b1ea463d41f383e60814632856318b908162af856518f907ce6238c3d0ac230e2003c1f320de001c7d686570cb21bd432381430262051422590452ea60c5c1028b2b0f0e311a102c6e90c9e1d242de90610f3e0da20fdc7570d5e32420f9c007028e3eb20d2c6e90de605a602880550a3105060279476824f195c3238d2681a7191cac9408b809e034a006c5d50bae6012004c6512ba5001e003800d206603940d981af20363e347f94007824e41ac0069033022a001c7e280c901163dcc0a080eb0ff2002440c80c505fa406c80598610339050600690330ba61764132827304e23fcc82282050305022e0038fc501920124093906b001a40cc08a80e50072174c2ec80c3001203ac13282731fe63e340c1901b20e657240f086b306fe08ea004c049001a40cc08a80390ff257249bc4007824e41ac0069033022a00e402881a5000e1fe40fd80091f1e011c3e98651102e022c7f9827303e603ac7ed80c7002205a41058f732c8a07a459581412089082e2ec85d7007e4c92045c12720d607ec01c81a5001a40cc08a80091f1e011c3e98651000e1fe402880e50dea17642eb86e10086082c132829301d6031c06580351fb6022c7b987eb2c89082e00680e51f1a406c0239033022a00e42e985d92632060c805907303c208da004c12720d607ec00387f9034a01440069033022a00e42e985d90416406c0048ff3008657947ed80cb01d60994138931903064114805907303c208145228f730ca211a2004c0070ff2082c80d812720d607ec0d28051001a40cc08a803904e607cc0758fdb00120044af287d3007e205c7b981e502d1082e006903301ca3e347f981f328463f6a0fdc0bf018620da003c12720d6206400380c505fa406cc3c900a800f049c83581a5001a40cc08a803926f2012c805800700f24d5a003c039024e41ac0d2800d206604549bc804d20d2002400387e5113e17542eb83d907b661bc22784ed20da28dc24284bb20de07ec105809d02963dca105c04b2016078411888cb203507ee025900b0012003481985d303f64c647f98273141107ee07286f50baa1b8413282952a720a6c97c41a587c20fc41f28fc320d9049e0069033022a039437a85d50dc206940938fdb019607ec132829501d63e343f9901b1136082c7c7837f2a720a6c97c95ed2015082e00680e50dea1b840fd82951f1a406c819837f024e3f6c065800d206607ec13280e50dea1b8414a81a50baa54e414d92f9201659047a941fb801a40cc08a85d50bb2082c0fd95972015) (ReplayFast.packedGroup 6 0x195c2ac80070726191c22181f32105022e2ec80190ba632a4379800707261b84273808b001a06747da8fa12b823edc25c8ef0833b001c1c985d3097a067483e90491fea4db4ae7419d81920672105c0190de61bd40a0942301c5067627b820a80cf006437986f50266038c0a0806704763e5427b819c847713b405f80bd2042408c00684f7203d06767c38f91087e5742033c067033a02f47c080c904163e520a0c03f0bb2175c0a0420b80ce001c25e8a36833b001c1c990231f4a57340648a3681171ba4379839f0a310066105808b0b8a030405d80c30dd2193c32b8f93204216ec0279879210a1e7c1a4879720c602d405c836b003260649c794ea8117082c061800707261ba432786570de6174c32385d50bae1b8404585190a2e16ac2d4834909020f6422390870b6e1e2ca1386bd09c21472045c20b0182001c1c986f30dc20674233846d08ea022c2de85c30476143c7e64475800e175481185bd0b8661e411d9089201e10bc750446d800e0e4c32b86470b86112a045c0bb00ce001c1c986e90c9e195c37986e10b7a170c11d879f0aa613841a48475211e3e5c0038c5b08da12f40458fb488db001c2418c5b09723f8a233c19d041602ec06180070726193c32b8647088e3f2483a8f9320fe13dc2bf85b7210a11b4233457fa0fe001c1c986f30dc2420c287c4e108eb10bc25c8e9288cf019c24193f71fbd067610580bb0186019c00383930cae1bcc32385d50bae1b8400683df088e3f247c9907f210e11ac84284f509063f7c04584e71f6212f40ce420b84163dd423a8f77017e119c7af44758b8a10fa233c20b1eea11d4033800707261ba432786570ba6191c2ea85d70dc2119c223850f07f617041ed879f0f1614ac29783491efe1af428ecebb1a35143e00383930cae191c23384471efa3d8c37486f30dc23de428b84f51efe120c7b2808b21e6139c0ce448389ea001c2e980cf2b7231ac1ce8c3a88eb001c1c986570de6191c37085030b6e16f47bc844b1ef613847bb8429097230e221fc00d073f0fe4ad7420b9ec6082c1cf84fb1ec203240038383072610fc2288f770b8a43cca7c439f8416001c1c18f6300c60e4c7be8cb11eee16dc2dd8f7b21e63de421484f7073d082e7b1820b09f613dc23a8f7c8417001c1c18f6304163ddc05f8f5f01163d9406784831efa114421f448380c6001c0a38f7b2c7211d62dd8f78841711d46588f7f1ebe0f0400386e90c9e195c37985d30baa164c22c851d08ee3b3c76885df0c2e082c76a82d5306511d61e086e90de61bd4370808b1eca16f47be851d2c9e051c00383930de61b847bd85c50a823de427084b91ddd055623a890480cb055403380651046206c46a81932bea0b64313443f80c6019c21f446788ce12062ea85d72cb910fe080880511060f1220ac3e926f10bf62e985d92b8632a49d84239a5be577a105cf672b8a3db20fdc4bb146e57e4063820b1fc9067637486e11de61d8c77a41818ba6175430e861b16c902ce1f88481273e148a056c4f70fb10236595907881134234af4907c801f02240468150800f003c00340978d5e567a003c007012e17141ff930528a261ac4cc984f0c9e195c32385d50d7a112405685bb0a5657c4498846d29da0286374864f0f3e0d2441b8f98812f001c05981810b6e4d1c323864f0d7a4c3404b80a10b5a0d240ce95bd206e32443d987ab1d11067605080790cae1bcc37a85d30c8e17642eb86e128b60ef4224943f02fe4bea050c6570de6174c32385d70dc202820c0c64f0cae174c2eb85c7012e11b41fb857f10ed02ce98680070dd2193c37985d30c8e175c1fe8e830fd60ee498296ed0b7a12449de965f0f3e0d242e985d51a365f6c42f908b21261d5c6828f50815b14d4c2740978cae1bcc2e986470bae1b8404b80a1acaa0ee42c184e50286112204bc0a1012e3e6a050d4ed016e01f405081470b0661ea050c6470c9e1af498683e100f201cc9a380450cae174c2ea85d90bae1124c1c83bd028a03e4a6895e1030256f41239037014235444898f50812f191c32786bd261a3e540fd8f92801f001c32786570dea174c32385d50bb2175c37080ad001e113c98d80972caa0ef4c27807907fa02cc11c82fd0b6e5bbc9d2930d033a53640a4817f052e56f481b8fa71b71025e00380ad012e06742ea844f263608e417e86f30dc210542db84e4882b1754227931b047216ec17e40b3a10e114c83e4097800e1bcc3708e830fe2001c3f580ad008a37c4003986b0baa113c98d86f30dd214642e985d707fa0ee405685bd04761244827889916822d143dd8a8a801f003c00385d30bae025c1fe87eb0772108c05994ef1ee902ce2e985d707fa0ee42ea84892635025e00380ad033a02cc056864f0cae196437a85d30baa1054238907d012e052c4cc8423026602a40a498571fba412418b8483087e3b9c60b832719d5120e7708ce9064e383221fc3f3017e18543f48482812f02b420a8faf0cae193c23880b3017e011c02285d30bae3dd403f899b07722664039807907fe41dc08b9855026e053404b8fdd29a2031c1de84b70b1e234c50487f903c21f9404e44158c9e195c37985d30baa175c370931b07ee21dc23983b90a061632059c0ad0c9e195c37985d30baa175c370907526360fdc498887708e60ee425b85030a1e108c7e4819d1f62))) (q (q (ReplayFast.packedGroup 6 0x27143e896a302ce0ca4537882906c220f4a708a4a861b066422f87d9061a2cc4213845f00ea01dc02293d1273a066451b89cb0cf601ba186c04527a225d4186819900de19ec2bf83d913c228dc4ca457f80ea01dc6568a8687b30664037867b0756164c41586a106560f644d78b9d2dce26ca1ecc32b0e121f44b518167146e29744148361107a538451f430d833201bc33c882b0e1201149e883d918b6276c566832b0fa25a8c0b38a5910520d8441e94e10619109e5a28ae487b306645a28a7c861b06645a28a3a841b558c1eb403f807e010c03a86550d420832110c1cf044109063869486833b06749208275229106660cc881b048109fe0c69338848315fc0cc9661061a117c00f807704822cc455e8b230e764e043c68aed092a2c741ec847b0c2a60b495383c3162109062c4845f04fe27f45c886910afe0664b308ae50cd60c344198711007e011403a878b0f1e1a1418d89cb0482071c1139225216e407421386c12f7628c213fc57f0332598418687110036007c03a8cd70e764e043b1982d0a3e12d413f85930ede17844ed942513cd1dbe55b942515ed178603b819919ae1cec3c69661270212542bf80450d3a1dbc5638b5716a60e742f0478da702007c03b86a5288216ac1eb860c8edf126c0cc873b19ae15fcb30830d0e22006c00f80750ec660b428f84b504fe164ca128ad715821dbc568427f8e764dbc38887790f3e51e4322864f0f1a587437c827f236d15fe2bf8974933319dc35086be9067117c572839d166106662c4857f008601d4bdd92c905f2619c0cc89d713d627d44e8899505be19b41948167239e46fc19f83772d26274a0ccc5892592619c03a97bb05f215fc0208199152a2dbc51189b705be08944cc913524321eec25f8b690d9a2c620ccd7bb1066281c51681990f76289a0ccd7bb08be28c466b8a1d0b125d9436681990dba285456d8a0e90671624964986708be01d403b8833155e268c66b8167151e26a4bb286cd03321b745438adb14f926a65538043153e089c30e91cc90671624964986700ea5eec17c8833138626a43dd89bc93531624964845f1396335c4d997650d9a066436e89af13522b6e2af93e09067010c112832902ce1f449e791c1237e0cfc3ac8a6c88bf117c3d888330afe2b6c2c497bb2592619c68d89f5145a2dbc4e1822502ce33ba68dc8330b124b24bdd857f08be1ecc67492c3067e19dc4f88b69144e299c3e889bc95b7117c69a835710661ec43d985892592346c648819915b534d6419845f0f6227d4b3089da9a6719b43604d1b9066117c3d98d1b2cc22b5a68dd86710661c4433b92c32afe157441986cd27be346cbda8abd15a2126cc128ab699d71a8c24685a52ae52a062e58c6b16e5117e22f8aab19d62a7c540819914f92a062bf8ceb152a14744d1866d13ae071cc3385cb153e19dc3b9807500ee1b34bda8a8715020e74203977111b622249678a070d8a071423c878b0aba10c2693c34726fd346e2c28571158d06662c2819899d7275c22f8aab1a365eec6754d1b8d5601d41224ceb8f5e33ac4d183472de133ae1138cea99df010c02291c3007e42a42178589239133ae2bf8043008a01d403b8a95154e281c186966102ce2a1c53e839d238533a638893fa99c310b49114cb7838a4b9a0cec26f03390836122820c996b1a7cb964cb18e0e16649ec4c6b8cea31aa656ca37134531ae02180450be1316e33c867b13513146125885e973b1584383866f265223d251bc39d0aca2a42399c733146d2d1633c806e96571c4418d93fa952322c45ad92ce946f072c999430d8b020c323f6c0490fd9285e39e8762941319d42f8499b8f6632424ccc03f008601148e890c303ca48524acc26d0991240e3ad8759256d24061a8954a9133165ca384883ab324b3a42fc5cb1205213e0f391ca908f19bca0848378dba1bac274481b8cee5a1a401c3c3266108de3388846815f01fc05d8237015d1fc65ce8a4f24e605ac12a8a748fd714d43f4c7150ec51f662c1830c8d83172c47e88272405196638593ea8beb245419197868bc311ecbd44305849a1c3c2b2866f060916361ce92ce860b0c949c383048aff1c642fa451d8b124b22287c5870889120e9d99826890319dc2b892c288eb25bc2cd896c88db25b42cc897088cf2c0c3d88b0c887f0fdcbea439f94e251041ee423ba646133c26d86f884171d1c9c0419d84e645620a0c73712b1038e37186dd0ada169ca1d9556811711e42e340678cd6178200cc00707261bcc37a85d30bb21b8400c80670296050c09981491f9a3e7427480e31f8212fc0a08f83017a3ef47e98ca91f764bec2ef95ce80cf00640a1801902661bcc37a80e300ce006400383930dc2052cc2b84e9011602fc2e2819c81171bd432c8149062e1bcc32b814b0ab2001c1c986e109d205042e985d91f02022c6548f870b8a5742045c0070282052c7cb84bf02923e2cc2b803f0dea17642eb86e125f608ec7c24067803200fc00383930cae1bcc32c86f50ba617642eb86e109ce019c654820b0266038c0a5814930ae4bec2ac831701163e547c08f971f163e1425e823b84ea285c6b18d971b4200d41938563014a029c670408b8dea0064033813302921bcc0a586e10bb2174c65492fb30ae001c1c984e7017e0674045908d1f663fe482990890bbe09d4ad6419d8de6) (ReplayFast.packedGroup 6 0x2cc639f9576964700dc01e84090ac610d258fc5611639288601d8039064a5e12480ca2115f60934b80970e8bcb00ec01e86150bc909de1268037007600e4480885b10b20e0441e81eb06fe09da0a7c037007a00e486b814f22c12c7624d9716884b09f421281f08db3229c41e97170db209f258cc321007600e438493e3049a56ca588cb5b122d2c1601b803d288d2bde383856109365c5c454888d006e00f433794aa922f00ec01e87050bcd201e088829f01fe201c48b4aed95da0cac1908d5e95db37d41928d6c95cb577413a88190ff203aa44ac73507861a542ca840b093a225422d401b8036534256fc01b308d2b5e00d980c95a3006c9694acd80364d3a563c01b2d6917b600d85ec9583006cb8e4abd80365e323c2c01b0f090eb600d83ac9243006c4904ab780364c72286c01b0a19107e00d841e955f006c9ca4aab80362c7a553c01b2add076600d81d88bd3006c2f44a9f8036511254cc01b28f50ea600d83a8952b006c5bc4a8f803646e2543c01b271d2a0600d93988a37006c28d4a7d80364c0201ac01b006901ee00d807a815b044c0564a7594ea29f4916842b244929f62178ce094eb42f485c8429216d29be79d8f4b2d5a3c52536c18d12f9299e350836a812b02542104a638de65efc0034a5d803653444ed4a598e0a3e8a52ac77b2ecd25f699c934924e1067e0cf876a8ebf006c19a94d11b8209543bf81c501f225f41ea8cb709ca1be43af81c1056e0bda07fc11101fd293e03c843d2c1205dc1df40b3822613dc22980b28e471a7c391462d8ee218b2525c7752879010e1268042948f5f6cbca4a3f864a5d0a51dc6f7280528d601d8b5c946319acb974a2d8eea5c9a2b5c7090ad5289e38393d88beb072c2fa4a23864660f250ec70930b9025e23c8096942b19c4531436d86aa0db2507c6530c1d28263809472940f1c2cbf549fd8cd64afa4fcc66b2ab127d61ac8d0093870c8c4e149f18cd65b4a4d1c9a32c0127ae0e292fc81d7043c07549e78e8a603a345c5730d1527860e2945293b70714a2549d7838a551a4e9c1c52a9d0a460e28290852f071414b4293838a0a4a36fc6df0dc21b8c36e84db050518f63ba863c93a3071497d49cb8ee25ca24e2c70d1d49270e3869782937b1c0caaa49b78eea5c1a4d9c34125ed040e0898102935f3aec00349a9838a55b24d1c6e32d212656332970c81d70324075498393065b94619498393062626190832d1759260e6058327175d25f600d96af066a071407c812925ce05c428d463f8c8218fc3ba849b287a5df24bac711067e1e4a4b3c021068e02aa4afc3571b8d23ae24493f108de575ca8f483391ea556c6924127800e0e4c2c38126852b071414a474d84a61d323e4c1e708d11d363a6949a8323012c3e481908fe30324afe47d98bbe12f46cc47d5822a09cc170478d806e030c3ea476f83820a24ac0952c8d83136407d81c52a5a0ffc29d875f2c860e2c141460d85da537a301cb8b0d0a26ea2fbc6030bc323ac22d457f894a32bcbe844cba526444c22992948987166c63444b38e2a1392241c1c517c5085e10c82172415117e88090f9042a444a213c73f0e2a5692202c667038e089c0f643d99e0239743e88d3c861b1c3419181cb0bea3a941b99066841b52340e282f083ef0ad414c94c7038a52320cec03b2969066e0e28259052d0666089810080ef132c36584c280eb006cb47406f8cea59ea022c01b2d1900fe383856126523c9200ec6450caa084200dc967003601dc0fb819a803701dc3db801b007e19ec0378982803700fc0cc801d033a006c0228075138501163db8076807f01dc00d803f27660114b1b403f80ee1ee400e820d0e7606741b18199137a00fc3d0420d803e01da01fc03f0039066600e819d00ee006c19682250f721edc0cc81f719224ecc523822116fa0d8c9c841f780ee1edc00d81f72766260a0fbc19d06c6007400d882b27421bb4939419980ee1edc3dc801d033a006c5338a6d00eb4ecc1b1882a803b117c4fe80751396089400e40758036007411183412de1007622f801b0332120c03b819d08be29d419089fd0036007403a93210fe2293c11087b9170e215c5c8419d803607149e2419b8f7227c203bc199131101be0cc806e808b06643dc898880871c2419296e08037010c00d403f8c8a00fa021c19913121ee44b3401b803625f2020c6a90b5a1e9200fc7b92c6d006e4af819908be0c34c138075061a0be40228427154e31ac54a86690086006c52a801f2eaa19ecb4989a2803731ac54a80430d42006c00e807500822a649cd860d26420d8495d825b2c9a0b32020c9d7003a01d42fb819b07b20102021c9d7003a01d43a1874703362a64020ca3505b246d200fc9d70d421dec00f87430e8e2a6451a83590081007e350877b003e01dcbaa80411532510430685ad041901064eb9493039e31ac54a804100861a5c30b95a320ce268c33485cb0ee2216c80288df096610140ce865d03ee60a2213c30d008a1edc4c143d98e8e0d8482540458332010c02283d914122dca1ecc30d03322e5c55582df150227e4350807505f20f644e2867b084e29bc3bb93e3039e216c9d2939715be2c143359748884f06644fc8aab07b2271433d93aa87b3010c0f0822502ce619c8df430d8332117c02293d1061a2e8c4fc8b73155620ac386806f0cf6)) (q (ReplayFast.packedGroup 6 0x158c3c486cb0e121eb42a3859308660aac1e28005029e1cec9b8978b13dd0f161e28b20886710cc5848b772bfe2e3a219c99d0e764dc4580414f807a001c002873b26e22cfc5128a650946276a002cb492bce2dda001c981000607ac002814f12c90cf60e082f0829f160c19e85a7029d0cf638a85350afd053e3d6898c800b2a34363833c800726040f589650bca25dc0f589810f0a2594001800506360cb4190814f0c061eb436d8aa72ed2250a0a7c707129e298450d89b1157a2b14337814f067b1eb45af414f807a001c01c899d0e762bd44ed8b05092e54ba002c70712ee00f401c8005067a24a449188a725d201dcb8b8a450a3e125c48087ad029e286ca458a41279627920a7c5732f2610cc0a7931b16622afc2a88af0867b1c1c52c94070f121ee43d6866f067a18144b9895d12aa25040ec433d929e286c5a889b103b22b12002c7070ee2173401e803905f6001439a8499148a228c453886f1252092452c94070f121ee43d6866f105a0cf456240058e0e001449488a72e2e125c263894f166e286c39f833714b9131eb8c95671431001638387890f721eb433784c7025a5c6430295871691000e383805d00c2017c01d803d00720cac36c8859125229643c487b90c66224413e883f10824e2445580772e2e291429386d1117e22dc41188d510fa18ac002800312022514263c4c7166d000e195800300be2c649c2818e91231c1c19586d912521e2433787ad0f7222c4124824d0496225444889008db300ec01c86d8898f1ee43d684c6928b0cac383868b025a5c645788551157e561c3d68b489203298452f85730a5e2cc425587ef029d225619587070ee2173401d803d00721cd424c8a452aba228c453886f1252092445887890f721eb4337889114c22994b7e8a72912320b45208b5512122d7a416c605025a5dacac389c88f0b25943c28b150aca2b143dc87ad16aa5a645af47858f5a2634b7e87b912f51b6e539873b29aa1ee453246078f5a254a302cae32dfa2b52301c945154e28022f2cb150f721eb459096fd165d15463378b05268a1e221e2c94b0cde2c1444588d7122e2c5c3d68ac7165d001600280610c0a181c34a83c4898f2d54ab18b5e886712acbf78b48867b26c45a88a1b28aa298219cc66916222962143c7070ac22c74a1b9406829f00f40a7927484ef1aa496c85512e1d07ae4bb8987050e2a940f58b271aee27043668c910462160438d93510f1e5eec5b6833f145634142fa8a6a83d725dc4c38287154a09dc5ac81eb138200dc01d833d06722b6219ec58525910b4601b803d0abe1024332942f163907ae552827716b200dc01d803d05a20cf464882310cce07ac56c89f929562db444892f5105e2d5a0f5c037007600f42c292dd28520c6c5b681eb27762d6a19ecb9b0d420cf49d28ad8867b00dc01d833993f24d445b642d1954a09dc5ac87750b9a00dc01d803d0d260b4456c867313f21024a558b6d11124bd447e833f039629aa168caa525ba0c6c19e833f14d509de66b8b9b04ee19dc4cd427799ae2e6c2b8833913821e4418d833f14d609dc1688a2a867b09dcb348a2a8673335c5cd872f0ee615c42e6803b00725444515870f06722b642558b43093215e418d833d14d6093436d827c867315c43c8951114561c3c01d803906360cf4535824d04fa20fc8028f2128522db2143c287067210cc97189a08867598401b803b2d0e1a1433b867d0c06269c4da89f91362335c2634339850e0ce421992e3135910ceb3085810d9a4cb4a1486850c0626d44d385e511c6223c21989ab133a131e3d989c886732a146bb89a0850f00dc01d881b06720a1c54e8a850cce16049b2942906362a4c2f288e5105e07c40e5833f14a50a1e595881b06721e1433984c70e2200dc01d9351105a2c845b3858126ca0a1c472882f03e2072c19f8a64850f00f49678a250ec61dac1439520905b00dc01d823103d620a441688d7111e17942198afb133a2da23c2d661006e00ec55d8ad51656160411881eb285220a456588d70bc90ce640d84c72cc2225419c8ad504622cacb308037007600f40f5882911ae2d6c9a88aca867300dc01d803d0ce61e142af94ab11162244453882f163a1c3c674831b03d607c411881cb14ca0ce4512478599d200dc01d831b1202251c79088e5105e07ac1188b5512a21e1453249478b124b0ca148b5116ce327c5b44901863619cc01b803b039607c44148827105a235c974888f1e424efc9a88b5116ce290c2b884332916240244ac81b2cc21c4401b803b128e2a7453d8667112a2a342b894290f1e2a4c18d8f2111ca20bc3c281f10396294a44ac667006e00ec01e87750abe27e420494ab1526222c44492f5114e596458e81cb0e1e294c19c8a048a2b252495c95ff158e1c943a08ab515c628e41aa8514898f14d429784c7150a2c3c44a881b1641225644a9351162d22562f288db0f66239c59797c9133a2baa263c52f0a3e598401d803d00722254385866d0bce238c44788ab098e01dc24b84990936157455f8b37290a4b6459f843315e122569a8852f0a3e2ce440d8a9316ce22545b4c7b316ed2256b308acb19ae26745a88afb08f622522f2c6610bc92d7633d939696b71c2caa14433806e00f4203866508f610ca5abc31b03d52d4e32995f0968b4c4c07d4a6d85aa1daa1afc35f14d9) (q (ReplayFast.packedGroup 6 0x1ed415681cb19b90b2e07c8234858b3edc7dc83772245095e0d98011058a0dfc25b811504ca03cc3fd885107aa03e435585eb05ce0b2c1a2836527224be414a825703410d963a7816b302d0b2e07c828f25f24e4451242c581f229048914235a7ae0a3a008c23500220b1407c914904ca0a6ca5e42c5846a00448ff80f922920994162924907aa0d8a008c37f096e08d400895070ff6214406481110446069c132953905ce0a8c683875b0b8a483a008c37f06ca03e489982350446069c1328011059645721b2c0f9046a03f412982cf28b21bac0a68a0328b50b2e15183d506ca062c6ea87b5029e374a008c2a30222004417042c5854a52f2008c84d103a08546ef8011100d08d607c82352246290407c823522463ee47db8253058a5164165814d2a42280e2e2836f8d6a459a11ac3d504ca12dc1b78a2b046a280a515c37f06df0dbc1ea8a2b23fe280c10a80131a312906bdb810a94731b6c6944a2b86de0a6c11181a704ca12dc08a80f30ff621441738a2514561ad43ad91970b8a466a515c3d52f86042a512c7af18690dbe11181a707aa099425b836f14060dfc2f54a03838a40ec81e9249230e0b141bbc3670216041c3a2953e858b07143a682c52c450dbe11181a704ca12dc1a586d9230e47fc10a8377046a345c3a38253059508d6118836f046a49040a48135219246bcae980cb0fc61fdc07843778d560ddc501874f03161ebcbfb4a0386965edc085951518611b661b985eb822a54dc079440f8cf2103a26ec5eb09ba0efa0d3c6d9140606d40d391fe94071b648f781ab24391b660d481b7036647da185c25b156d004e1a6830a8017280c25e800b00261b62510c11529e9286650c85c10e761c443c58645143716ec3cf4a198e7652a2509c147028a1e3a506c49d28260aaa2f6c7130bd915fe39e857e940b0fd40db875d2c91056e0ad817c94031b9437b84e093df195c327847093cb309c61a8597185103be08a827301dd270601c95c6937713dc089804d006e030ca989649012221f430d83ca89cf0f5c32484a709cd26d638a9553096525162e5824d0eee1cd4b6a89449363059c90193bb1e4126b68ee924704e6456a4d5c57127e518ee31d92ca934f165c47a49a1849a2382476c24d10de23b24cdc575265e192cae5452987e214a24c6c98d213a030489c498d8186031484b42c980a2014c1644987849605024c0c43f2ec60efa4bdc70b25ca451a4bbc49d093633c2427c70b0e1e36d20f4d1db109e078c0f490be909f213c85748838646220a470c24111c24b3a4b9c4f50f0925964b286b50d6246ca4b2d1a50d5e46a24afc6b1245d0f666d18cf707b238623ecc2750fb1257630a906691070934833954b10b621643b59005107a0b54441446d88da596a03bc39d11c622ac03b49558bbe0fbca644127824e3fc24a9ca4b118d25460e282eb0ec9253e1b09512929b1be42708393000d252e1b0882a917f22fca2d4949aaa223224a3c25305d60a52186c24d0619251630a8914878f046c2c483c692870e749f48f2092831dd493143c78f1e1e4437294b8802b180431488f110fa20741e380150325245e1f683a292035c8c5c048bf866e2a7a42fc24d10bd2256be284e4912338cc6d9870f1dfd0de61bc8e510ac638e21bcc5610aca38ea137c1e306f209bc655488b8386070410448418cee20b635086bc8f3310f41db47858226149c5a581988e97030cb17463988f250aa31ac6390c6a5dfa36dc95f1a2e0d6c68c46d9ac6210aca9446cb8ba61c4c37c4693a93a5092303d7f70c0b1ec44cd460386ba52ea2f2c1bf052115fe38893d32aca5c8c3b1840100e91546349879884d7172c13a826b2daa179a2a3c43f2c025d2c28943c58b265d6c1e2874726e230b43dd8c8a8a2b19143cf43c5878a5d6c2c987470a2a1e7c3229687191d1456bad8c8c878b5d6c2c9874726e2322c3dc8c2c876319dc35e4197832e1d2a1d6c1bb273507ae29a87eb0b061baca2d417b866a5abc0eb825529021a040bd8139042100163ba9482800707ac4c0800500050a1e39f852f257100164b289770f720eb40028b670cd21c1448b88e311562c7c59086c70f5a2e3a002c9770f720eb400284912a164e94bd7865329b24d343b585350f5a2cbc4e4832d050d00160028acb0cd21c1448b88e311562c7c55d86c707610eb600283ad065a0cac1e2806f0a2a269ca378a0c8a2b161c248950b274a547c263c1bf086707f411f43c592a22b544dd81d914490eb600283ac87631eb457143ad8e260eb41e285870866131c2a383b10a29151e01b8b210e0e15841438b1d137622b40ec80a9108628948668a210676299228ad50b150e1daa263c07112960a1c95c89430ed61d04a3782f08867147c29784c7092201bc21997af0c0d131e01e803916422cfc2b0828700ee26ec451969711865ccc58044338a7261c4a8543c595762b544a4856109360a1c0378515134e05dc54743ad8a6a0ed456a894927a201bc95c876b076650640e0930a829f1c5429a873b0ecd00162e687b90cde2c8c44588d7122e22244618af70ac60014196832b029e0f141d682ab27ba164c2cb8432878b2c5c509946f13590eb629a97cf27a24ae41d984270ed650644a68a1905de4c2a0a7cb2112a22d9c51283ad137500163378b231116235c48b888d125622244618af70812) (ReplayFast.packedGroup 6 0x43fc87e910321da0fc408b87ed0c4614a2162d097218242e485d82c501e60fcc08b86232b690ba607c80ff052a0544355812b048e004425b97b70a6a16eca5382e707660ebc17b829b0ace0ba4a7b9174875f03e40c581c514c60f54a2c86ed0dee10ea1bbc0bb018643f2174c43d0fc61fdca8386af22f50a56355812b048e03fc0e280f914c6004413284b7026a5edc174945b09c6548437882e12c4602cc07987f90fca0ecc14a90f121fa44042168376852b1fcc3ff80bb052a45d491587f124510ba625b853315a201ec4b282e70766014402980cb01e2159c3fc80bb052a149491881ab23e503cea8380f3022e45da14ac07f0ff21f9404f87f31136591c23d94cf234d04ae1d78295025606b214ac3af038a03e45318345066e5edc2e285bd136a516ca9086f10dee588c17482950372079616781e485d30ba40f243af838a03e453183af035a1bb437b825528b614d42dd818b087710ec060428f837e070c14743af834601e407f81c501f2298c0088265096e0d1409a83af28b6548437886f709460ab4b1182c50bd6259417380cb01e21fe406085672702139c29245eb838a0bbc3b442c5858a425a1d7c135066e0d140d180ff038a03e4531801104ca12dcbdb85350b760ebc4b282e7019603c43fc87e507660ddc53a84cd018251044e989310ace29042924567a1fa1abc88145258fca00e405d843d22ea043c11a443d8d5e591c91a443b93a65fa21d9d0c10d5e42e21d7c2ad0dda094c0f24377ac8a1d2c87e42c5a12a430485c90a3017e0dda145c0bb21d503860708179a8b204ae2e286f728b503fe0a480f9014603fcb34812b01560a5c01086f7058903fe051814901f203fca2d84e30dee05e207fc1490b7614cc03d80ff0dda095412997e903cd05e607f83b3075e5374a7340ff80f60a2c01280ab076a539a051c14901f2071403c8071035a1bb437b80a328b613a429280ff02f217bc147864505de286c06044158a82159a11ad231046a48a21d4c74112a10dde1f987ec86cb1aac1214333a24a44f489c90e70b3e44fa173d1410d5e44e2059d13d2272425c21680b2855b06fc0e18294835b03e40d69458850b0fd4b1d4257a27e439c22c9136816744ec89c898d223a439c0599136846730c430e8c2a83cf079c3d587b91565079e5d387b315590796bf480c083c71eec3dc8c9681831aac06041599796089c5d740c18c0e5fdcbed87af1d11029e12b89d9044e2692051c2590dee029c1d44011844603e425b80110146079c4b281e30d620994234836f0182032c07887f90fca574c3e481e502b20a1435a928483c71ac40a4814b0146079c1118965002203e413284b706de032c07887f30ff21fec44d8865055a1ad401c92b1250a465c3c3837d021e0ccc11981e2855b1ad413284b701f2028c1b781e70446259406580f10ff621940a4814b25624a143c3837d055a0cca095d6691aee04ac055802b02fd0b8602a83f700f5078e024822d03c64de48f483e1038229f4b01920d009e57b488c42ad80a2028c0a492850022078c8f481c1058a12a4251810883cf028c07c8137026a04cc35881e68433529c06c821883cf099425b846906de1ad40f342198e9a041a0f3c0c1250a4ac43c3837d03ce0ccc43088630fee1f94a8080f0835b070414b41598d6a47a2075c05302b1028e2e282ad029a516c25180f92a42138c00883fd14fa584425482e1026a0524142833706820d1413285bd04321ac41fe8a7d0952128c1708265096e1aac07587f91032028c06082332162530c85a40a3896e099425483fd09460b840e2876314fa584425380a3009e01ec17497e905cd028e07587f910321fcc44d80a308460ddc1dc81ad0bb605bcafa81e5216903ae07980eb022e466a051c7f30ff2226c3f28377014606b41b240a383ca028a1bbd0f5234257b48de42198d62448c8b490a1225644cc8b18113018207941f38a34815f08640574365a1c6436c85283e70fd902b602480ac85cf329cbed8ca485c30114174810c855b160c15641598bd200d40ac829685975ac4052851a855b03e4355801101c205440c58223038a1714aa2941928b6138c3b186f7094e12a41fe8297038210ec17b828b025e5a843b68ca50f56329a12bc2310452265a070c5c501f2516c27186f7094e0ff421e829707720704a37828b01c108d6026841481ff59a46bb812b0a49004635880f904ca12dc008805301fe452411a8149026a053486491af24ce0304065808101e21fe43f295d32c5e58540f2842d24a2475492f83fd00f508d607c945904a608d207fc0f904ca12dc12b82ad0536094ca2c813506fe04440d985eb05c2449c42680cf0ffe03fa156c26504ae12dc07c83d500220b2c1a28149026a0d8c35582ad2a0e1fe43f283652a0e1fec42887f90fca04440d985eb053e434c1bb81e523be0b9c97c42cb85960042234c6b521c10d96118837306ed0b9e2f582e727220d92162c0f9038a052c44a9602855b457489380cf100d095e0d9801104ca12dc12b829b04a651640a48135029a0ab408a80f30bd61b643fc82310fca0ddc16182c486ef434c23491b0855b071407c8a631f72448c3a682c72c45095e0d98011030e0f5412b82cb06fe0ab2162d0a508d245ba156c345063612dc0e280f9058a045413280f30ff621441a586ab0bd60b9c3a7872d302e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12520f2c0df0d560ebc1b680df0b8a16eca2083af0b8214ec1ff81e485031abc35a92370b3e440a0f2c17505ce0ecc0f1942903ca0a0421784bf18710ebe2e083af01be1d2a1d7c6ab096a0ebc1a382428ab7043c40644b58b76037c0a681351326003c2e29441075e50a49968347067e19140ba89650f4a0d2c0f2861b0a8248dc959420f841e1e8a223c74706c50ebe06f81e28503489c35a929e841f1e9437694a081bf16ec3bd873b27de19543278535041e07142ad93ff2fd2276c12a831701be0a04223838b09690a0639d820f038a16ec9f7864f0ef6156c9ff85bf2fd2195412a831701be32dc4ed82ef0c8a14d414083af28d200cc25ac12d09690ebe2df85bb27de083c2ad82ef0d560eba140c3ff28865d2c140967a8b7f16ec107855b27fe27841b194788ab7083c2dd83370e760ea4bf4420f8b764fbc281820e888f194c32285e90b7e111a281c5c10b8a547a01fc409007d083e2dd855b041e4fbc32a86450d5610ee1228243026a546a142cbdb179a15945e8420f8b762c2c2ad93f70b8a2864a3c853527de193c32a864528820b2c39d877b026a04dc10781750a720a147a181f2850b1d943b082850876140c61b455b8b764fbc329944116160b2c3b486e30a6a1c442ad947906961aac2e280b90f92090c12281bf0b82007419d876d83e61db428192a5255e116622c91168f9317142e0836e8a0711ec281476d986e2f3c5f38c0f18ae199402147698a6a16ec9f786530e761aac50c85c50b82155c294836e8ec3510cba5961d25a10a160ac82848a5314e4294474d8d560db23a5d60503c50e3e1c784b48de325a43dc898a8db314d43b0963d05062d1425a82ef0c5b009c547462389b23a0230dcbb917da304c63a895d18ed182e35791c68bdf1c1c31645eb8d0e083a2f4c6452f9506a60d49200882f4d940f1c1e3082d14a603a807104891496388878e88d305e43dc825687670ecc358846886df07cc0ba42e785ce1ac41b74503988e1ee461044e78f725ada254d0270d62424222fc3791cb639142af8e7088771ad453a417588be10ea0acc17502b1117e35a86af246910ee91686b1256109668f3825922c9085e10b845f0876488204bd59f012e1ac4810447f8c8e195c221443d8c8e195c225443b843a47d220bc3d518610436068810c87ab1ed461943af848a0ba21bbc0790a750db6a8b853a8407080c4dc4217842e117a1b2c50313dd0cce325945e85d31914bb742e18c3a186c75542cb87f60f72075c77b2dea5a2c075860a858b0db45fd83511811081e38f953283f3081c0fc42afa34a43f40428333245a46949149175242e48bc08a880c84df47a492f826f24610a5e35597e70c3a36ba14ac1e525090a3e90d91a321f6167c90c4285a44648b491490fd245e0a1485c428b8e3613a2142c4592ce90966139925a84af5c24b718f3e835b00ac0d6417982f23c1473c4235805a5ba20b8c46f07f605c20f2c1e5190a186c64040e181c206bc0db91ec84531b845314219843249148c882a3240d086610c917f053a45ca10cc29f054a47f20f2c61d2fc106b6017812e82f318746de4175845236da0b8c6a908e611bc20b83da82571164929410398ae1edc62a40f3855e0bca078c02d07b502ce61580b317dd03ae1c683d681c3474c0d8926681670cac64340a380a606ec03d4047808e43ba007c583001d00461f583a2801f028c1a081c501f2298c355800f01c205e40a8888b0b8a516c27186f107fa086403d804f048a040a007c0a328de0d040f0801101f2099425b80f128b6138c07586f7094e128c0a881ad052e529c0b882e1001e04ac16280b326ce0ddc07983b90ff201cc3f295050a3504ae051834101e2516c37b81ad0d560912007c04f001e146a07fc0c3051503c6051946f0682004407c81c5096e14cc29a85bb01fe4d9c17380f100f6014401397cd0dee516417b829b29ee095a07fc0a3068203e4355828f048903c61a08d7701f205d40d6828f2ce61bb43cf80c081d70294054834101f2516c27184a7095203ac1dc80730595028e05180ff009e071407c80f128b6138ca9086f707fa062c3b185bd00f606b419b80c102565fa2078c5c5014503860a480e0814703fc0e280f9014654840c587630b8e03042d680b8814703fc02780a30a6601ea051c36501fe013c00880f90346028c29a85bb076603c40078151035a17a412c8255083a04ba078c0f900220d94173818b2f6e03fc0e28265096e0cdc09a8965019603c43fc80c1288204acbf486eb09d224c452087e503ca58bc11a82579a9a45ea11ac039021e1fb423f823483cb020403180c3245a45d4914880d245d04ae10580b881ff03fc07c86ab0256091c14a8103008a0ff420084e28207004407c81c504ca12dc2e2945b09c6548437b83fd05d216f403d82e103161d8c02981e505ee0a6c142913b223a45048739137225a095c05d81ab02050a1607987f90ffa1f9446086ab01824e0424a84232c8a43fc8818117050907960c583d503c90ba600880f904ca12dc84b90c1217603cc08b87fd11820a1214ac6ab0256091c07f801101f2071413284b7052a0544174945b09c6128ca5382c506ee10ec07987f90ffa1f9446083af05c210f42929231245601a4142443b86ee138c25b913b227244f487380b307e210b4b2383f709ce1f9c2278d4e875f) (ReplayFast.packedGroup 6 0x11e446297f50b8d29ee0e581cf194529c63dd8d0a94db1ecc3d78e588fe31cc41a887f124e129ae3dd8dc28fe31fc44994a658b32146a531ce5b0f663c3212bc2571e991d9e0e2876693030e244c047678b3e1d9a530ca8f0ec50d566fc83551b9122d645a852694bf1edc79c4a5d86a20d6c6e74a538f5a38ea10ec21d28f9290e3d68df89483344c1544a09873a4ed44558a0894731ddc126870f29ad28d63d687a91c8528ae3d68e389437600c7614a039cca3c8a4fac18d302127be93e927909ea46224e9d2e9069e5cf4bc546078f723802060c60701823a124dcc7b31bfd26d63d594be932712643f645bf8b9616fa4c6c4f509e2464a48ec49d0e5616541e19309141a23249c48757123925eeb9c933892cb1ce40c6835327164ce2353c6a72d91257e205933705552576384884692ab5b0c16949518c3a24524a6c70b00cd24ee20384008fe312643f8441b8786106a498ca6d2db9241e4fa837f04412136374884c8fe31c3c3f848eb85ae092c1a996dc8ab70d742ad89068e67172c38587329137192c32986bc90cb1bb43b248618dc61bac3b2446188c25f4a048c453012100560d580148407080c11f43af875e2182431c2df05ae3012430cbc900262f1a42fc0f905e105e60bc8e773016324242ac039006e4262426c6e10dea1bcc4a6480d901a1f263e4832106562f82197cbaf18660cbc5f1483787fa510a287c3fd2d8d0b16162850e906b1d043fd481984a60a4a406cbe318660c946054721a2aa1c8425c84bb2299201e1df83bd00f257ea270c6eb09c11ffe601835b18311fee0e2954c8ff31c1c38287091b3114a633885288fef172c3bb824d2daa4b3a3f8c24d063a5d423f6c77710bd1f5612982eb29121d04983431f863a0c7c65e47c9983a0c745fb479985de1daa3b6c1b112a91da63a092b88e971d2c648416b9bce05ac71347619922374416c8d788e9b001c21784291eed1d2ec048e56834f1a84b3b40e181c256340d346db800e0fbc1f1907c8db3395c73b839d1c811b3e027805508dd1b063d68c6486075f5c18181cb17511ac611e807a8c3734dc6ed8d9127923b92301c7ad184917de3d68e508bd30d346f345d7869e5f5a2dfca590cd228b4495459f85de01ea2bfcb9d186e30fc2b3c669144d156e96a86028aaf296441a8550873f57cc1cf45298cd22eea28dc6990ce6072caa59495271a1b3c49d4515a4ce04448cf415587ca0552287c6db275228e21c1c38307c60f22286d86b0d81140e2af897a89d319dc2bf44c38b32130a1b6c1af0fa90d961b2836c896b0ff43cc44598e7e60b2000c113000110ee017850c88371a542fb44178eea562a200c35326b10ece3438aae875f0d4c1a78bfa873f1c4c3b2436d8cae193c23942e7a46e257c95942e180aa00d428d838709d109be13792af21ca10ac95140dd85c20372157ceeb055e16642cb8ed4855f3b6c2cd8f1a852b175c2ea86570c9e5a7a140d0c5085a10bc925426f84de436421490de84df10b4217929c840f05dc1034245807221520f2cc0b175e2f8c8338c2a81bf244c6b440dd9d6a3aba016c0dd01be1d340168143048a037406f81e4848b037401680df0b765a042e08131028a04e49ba836e82731e3c3c886dd0a29037e01684db01ba284c0f140dd8b761aac016961f01ba037c09c82448403116495240df805a051c06e85bb005a1aacb0f93ef0c9e194c32a86450e761dec0a2843b0aae1b6414a40dd805a050c0168147005a04c42dd93ef0c8a4b0c016864f0ca61cec3bd85570a061b6439d87650e2a1f22016c0df029600b406e80df0d565caa016c28101be037401685bb28821dec355873b28f22c2c9f794ed06960424a53820105960db432286550ca6193c06d953f0aae1e4418b81c50e2a1db206ec5c504de16ec06e802d0ef6025c08480db02161d1c3cf96d107fe543429d40dd84de00b42dd877b0e764fbc084864f0062037406d953f0d961c54b6585c52da109be1378281805a037c2dd810b0e8e1e7c0a486450f22078a137c02d0b761aac58594a70a72125420b81748403080412142458486091410081c3052900b606f86ab005a02a412180df005a02a42e2814b026605242dd826f08020b9c0ba94ed0b76510416589650f2a0a040ac83ae84df00b406f85c5029604cc0a485bb28820abc137944114e20ecc47542af81be00b409985bb015217140a587950e762c2c29c839f29da25940ba828102b20aba016c6ab005a106c0e182448837037c2dd8149005a17140a5813302ea105c0f193652f760ddc17c4417a7de286429a86530aae07ca200ca711616082c376941505e500b606f814b026605242dd86ab005a0a542008377048e4b240f144018d5616ec06f802d029204cc20b82958e764fbc29c85290caa028c37282cf062e5fa2016c5bb288200b414a43b3926220dcac742958766037c2e2814b026605242dd944104df0b2ca7685bb28821e544b281750502078c157936526a24b24bdd86b106ee0a540c2826e8767037c2e2814b026605242dd873b28f22c2c9f78a190a6a14e41cf834b0172194c2ab83b306c64ffc3b643b381be16ec09993ef0caa1cec0a483170dca1d921d7c567245245d491780850ab50796b40853b07fe143a06fc1e501be16ec281879f0dba4f7c0f1402d8d5217140b880b5005a106cb4f436d8802)) (q (ReplayFast.packedGroup 6 0x191c2ea81a5001a16ec2e281810aa65af4367808901a61af4050825701ba1d242b18af8801b001c00c8ad8800f08dc03a86e90c9e191c00385bb0b8a1e7c06986bd0181001e0468237034a2b7c00386ef0c8e1b84426800d015a07ec25c8ac31ef2051421787930036414c157845e83f7069411b86e90c9e1b8453082950e9a5d942de845f0f3e0c9c1a440ad8dde08dc42681a500ea1bd42e985d50bb2615c0a18149148e2b0cc318ca913a24df47d38d9b1b32185c6cf400d8dde08dc426808d000e423425c800d1efe10bc0568075034a3a6c71c82370dc25d9454e400d811a001c84684b907da1bbc11b884d034a615c0a18fb7015a07ec21484ed210e00342de8954855f311c19085611c0502b60d2808d046e2b7c22f80751d361edc74e408d830208dc0d28adf00ea001c374864f0dde213484483ed21220abc355986305fa3dec05681311fc602041b290830b7a1234847879f01190d9621580c32c621b9c24342fd846e05242549056855f08dc84890890dde21340d280750ba6191c2ea86e10ffe26bc0bc81450f26415c00d825706421d5c71541a5846e001c1c986e90c9e191c370847f0b8a16f4add84910f3e0d941a44181846e1ba432786470b7617143cf80d30d7a1f641a440ad846e4224377884d00ea001c37486570de63ed43ff84bd14c210ac84185bd091a4dc42a9908f011b597c15740898c9e015432b804f08ee1bcc37496bd00a23f4c7cd907d133e424a00cc05500a208dc00386ef0ba61b840d2884d011a00642488ad3122602240568565073a5d945ba40ad8046008403a85d315562ca430b8b1a803302343778237109a01d402a805300a2001c1c986e90c9e1e9c236843d05fa006414a81810972403c48040198db60064003803d211a3f4c056907c811b069402a805300a208dc2ea9091202241e4046860095b308dc003839308fe015436d80510032014c01e86ef034a2134489808d15a61d3421482fd20fe41d40568fc895a7015402880750dde08dc42681a51226022402985d515ba2b4c5308521201d1e9e11b86ef109a1e9a06ec0750baa174c06e8ead1a0a3aca530c0750ba6175474a4a4780ea174c2ea8257052a26bc2b285611d45255684986570de608dc2a9908d0dde2134374851320fa13c47498eef0ac63bda3ffc6ef046e2134003908921223ed425e829486cb01d42ea85d30dde08dc42680070fb21ffc25c836521191ffe03a8a468fb301d42ea85d3046e0d9484847a780a2015403a81a5122602242e9846d030226bc5b8446d834a01d402a80510ba617545a08b6b16fe341404442378b8608da157c757055d0d96bed8256846f1ba432786470b1216dc3cf86bd046d0c9e03a80070ba61eb43d88ec11e8e0e74788429580ea174c2ea8e9700ea174c2ea8efa846f01d406042298f625eb203ad30d0b8a1f64003839308fe01d4027930d06ca0154028864f0cae1bcc29785350b76244c2a993ef0f4e11b41a4908512aa10a455c4097864e08da03ad30d0b8a60cc3278647261a14e437486e100ea1b0c2dd93ef069214bc14a87d915be08a400d8a95012e0d9c3ff8ad920c91f662e0930c8953001c37a85d30bb232a40a189d11ff61f647da40ad897202b2114d30d0b8a1ba43708765261a14bc37486e1029a05140a48adf045212a40e18a608953191c9618007072611fc32786bd012e12a42dd86472586001c1c9847f0c9e4fbc14a834915b21eb41378abc95872b0c0034b138d7a090a254c6470c9e1afc00385d30db2117c2544ac3897212fc7d94913800e174c5618b13073a2cea06fc0df1226333465d400b87d6002a4aac74909863e62300c601167905660ac9721185d0ebe351808e82bb19340ae8b2680270ebc5fe801318150ade15b836690c732443d88c2e85b30b644318bdf05b62fd216ccbe318620b645fe42cd92aa0b325a5d7972ec92d265a2875b24812d163ac875724752d0eb98878a962f4c9c9fe817d00660eda28bc73f15d6554c28b4511897a1442396c72d162d2cfe39f852f291d2ce66ac8e891af60b646ea4b37891a171a598ca2d10b50306bfb97db01812cae32693b6964f4f4c0d041a9836e06a2591d70503412a6628b8aeb0dee2a6258bc7291bd12bae36e86e30a2d0b7e16f8aeb162e367a000c04900010806100845108ae4452590cb2316424ab41f7929a96470fc41f583f325412c861f683f5253d0cceaf58332963f37ac7864b1987e2149a58bc2db1aa90b7e16f8aea8667075c34282e90666197258ac4a509c92c4694484f7231d2c3eadb8c9085bf0b5c16f8ddc89df13bcb9a4b0982ce19b40f8496584960b5c4b24b058e1e1264c1f42c980e20be416448038e6a200a4bdc6f7092e0f0c39a88b3267a25ea55fc667157d13a634f84e892a7254c98f4b0184e6427a57dc6750d792bde27884fb23152bd630290391e712bc624e849b1c9d2bae6b88e5905b2373256ccad90b32165c7694ad99db2166c78c428f851e485a56ac9f11b6900162e6869700092b2e29c8a86951b2a346ab8d7305b636aa546ca8d1b9e0b647374ac58e72314255fc1c7259518ee1e1863a957b39143d98ebc95770d4c34b946c956f28c423c9564956b124433c8448951b0b7c5464aaf88121002552c7bb1c692a7e34d835728112a763dd8e9895271ec472b4a8d9b560b5c6f14a8591d2) (ReplayFast.packedGroup 6 0x30ec1a28dcb0e6638e42c78883285238f2441c81b1c82003c6b68d7719a233a40c5833f1bea0d6c44147339b961c4424c858919d250a4a27831b067e38f466887331be90d163678c3b0db61d0438883451c72062c3b143459bea1d04398877309321c442c48ce92852513c18d83451c7a33446b685cb0e1623b236dc33f19d11b3e3d986cf0d960cfc3ca8ce915a51b3e36797bb0db61ec43d98d871036361236dc6db18761ec43d989110a3a264c42c954b19ca206c67149938e621624a148a21290a3a6c4c98eae94433a644c98eac922335dc2c786cd19c650a46488ead0316220a36dc35717991b3e2c487b31c0a52143d88e068d97162419f977a8d1b0cfc9bf464b8e865352317c74127a21b2c95c838b0d9e5b5a2cbc7150db50e6639f87150946195a10ec3c30b9a1ddc24e840b1222584cab08893043a18ba145c5971929062e38d8581289e1b3429a93e50b161e3c3c5833f0c96062c25292eb2c56335c09d828b07262b7c617865f073230c451087770b961ebcaa48e4719be393446d81cb080e06ce34788fc83171c6c2c0878f067e162ca2786cd0a6a14ac25b8add036600b40c583999bfa1ebc700418b8a5612dc29a85810d9a1c6ca27858b0f1e0cfc56e81b3005a1e2c32f818b27ca1ddc1cc8e8b19b62fd47218e631cde39e434681cb049a1024398849d0b962b0a1ccc52b096e14d42c086cd0e36513c2c5878f067e2b740d9802d03160e643d78d7c873314ac25b85350b021b3438d944f0b161e3c19f8add036600b49f2839914431ebc73d43998a5612dc29a85810d9a1c6ca27858b0f1e0cfc56e81b3005a0e643d78cde873312dc29585350b021b3438d944f0b161e3c19f8add0366187418d9789179506ce3c5865f0f1e0c6c64897b11c8237ecbd98cd91cda3984550824d0e061ddc2e581cb02ce127439581810fda21bc1cc882910b220ec90197fd061209e413e81b3023a288256ec5810e361e2c3c7833f03164f94a2786cd0a6a14ac3228add15bf2b7c3dd8af78f66326256fcc910f62325256ec02d1922320c56e8c030e8e1e841a58c1917e65a9c5de4add805a2fcc0168c192e9e00b45de4ad98dde0bca56ac43d18052b4e72086051d7d2b0e3869560957b13dc27a92589557226cc0c44a98f0212a2239c6a308e512b661284ad18512a766368c790b2a314a2cbcc6d0b2e31e2424c34d10912a4e3a081c50ec21f52531cd2f1b123ac4b518ce694c3308c5e58bfd185a309c1af8c3480370f0c00d47a7acb61e9c261d65b0986165c62644779caa38e423b855088e31eb46b88e551bee347c397847094bb2b546c44a439c8e27c473d45578f5a39ac7348e3b266a15421aecc7f148629742ab835106b9297619283211ae5295634a9560948f0714b594a0d8f6e31ba4f7c67b0cb926a64d48caa8bdf092c19585ee93b730842bf832b17c9191e256832b0c8e2f9a2e4c5c9277126ee9fa8e01065635aa4d7c66f0cd23a8a1aaca5d06a926a66b78d0f127e35d24cfc32d144d261e71d8cd51ae628dc73449558e7e0fe22fbc5f71df121162e688448a370c8c28d435d86ba34824a2c7130d025e6a3fbc7fb192112b661687f71846309c99c8b2d2e650fe696083f92cba4bbc2564931849624c24a1c615130d244e3d88e22902b173434b8814921b1ebc618490194da2a4c648484d993230d43dd8c9490930c84b92483593de2bdc58847ff983a325c63282ff180d1fee0f1961888d311a464847d98f721f623fbcc2d17fa06345e547d998062f5c0c68c8a8e971edc3a544a9845212a22eac2050ba91e9e2618c4e8407166462b4007800e080a15fc007057d1e4e00388348edb001c3fd41f9800e07e23b0c0072c450836003820c83ef001c0fb41ff800e07fa3a6c00729fd1d260038a548477001c11d472d800e243237cc0072989024e00380928877001c21d408f800e023a269c00709a51bd6003966e8de7001c4ed46ef800e5872141c00705051ba600395888dcf001ca9f46e1800e26a236dc007293d1b3e003950c8d83001c989465d800e4c0a32dc0070cb9195e00386f88c9f0e4c9e6464797d62fc45ef827f1789155e3d68e690aae39aa31ec7b91af918ee3d98e708c6f1ee4739455b8c7a1e22238c3250ab510deb8a8484875f001c351864d0cb60eba17ec64d0caa1af20b5c16b1e710a5617e84370f560a521d7c3af08e106be58f8c908057001c33d9303141e06bc019802b084118d6192977686cb0d9461245d98bb208a61148c310f5a325a300cc710b2e31f22ecc4a919351756c038f388ba7094c167450fb0023cda254d7f31931121e5a28b4925150c9e1938c9a88ff29643d68e3c88ef24cc20497bc88db1cd431d446198262f4c600884918ed10f664882db0ec110de6498c2f07cb1eb464a4365986214846134349a196452c934926d001649aa193cc5718e22f6c603835f191d0bf664d8c950f7230d2157ca630f5a1eac72b42958f6630ca135cc250d82319a11bc237157a1eb43d58e40846f60ac72341fba62e2c9a0d7d31716450696230846e83031c343fb415da9e20572077c7270e59037621b850e81a71d1cace40ad87ca26ea050c70d04d5023601d876c81131c344a240758c6e18d200dc595141900660d780ee802b1c2c4a1400d87d20052003c075000e015402782370dd2193c32b86f30ba6))) (q (q (ReplayFast.packedGroup 6 0x4ae095910b24ba114c92c412b8256441c22891088257115c0954203957a46020fdd7410676075c47b947f26d106760c585810e364e045099520816719c44cf40958aca51d2015c02b016602545fc84b70e8204fc11e83ab133a24242c98781101a15fa04ac0b3005605a411e8bf90e764e841d5899d02ba164c04a8b9d1afe159c6c140958756164c25b878106c611fc24d85610756164c9e188c908121a843b8809513520cb45d54095863619ec32e819d00660254a9d419d893615849e188c9271219ec0fd88570c8d04fe33a93d10e2608f495c92d12dae2d8431640b380561e0409f83ab0b2605740ce8b9d016607de47a88c7114e5ab413a8a06833b05741d58593133a12dc3c084c682bb0eac350873b257216e457d413f847a3124015856102d204fc0ae8b9d28ea130c49589292bfe40144538c891e4209b4503415d849609240b4823d0a860cac13489e51bae5ab43178e7a827f00ac09f832b186904fe2b08169173a51d426189292bfe229c3838771191231cc2e5839d09de5132015c169047a04fc39d93a1133a0d2c015815d033a30ec6d28e1b0cde010c69f419d985206746b28d8b1b020c8433794751246274c688419d86960cac0ce9475125624a4491888d25d2304c33784990e0e1dc412680432a965bdc4f48d3119423504563867b156e2f520cecac91c0634ac56389af0085057625b878103e500ae25b8781047a07cc4a5873b27420d2c4ce86a10e0e12dc0b4823d033a215c2f9815d18d212645f681f7130e19ec015849301d507de4d7877106561e244948c75158a30020cec707033a30ec72f8f171b4a34fc6f0866f06561cdc0c685c90f11067625b8bed095a12643838771065630040ce892928ea29645648ac71d45067612596f718ed04fe383877102d208f42a18f1f2e8a5f947548dad1ce619bc1958789125624a44919005114e4ba40ce8e27027e3cc4a5b96f71bce09243178f2d073a2564790413f8e0e5d14754866f0f1224a44538b631b5a1dc434f873d196a215c2f6843f26323cb41ce8a37158a51342648cff1bce147c072867b0676096c09f8720833b4f8c6a44169847a150c3a784ed0a5e1cfcab1828708b2109c82f876b0dc61b9437d81c502d210cc0ce81f715d61834362889b0b8e070c543855d05320f4495e8137029a000c1898c9b13760c546338c7f1912264448841f782d2558c2c985a30b6e16f43628a8707a207dc64d89bb18ce15945ce835c83ef506c0b48a8703865d742d481f72cda0acc28c811b02620c3c0928129087e0f3401a815f02c229bc1018721069236b41958e72869329741958a4284073be472e8da30656211a0cec52f0e7e417c37181690ed610cc0e286e5084e11641439563047a150c0ce82030b26168c2de86c503862a1ca0d83d106925d742d4834b03ee59b4159851902360494094934d079a00d433d87ad02be1af41bc81610d120f3c23b85f6879f155c4f894090e5e39d21a4c4710aca0d744068b9c8407417c372852f15d61cfc3718169038a1dac30686c503860a642e3814d026e0c4c44d92bd150e0f3c2138433033a19bc22c8203101a2f445e98cb1179d080e297876b0c1a1b1439f905f0b8e052c0a68aeb038a1b940e18299026e0c4c2139323047a0a1c2a3819d08b21d3c3d68cbf101a0d220cec52f20be1b8c39f874f047a0a1c22c84270ed610cc0b4819d0a260f042a386fb09da152430686c51136171c5908a87079e15741e892bd0c12080c2218c648c1b14bc3b5873f20be1b8c0b48493091a2a5453e885707f1182644d92bd18f915261438459190d06762d185bd190e31f40f986e302d21b1454383d107c2164c37d84ed18ca0e74221804d0339110e1ce8c7d11ea0674464804b0c122e0a0cec409093623d497888c9118e223445384c9022e149c45e8c870cd620ccb568431086a030c0ce4433888610ca263c23d08ff311c61e89db1871110e297873f20be1b8c0b4876b084e1164143823d08860714a0d81c30dca2a0403d889b07a24af41e7847f2eba131c2c985a9069659b408d813502664d34623867b0422058451585570a921f343d689390aa238fa2d4c319026a55a2263c1c50dca2bac2e38299026e0c6223fcc4715da28ac529856108fe248c461975f186d110e297876b0d8a124c24685bd14fa264c42b8442879f16a41e797fe88872a544aa4433aac608f462443158cde1fe43c4423d892219e4a85889b0b0e2ad4221823d0e821fac18a8073004e0eec21987132c850c56248889b0b0e2ad4a85823d02921d0433c86bd0caa5ebc56186e52e8208fc09988cb0c1a0c5c1b4423daa16124444d8587156a19e435e978f2f5e598455084c713a20c5411e8a8f28361daa18ac1490caa4d34291813310c214bc2dd85590f4e0dac18a82c501be49ba4e8d50b0922226c2c38ab51542071456186ed13a12b0e3b18acb0ec92a86a8584911136161c55a8679088601cc01384332cf60eec3f5853502865482219c071086529365a389fb174e2c1c5c2835f1499148e9a6876a854b12ec2914239854a08e4b064a318dce041a510c52f0059264e02891fa922324a4453892b111a401424d85650cde1c1c1ce8f211a4a281c9d194ab098206c41f9914491db507c9bd92cc843b1cd410e4883a65628c2399c31d0eee072c1188d328d9f1b3c61043458d9e) (ReplayFast.packedGroup 6 0x1cc350818880e708f400386a104aa528c1d996cd2ae20a42029c99d180a1eec5fe405187864812013c5711685009609d8b1480432ce416f85611519001e00389690f661ec43d6897f130a206c4c540078a5a001c4c5802112d21ee44bf402180a600842d38023a9aa04b4223402180a6558c35080250922123400380230042009c2108051025d014eab186a1004a124424680070042009c0298071084201464f7805080e315cc23b405380a60156223937080a716f40124051b036262c4b6897912e2256c4ab896b12de1dc434a85cd038e19cc2b1895e800f001c012807300a61254b30805080a716242d6961b0416500409c4051800e009403984950b164f7c02880730b72144a028c589000e01cc01284950b164f7c02986dd00e25eec17c80510dca0b3c0539351004e0eec01180fb00a9029e5948a890f762c9202ac07105f20b646f740078b12335c3bd80250042009c038848d09221a8433b977b0842196c0039828809f19ac1c54025809e01540d281e700e21624bdd92c92852091c05387b3004a2dea053c1e70b1250a4964802700e62acc3d78aa92cc233a453f89670772029c53a4025804a01c40be87b30f7628cc4e78ba10462059c36d860b0a3106965ca8aa3034a2e3430286db19d25a1cbdd8a69068e19f451489bf16d61f444f941a595461eb45ca4055809e01544bf89850f7625a202ac97f14321bc2027c1f70432013c02a93a126c21d1c0d285ad147a277c1ac8a5a834b4e8437686c5294a119a02ac52d12b60d5c4b4404f843207dc02793610b5a25b2027c52d009e08643d485370591013e10c8055009e131c10d8055009e1b3433b884109de0694164cb0d160611d4284421b834a2c1a10cc1f70436131c16b8219059227ea10cc2d7098e27ec14d805300a201c410c42d7898e1384029805100e2151c14d818d0a92086636686772ee6210440d84ef05e22aa410c82d70991152602a8b85303632d42a44547898e262c164c6cd0cee5dcc42084ef10360b2452444e180aa014c02784e0898f262c42089690a5a0d5c3d884c70d1a27da296c07100e6263a28cca791466273c2fa8b7a898f27644ff835113a9086e0fb821b00e201cc4c787ad12d1086ebd7821b105659acc0d896f130a25ac4bc89710ac62472233c071047d086e2d3936083ef119c0fb89850f6e25a20fbc21b08ce07dc4b4823d0042009c22796fd084205a43508afb0a32278c26389ed0e0a14b419689e905522772296c6a113aa27bc4cb44c78d422bec11e81692dfa14644f1873b064214b426389dd148227a2296c2fb06c51466c0d86a115f6151c1d585930e760d2c28c8361098e258c296896e8a8f172c2e68b648a5b25ac0e7869d1396216c464949327ba287a28cc021004e113c210836313de258429487710a322d94567893b177514663b8866912ae25ac49d89788437119c0fb834b0a3214b43d68169047a1a6402a8cb5153629fc54585cd12fa101c2cd9271078624dc44b89cb08ba086c4ec452d8a32119c0fb89ff156614b40e781c714f2273c1b58741098e096c3f5976b00562cd2296c23d15d219bc2038169169e015465a8b890d2a17343b889cb102624ac99e827f14a21d0426387eb14662cd419580948a33119c3c0852d0a8d119e029805100e2119c28c85490cee5dcc17c858926861e2c36e86e5059e0d9a277d77309de15445058a970b124d0c9648a572f0226922a8d77309de1ec42c4934316f628cc9648a792f02273a2a4cb99155a1ec45d345199082262a233c46700aa32d40fb844f0696206c5c28ba70d2a08f40b48ae1168e101c1e1859b12fa49c449b889708ba08f45708169174e1dcc02a8cb5170a17344fd8a4d04361d041d488df0fd604fc3358b74898f014c02884c688cf1a844c586770d8601c4693823e83ef0d2c28c84670a6e142458681f710822c1a0fbc53708ce0d2c28c8509161a08f455c86c70d422bec57e873b15de5bf457c8693173a07dc0e28a108a13015465a8aff0aa224cc462850915e62c1a284c6cd290a1424577446780aa013c0d284668a8f2e845d387b7156514de0278055034914b63d4898488cf14b4583884108ce2a0a296c52d1605146602a804f0b2611bc23a8b030a322c1c296c7b7150511d62c983ab161a05a423a45198d9a01cc2c485c72eca144ec0e853a8a1316442be8ab911ea2be2277d773004a009c97a94290e320d1c2c896b889c343dc9028453240d132602a804f2486114c88244c785d6174a221c2b50216041c22183668403080488d44c3946a286a256c7a90f5a39e216bc2db05ae2fd2245c615129911fe387973e88ef169c9ba446388c63712238c5a7088e5352231c9bb1c6e0c747464447888e4d82207c2cb0ec508760e7821c875f1de42c8840f0dea122c43b83ae8717126c204943086171064351808e82e713b4b0f86491069035e0e2941d06165abc19b877f15260cdc9ff877f0f26035ca0e864d03ba05cc1c5900888af1c0c1949448869f30bc5eb834f18310d36617834d1831110e3a286e6886728c4284810a884f14b401643d1925600141e2403f8cde00fa1e7c7150a6e594444a43cd8dba1382003c6b9000d0de6144958c86bb226cbff4349ac3e4cfc0689323261e14043b6430f899e195a14cd4af2c8d0a1e231864884d34cfc068961f057a0ac436f85010cad)) (q (ReplayFast.packedGroup 6 0x6d4122818f013e03a43f1827d1386208441f883b023a4014974886f0bce552c1cb87c50fb60a9c10a82d084db0c8c12681670cda126c38688290702235c41e87ed1256179c13e82790e4a12fc16a875311623b0c9b78ec4848b072c191824d02ce19b424d870d0fae1f1c3f1881d049e039c13681f11052209c46b883d0fda4ba413c83092a961d4c08f82a1048a1f4416885e70fba0e5c3e042d18bfe0652136c18f013d093e0e58323049a059c336870d1386109408f809e845b126c31083f507de186430f8ec309c23ae475f856109d23b120c7c323010210342a8409b8bb6019c1ec849b00b22fe438684090cd60e742af8bc302ce28dc2c689f92d5a005447180370136164c28f888f115610c42be86390a6238dc5d2824d030223842798a0480cf019c7238059031e3b1419f86db2f723b0c30e8ebe831f339c5fc8e9f0bb61584458892b0702298a033cbf90a7a019c67b82df1cba3c542b188b112560e04b518d3c80cf01645fc85db00ce337c51b8e8d067e1b6cbdc97d880cf01645fc8067139227340508d0d067e0f1c4e689c90abe0e7433584090e1a176c2e5914713e2140c46488c702ca0fd444688a7086a10c4503857d018609b43e98a4b0ca21d4404e8d0b01061a344db95948143157c1ce866b08121c341958789007e24ac4949005111a229c7908435274615f40b2808107e6030c4e3406797f228dc0b3858d13e227e447188e502360264455882f140e5a8c0728d53067e16240a84059989201645fc870d0b961dd4204834709360b441ce855f13fa20cc69280670cb2030c46d88e307e2230c4559147140e15f404080e70142063c29084f109e60e14437824d049e1f845d28b9f0db629da0c7cbf900b20d1c4fe88330abe1c3420480670186349446d88c3228e11ec0c795d307621f7a0c7c3470abe2fe4386840900ce016424d86591066162c3ba89fd01860fc469288db1186451c47188ab140e15f405080e5023602643dd818f063605442c48e8c831f0d1c1ce855f09362fe469288e31156196402c858b0e1a102403387bb1562059c0f088db0eea172c4de8a0701ce27f44619147010215f4472882f11ce11ec1f882d10bb610142e486d3049e167c9a5822d031e208c3c645c98e1a172c4e2875510dd167e3dd8ab102ce07842ed824f0b3e08b60d181850459167e06195310fa61f0c43e83cb1021162e24d88330abe1964386840900ce0fc469288e3115615f423d8527116e0ec646885a081430e743308a370f6a5ddcae980a10fc613cc45a434780b214f42ed81c90d56599a02cc05918cd091e19d96aa83930b7c28e83d880b3016475f8bf903923b1429e8e47005662020e4cebf0cee0d1c9a18ce71c120c347234121aaf622c202ccbf91a4a238c4558a0701ce27f446d88c3228e02041ce855f09361c342be88d7125220cc32c840900ce11e41f8851f0b26030c01b866b0b961dd402c8121116250ac5d281c91dae203c12341219a4a238c4558a0701ce27f446d88c3228e02042af849b0e1a15f432c840900ce0fc406180372ba61f8c3ef87d710162e4c4e68347174a18d4090405997f2349447188ab140e039c4fe88db1186451c040839d0abe126c419865908121c3403383f1018600dc33585cb0eea01640e4880f0762574c3f187e71142121422a8451024223f41c281d10f890ec63ba85cb093610241ce866b13fa20cc5fc870d0abe019c69288db11c619641f888ab1186451c0408a0701ce01640e4880f127a05940d188d7125211e42c980c30bb607844588185048e162c47e86890762167c3a787bc8b3f157c8f2858907e23d6c29084368763260477683b11dd1162e8a381cb0241091e461914708121dd412341c9818600dc44f87e5090a027422a845111fa0e140e48016848f115409081cb11f908b60f081a30d5608b412391cc8afb126c2af839d140e045c2604567a05e38d22abc1cb049a0e742c689b111c2236c1b993da8aa3126c0e5824d13860c2442d885d200a1f3496784bf0a9915267268cd71c91151e3d78c2e85bf5eec2a382df0d963c3c72b86db0c090b7e2a3851d067e5ee436d96a11cae36746798d3904860bcc16f8329044a484a2a3c51d0db6151c9a88e530f763bfa2a3c5470a9239743dd86db1e25152662e97bb0db619842ed85cb0d561dd42a487bb19ea34ec6cf85510d22071c9e7882711fa3a5c205955f1d8d154669d96a31b3d152633085db0b961aac3ba8cd31a3e1a440e386db1d9635c42a4978911b60c6c47e92dd081230e22a4ccd3122a35c22a3c6db14d914de0e38bd88a5b1c0438186ff1b3114666308c6d190631e4a168c428a2713944d184e28a1319dc9cb43ad875a08fa277cc3106a2306a0eac1d524991386385970b09810a5e14b8bf48013002445c4347868e5ee2264cd5d1869131e39e8944892b16b4246835c88ef1a7c24986bc88eb0694bd340e38e7a1faa06bc56d08ee038c0988b14800f001c06b4467800e1d9a223c00715311086003979c883f001c2cf4411800e1ac21d9c00708210e2e00388be86b3001c3af4357800e2b5a178c00715990b5e0038ac0859f001c49042c9800e107a148c0071365086e0038aa683b3001c0ec4219800e580a0fbc0071529079e0038a8e834b001c543417d800e2a02053c007261500d6003803480f7001c03d4073866e) (q (ReplayFast.packedGroup 6 0x6052073c55f11065d7a070c6150835033625d9506813b033c4b94067809e019c04e84910b0e19e4b67409d80ce013c63380cd01c20e4c04e814925b9027604e85611b8a3a3468692cf11ca20bcb518d52813b08f404e80e71b8a1edc6e140e799362a445e140e1809e161cbfd8066813b02746be40cd809e5d04033409d9d1a2a4466f409b97f2059c5e140678136019c027809d019a07ec71840cd83f602863038e36813b147404dc04f0b0e0274b308bf90136059c633849b0bb61dd41218ca7014215847ac8d531d1a1a440e38329279e34ccc2886af08163bb424486a72632471a050d66102ce176c42791c92632060cac1818523ea00cc017815301c2486403c9235077603ec9129233227a00f41cb852f01ce09c413380a11eb261440ba873d2a121842050c1670b9622c4435892b10de0e042ff9203038e07340c8409b80ce333c684809d009e026c68687b919bd02760608067009e1a0c04e93431c01027604e9363154902769b18e3081371a0c2c8897481071dd420581b280cf30d40338c67009e020c04d809d0462028204ec04f18ce019c04d8083013a3714027966114d502760278c6700ce026c041809d01433434b308a70813b013c6338067013655ac1ba8a228137020c2ed884f084636fc68495951eb22e4c5c7866d01365bfcb308c9081370c343e881cb063a093424d85cb0eea08ac117809d11c209041cd8397107e20ec122838125d221bc0748b09277e0c24127818f023a1f8c410809b0f890276117822b061a19b41b982dd2a96091442d839b2cad020e17d85db109e19a42b08a2f0f1224ac1c087b91b7e3424aca824d039615ac04b837303d9019e0278c670a3a176c42785cb17f2325464d86610ac20c943c4892b17ba28b4b4b8c5880b336fc31e8dc4809f319c004c06703c201645fc870d1892157c004804f163a020c61a89910141020e28e8c9a809f0cec0eb851d0abe0e7433584090936078438685cb0eea22a44519005111a5b644618f21295610c4322867b228e05840b280990102030c08d8209013a507ca9d87e304921bb412d888110de4c5c30780ef009e185439b8dec809f19ac204855f073a10c41f98f551e0618a2004c0670a3a312400481e100b22fe45398a771c6e0284700400980ce01645fc870d0a7a00242ee804f1246020c74f851d1d8a5d1419287888107013c49188a31112016400485df17f205942ee803b049a019c0f0870d0bb6102410a81950936157ca558a070afa130421880c304ea0fd406687d30ca2574c04e80832725033628e8ba4809f016400485df17f2058c2ee803b00ce07842ed88c3189210240278b33019a06542b18325042a25749e1892b023a047c24f81d0819b013c5998bf900b2019c0048c4925d2177c0b185dd007609340f0870d0bb6172c3ba80cd02ae21bc24f84a10a8a14fc0ca8409049a0c9410a83091256074c0e8c88d0f8a10c421a87e3018602720abcb330812230c29e86d10392158c10a854d1256047408f888d086210d41f980c303a2574a066c04f16662fe402c80670012312420488c30bbe058c2ee803b049a078438685db0b961dd429e849d039221bc2b1821509f215344958811023a047c44687c5086210d43f180c32ba5013e5fc805900ce002462484091186177c0b185dd007609340f0870d0bb6172c3ba849b0abe23d48a3886f023a047c066815709f213cc408804f098222a4453888d125252ac10a80c32ba62e94b9d4157819a2fe402c8067001231244619147023e0474126870d0b961dd424d886f11ea157c20485df02c6177401d81e10bb6055c02784c107e622a4453888d125252ac10a80c32ba62e940e8c7e310da1f1440884510bfa0f2a0abcbf900b2093400485dd0bbe312446188f50e1a172c3ba849b10de03342af84090bb61d440ab8431111a24ac10a8c9a82af01641fa8bf90012059401d824d05f61c342ed815701d215f408c88ad114e210c494827b042a118a0abc527116e23442d0847d08f659245c98b4d02d22e7a066c51d00cd00260ab81cf1a5e07c4461815703a2074c320863317f2093403381e100b21c342ed800916662cbc0ca8563064a08544958929200a20f42f3827d04f20e5408a821f019a032c2a6421f802e5762004c5cb0eea126c1ce855f13e23c844fc96ad10de138447184f30ea2223c45584310afa030c0048b18832b14f40e4415797f2176c29e8157093630e40ca8923045906560ab849b187219ac2048b2f1666128424f8bf9049a016438685db0b961dd429e92e911fa07242b18325147e1e241848929023e20f450e827d036e045407687f3103a1f043ed85fb053a087c0ca415797f2093438685cb0eea07c40ab886e83e3019c5fc85db0a7a236c49181f11e4208b60e482158ac60c9418a41f19d3e07c428e8ec483e30934192886a82af312439280590bb6172c3ba853d081219ac47e85f902ae07241ce855f1e4227e4b56801511c60fd4279888f0862030c3568455086d07260e48f1482af19ac3ba85cb081223f43448bf91186093438685db0ac60c9418a854d067224ac494811d023e401441e8f210bce09f413c8b331e120e5408a80ed0c1e1fcc0c381570f81026e16887da80cf01645fc870d0bb6172c3ba806707b2126c04d8ae715c6339c704866d02ce093419181cb045a09b490197fd03e2) (ReplayFast.packedGroup 6 0x1362e2904d009a21cc43e803d00323efc02b90472c4216ec82c405790f621e400c8fbf0092005c2e685cb07f62b440d1806d018a405405181a5037e416c801902b00ca3fb2026c3ef20b5012e43d87fd00323efc02595071f51012e439803d008b00647df80490ba2173c0a181311ede3f5c04080cf0f81006600c806b003257dc7eb80cb008a410c00b85cd021613b4025887f0706411c2839051097a5474074404b803257dc7eb80cb008a410c01e85d10b9e21d407490510a0e017482384bf009a41543e1808102963dba022c045209a015c80a85cd0b96012c46c905b036a0fcc35986248097416c45e8019021613b499f8fa90072015c80a8045209a031400b81b5013e41443ab8b18808b00647ae804520a257dc1fe810708664cfc01884d7096a0edc21c8150808b0ff402b90150032005c2e885cf008a57dc0d18fd70216041c99f8029018e036c7d4803900d240ac53e905b20060fd402580b51f1202f4042892680d3068c82d8fa9005213b47eb83fd1eba173c2e683f5021223c4479887d0fea205c1e494cd0222411c82a8fed087610e426e40578032015c1fe8069205601140d181bf20b63fb42e29051021223cc40b811100d74cfc7d440698386045202bc05720560064035905107fe01ec051905b035206fc8018fed021600ec2e685cb00d2027c032888480d7015c815904d002e0fc403580a300f6400c0d181bf0096416c7f68109007623ec46a806d0f1a02fc068406b87e200642e785cd07ee416c823810911e221f41e484ed0215015e00c8f5d0386083417b40198032400c0358056822b0ff4022405780ae414408a83f520b5045614d85d10b9a006480181930b96209447d805720a2416c3ab862681d30fb407441118ba2172c139816c81df051c82a401980ae41447ae85cf0b960ae416082c7205603bc25b801909a6410c1f683a310f22354088401981de0ae481582c70582015c8288819003223cc088d05b021317342e5875d036e0fd431340199f5212dc81590511eba173c2e587f5102e21d400c8fed26321c7c32b8109122e410a084c4a31f5241442689055299a529c7eb40ef858640fc15c902b0582015c828829b002e17342e5905b0eba06dc1fa862711e623ec46a887510a60b94171837304ca405499181bb1f5201ec1398fed123e07f47b780e920860fdc1fe9047209a01343c640e98b9e172c25e83a281a33dbcaeb8f8880c7051c7d4405780ae034480182b900c5034602b806b8356416a02bc29b0ba2173403590030326209444385cf00ae13b4282850720b2411cb16810480af0a6c2e885cd00d6400c0c9881f0096015c7d480390b9e529c7eb80cb0f8601f404280b51f1101ae03580571f520a6c00b82b905860b1c815903f01a20dd407483ff014614ec80a85bb0b8a1d3c82c904d05ca1e5c35a885311f21efa074d043294e3d7407486e30ec103a67eb85c10b7641542aa9059097e150462e40d1858640fc15c902b00ae3ea414d85cf0b9a13b4283904701a2410c1f183c910fe21d402e84bf0b824152068c3ff014640541b9905b00d22214428807b06da06e47f6409f8a0e411c026801700d20fa4109406ba0b601ac25b80571f52027c821805d10e621ec3fe80d110fa3f5c03494a681a3005c469409f85363d742e885cd09ae13343a6902b036e064c80182c1058e195a035c4b700ae3ea400b881f104a1fd4443905b00d2529c4698fd680d3173c2e684ed0a0e411c1f483c880bb173c2e580110209015e14d8f5d0ba2173c2e685cb00ae051c82a8069264601740a184b709b2400c7b79043032610bc40f8875074901a602b829b1eba17442e785cd0b9601a48018193103e21d41a484b709b217148218011209901a67ae82c70eda1404b0f405780ae018e81581b720b5017616082c70475015e7ae8268802f005c02b95f71f7e043c0988fa880af005c02b902b022a04447d4933f1f7d015e7eb80631f52043c7df811720a2005c7ae8057038a10ca02bcfd700c63ea40878fbf0196017402b80690ba2173c03588f1103a1f040428f8901d203bc801406b802e416c03580690b9a172c31386250e9e034417a4063802e018c02e80570ba2173c0a3814320aa3dbc040933f1f7e044c06790510f821f7c04f842d020b171482640d183865fe200bc06300d217442e6829b002e414408b811302323ea47df902b0262034415882b9057a3f5c8018193103e19447ae8147028641547b78081013e5854211842d2086413426988370505005e14d805d00ae01a42e885cf0b9a04247df810f1f52005c8018193103e04c40b1401782123efc088902b021e3ea414d806300ba015c7ae85d10b9e172c15d81bd028e04c40a190551fae3dbc06780810f82005c3ef8805101e574cb0a809f020a048c0f090430846158c276855f06f213641ff850d18ca317c3708b1682c73f5c06787c302af02040a9c1431edd047e042811d82623f5a084c29b00ba015c03485d10b9e173408f8f890212031c06c80d11fae3ea404281150f8640ac40f82b90326400a084c29b00d601a47ae85d10b9e1734084844d261e13b428090470eda0f2444288230326047208fc06b00d23d742e785cd2c820424226930f09da1404823876d0792221441180ef023b400c15c82c1205608ec08a8fa881df17442e6819305360d0a074c2b92a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1daca0d86c480ff1dac03f810d8d8a033435e407f8d4605a42ae85c70d4208f4a4285b50a7a299c32981c5142e067cb2886c5269a02e4bb48559023e04cc09882c5022a01fc5ff8111031a043471f41119a3a1eb4697407fa40e42cc898920921ee02fc03f967081bb01bc08c87690ed60374362934d28de0cf206ed5ff096e04643b580dd047a4f44249841f02d2157409185651876126438387710ca659443b481110fde32d40ae94850b6a15640a98be518820a144988bfe82a704b41624115822a30ea06ec06f03824f442a1962515f6124c06e86e9083e07fc0ad4123abfe05a40ae81190ed208f425b93d10fde32d42ae9485064d046629c8118823f1594193401788be005c61d811d022b0454748411d8f5a5d1208acec51bb234b41af8eb6802f12dc00b4111847a12dc9e8806f0aba04441d381190229005e2af8565002e3c7479d8d471dba0d7c6f2411980de171400886c4822b1dac0e0807a82235b5c1db83fd0b8d04363d68eb882135e642ac41058a7210440d385b9075503c6362889b06ba11cc46580b510ae03c2080d58d0c1d03f644d81310e2d03be1e185e104fd03b63db8bf481d31cec95c40db97b616f42d58c71186603b43a380e927420d2c35085930b5a036c62380ef020259dc5e0822501f9040607480ef0b2616b42d580db18e230cc076874727420d2c3508c47044603f433d86bc81fb30740e7869d08121dd4b728bc10ce6274c41381ef2ec220c4449933b030e0134216845b07820f0c3098c8e81df172c2e697c081db16b462b40e98b5a315c5ed85ad0b56311c2c980db18e21d1c2d385b70d3a30cc60e8c932286073c332802d08f603a40f9804d21025e7c81240e999261eec3f48c9681b7311c204874729662424a51836104b6046c27586a5030e036c464854f0a96561424b80810b2e280a06dcc5718e24e2499c8c8e81b3389463e8c6523f21a8435e865f188e23d446487cd183a10245ed81cf145a205477340d18d421af433d8522819f321c5fb8a231781033633d934c8197146464840c791ae20f448a8759048103166188547109902f63d987b12d4a4b0c67a40b18b8a594204fd7110d8902162588390810330ec2af8ef680fb169c0f9407780ee3c82004c4b7001101b63be830a80d708f4317406981fa080a032c29b0879018e157966680c30814287405f8efe0cca02ec52d1121016e12f802f01b20b3202bc6eb12f501363ba895e8097019c64440458dca219201ec107021612bc06d8748807759fc44e40398b761714b4f4037a31a467c8b881b1232a0fcc0f08fcf006e06940e1937d0df21d3c89086af0c5609d4479881702dd00de8c6971b22e246548cf9179041259cc35996771b6209d40a1912080330434a459322802f005c62e85651e5d005e2af85631e0d00460df807a800300dc828801100323efc0008fa901920664400803720a200647df80011f52005c3fa80cd0b864152000c001006f171400b4001a0a2050c7b7811d0022000400c8fbf009217442e780cf01021f0c4008198802313b400b8011208600640258fbe8003005c008904300323efc01c803b006e017c030805b1f523fb47b7803d20a2011425b800109da012e27a84f720b20a1c82340458022410c00b80391f5200ec7f680371ede0ff452780a6807b0ff426c8a4f00f5005e0089043007a41441ff807b0b9e174400c8fbf008a3f5c067804b1ede00dc02480810f864134061801703461f4c1f9905a8097012c0a18fa880970044821803d20a2052c82a83ff043200647df80451fae033c02480170ba2173c01c804b096e03b410f87fd00fa233c02685bb20b213ec20a9047084610fc10380aa809b0064a7c8fbe80970044821803d20a2052c82a83ff043201147eb804d2e965824340804a809b0044821803d20a2052c82a83ff043201147eb84410097012c2dd80191f7e005c82c8541120a5f744048f8910ce167422794ec8097004482183ff00323efc276853b0b76416427d9047070e21dc963828d073d0116022803d20a20044821804d09aa415425b80191f7e04c47d480c9209a005c14c804a809b0044821803d20a200647df804d09da17042dd905909f6411c43b87ef0c9219fc09996ea809b00647df8011208604c47d480c90072413402485d10b9e241440087c3026e013482388770fde19fc0998f6f2dd601fc9fb8f88809b173c2e681548097508c7c4404582663dba01ed04d008a3ea400c8fbf007a033c08e403da09a01147d4804b1f1200f4026813102ae3f5a01ec0191f7e13d401e9058809b00647df80490ba2173c0cc880100ae1f0a025d04d008a3ea4025804d00af00dc0a9404d817e004482180191f7e012400b85d10b9e1f0c0268801089e114c080904709da1922025c045023e3ea2022c011208600647df8049007203240229059009613b427b803d208e3e2432480bf089e013403f80851ede04cc7eb404d8ba2173c058404b808a416400c8fbf07e2241440488c1002e0a942db9054808b00647df80c907e213d43c2875720b500f6008904300323efc27684f72bde411a008c01120a2172c2e7803d07da0e8c25c905501d2018a008c1050b9e172c01e83eb074210ac7b780451f52004425f814b20a901162e585cf007a416c1f783a102863dbc21780ee807b21cc01e804b009a414425e80451f51) (ReplayFast.packedGroup 6 0x59cc2e285350a5e1e7cba5803706de0a2a01bc1e105ce018c8e2803723d64a348b58ae52421018e11b806308be04742af8f328053007cb398247015a075c18b851d0dda02bc05681d7008a0c5a00fc1d7015a0c5c12d96af067a011405681d7062e147437680290b8a1b1400f8653015d007e01485c5003e011c056953b03ae0c5c13180a5016a11bc36296af04b61bb428e833d147600d437b91bb27ae08643088177018200b46178c0300ca0212014c047015a5abc0eb8317059e096c0a1851d26d2052c19e8263003e28ec083936b0b8e00a4010808118ba37bc52783fd00f5020622f8f57009202041be8834809315842b18c3880530b6493291ad24c2460c92b92670eae0f9c04e401f815a5abc0eb831704b60cf40eb80ad062e01149b4804703ae02b418b825b00be1dfca9d8263014a00d41c681f914ce1194372814b2d5e050c17083870a3a041c16782fb03c258d4ac885c706ee0f4c014801f009102be3cf80c0815b04cc023405f808e04cca60404783ae5db4023805f0529023627184a72b4d013e07d84db061d011e0eb976d0bd6017caba81e12d12011c36e86ed0dd61cec3a28743062e4d7c027888b05ed013ea1182fb025a04dc09889e1009e171401681711922300c1658c2f05b60216095801f0c35013e27280290092095c027832b052e2c3a027c48708d101260f9928f06fa48d2014c17908be45b428a928f233e499c13880c90051011e174879e803f007c12b403b8c02326a014d461066100660278eb080171dac001c54302d2594401d80470092000c36e87410e7a042c01482ef02fa1b1444d800b0b8e00642da400b85de05f4362822305fa1cf43a0881b05aa08f40b481370ae650743d3826b047e2984193846128de15fc3d68321183d000e02380490076206c00182d5047a05a43a7876325725494372802905da05f43628223010a16dc09b814d029615cc05b87a7101a455c94490cf2506002c1359277001200c440387ad0176033c60e40858092011ca92802905da05f444d86c5007605a42e380cd010a16d2024c3ab0b7a03443624047800650643f540298076594400180a7047a05a43a78f712836589c19e810b0d8a5e6442b806f0b8616f41ee97110aa61e9c95192ab233a45ac95a91c50a2100662ac80b9033e00a4099801880771234056400998fe00246444031985230cc5ce8c2080531bbc1b54019814e00640e1817d034a0f84001934d03c200a47b882651b820b148ad9113252a4a64905929721a2045c05f81ab138100a63a087630dca0b4a00cc049008d000e0578131047a050c0b48019014e150c3a786ab1036051c0a2965100061d8c95c82832a4a1b943b7803100520ef401d80b70176037c046918c81774f0400e817d021902de18b81d7269a60a2046c04923b24a3c94390cd24ea443c08980bb011900ee05b848d166e11ac36281c301b1000e0a39651028a206c0578131028605a400c80a70e9e1aac37687410e7a1cecb62800301fa1b142b4889b05fa0694a0d855907c20a242da80f1089e260c8ec9281251e4a1c8c690cd018612140d8803a81fb1bb4098873b0e825b140538169092612342de817d083e04243d393c101f902be05381690d9a1c54057814703d605140a181310ec61b1cb2886c52f3260a4376848d0b7a1564bb683170f4e03f606f928c815f1c540e180af0ec503c633d8210814f03c405381c3014614d438a855d034a1d8c1e780af8e82217a053c0a701e2028c29a855d290a05a43f586c72ca21b14bcc98290dda5484249848d0b7a05f420f8553038204c40a28143062e1e9c15b93c101be433c0f4926f243e02bc88840a781e2028c29a87150aba08f43b186c5079a124c24680a72d760ee2053c7150cea4ae4af980a72a4103c69f680a2819b03c4066956481e332d442b854302d2124c24681f707ae53c41c686e881bb172c386824b2d0502b6351810c8147028c006855d290a3192042c0850ab20044b2840858e820ea409f86c511360244b7e823d02d204b4a538369015a02141de801101b3100c03d40858e8200cc04282cd0dca4b6a056c74107be103c01986e50599028e006823d1872158c62e96fd0c06319a048c169091a1a8c2d28ceb166e107455583da801b0034b4a800d096e1574a42823d03e6004629c85bb0b8a004405181a5008a0b2417e815e802f14e4208816901e1003611e855d290a12dc00b876b05da05f4a45829b01ba05a43a786ab2ca2226c05694cb0566534c00180d92f2603f438b80b9026604d4096880d01fe1c843f78807012245648a890e9229e44bc229800c81b3005c3b582ed02fa1b14088816901b224249a68b5d0b6903662ae9485002e1dac176817d015a534c0888593291603741b484b7047a1e544ce802b01b102b62ae823d290a12dc0f980170ed60bb40be855d05fa1d043b186e5047a521425b81110b52226cb28948b01ba05a4355979301fa142c38b880d05a64fdc09981352632215439087ef01fe02448ac9151223e43a48a791292132454c22981b10159024625d918b221a475c93c928b24fe043c0d8809081ff045425d80ff2131045688680bf24fd044600b855d0b8e124c0fb876a82131084b79810880ff30cc2b28c20802f1dac03f85bd0756124cb28848d096e1574a42823d02d229f40d288572f32154c00b407f80fe)) (q (ReplayFast.packedGroup 6 0xe7400a807f186630bc0098c23080e11ec2458295185a00c6031944080270054009402981323084612800518560e7400a807f00161704ba592a28027267414a4005802600a46058005184a00546198707013201fca378baf006228540ae81692bfe248c61a84c9184e5b6c6114031985e2f2c009802918160014612801518661c1c04c807f175e260c50a892b12460e049748405279605845fe9489028a251a002c0051852309400a8c3318620bfc5fe85d90e8e53543fd40298026001416b8c288027004c0148031002a0014614880d17c6302c0098c350ae600fc1ad8bfd0e8204fc14a403f849a0264612801500fe30cc610830525e6046c98a8c26806330d40028c29002a5c643458c271846166c0404029813a004e5e580051852169c00a8c3300261a8461787b5006230c2009cc2517621e7c3d28c270e8e0d2c24c8084800b02646108015186619bc61287070ee201fc24d8409007e00145e58013012a0c6c0218bb1184e01ac5f1880d03ae24bcb50891917fa0d2c1258739010a164c2db879d11ea01d431f88c7108a229c61684c7141e30c417993d700521312042cbe317fa092c612801518661c1c3b8944127de30b416c96dc80d751bc0024043802a00fc3508c2f03c600c651080e880272f2c002803f013230842048c2509360054619866f0e0e1dc403f892b1252248c44688c31e4a23d408d859300621aa435286a1184630b461785cd132a5e2c1c98c0b28665c4c0098be28063001401f806b013230846128923118623d42c989290936309400a8c330e0e1dc4a20879f185a1d1c009d4b717f900165d78005038e2f2a002c03f0132308400a8c330cde309403f804306962f2c0098005012a0c6c9c8945d296230b42d6811b082e308a002c09918420054619866f184a24ac4918005118620e4616401397962ebc29e809918420054619866f184a1c1c03f8c0b1306004c50a83d10061010e01f8043175e02646108409184a126c00a8c330cde1dc403f8bcb010a0cbc0e2975917fa025c61685cd0d2e23fc4a08223044e046c61798292839025e00a87430be61c8c045c1e3185d021629e809918420054619866f184a00c404a8593125600140424043975e14f404c8c21002a30cc3378c250e0e01fc6058983142a025c018892b04a22ff41e28005179500fe04c8c2108120054619866f0ee2309403f8c3517961a6c01f8c0b0992073c0218baf1306501c36a935480870264612801500fe30cc01f8c0b1796308433784c9008601aea378be2807f30d400a803f02f60a54114813f02d257fc39e874114c100fe01f877f002a0cbc12a808b0cea02740b495ff00d655fc530409d802a1762045c015052900fe5e58c350132308400a8c330cde30943838899007e02546588c27023624ac61188ed175e071c0029499185900569a8809918423094615839d0a3a2ebc3398589013a30d466b8c292f76157c24d840917c616340b388e32d5a005444785930a3e022c218409d813230846128c2b073a14745d7809d184e126439897bb17c616340c088db1816230cb2989a71851027604c8c21184a30ac1ce85cb0a3a2ebcbdd8be30b1a235c04e8c2f0f5e30c459f86db19d20b54605831b134102763b9851d175e19cc33b85092686308c6058699080e072c4094099984a02646198707013a30d40528c23015a164c2db85a700c630a41c9856103be1f3449680af181628545d780a90b7a1112057c09d186a02bc058d699185d02be0528c23013230cc61280ad0b26027461a85a71852077c464840b0b56309c3b88663144e078c236831b185a5a845e585f3185624fc0fd8bae815b027461a8099184a30cc3b89441185a02b45fe87472a26253c5e593710696302c617866303c62884a458be3049a524c02188590ac211fc61484ab184d02b6a208c2d18661c1c3b88bcb2d3230bc0f1947914420d2c05685870b8d02b639d848f0162119cbf78be31852126c49840a5813a30d43bd85ad024e027461a899d186202643fd8c32813b029404ccc252cc216146189685185602b4617977b27be5fec18d81c501320ebc5f18c232d3230d404e8c29015e0cfc60540af8b32102c24d87270fda20a446389350a3a153cbd58baf06022c22056d68518563094b308c31046602b461a8cd727be4b7461486dd038a0c6c24d938117c6308c0578c2706ca165438e8c2d2722147419f834b03c902be66b8c2909361dd461585cb18621c042d589e728822f2c1a58c2d12861ca45fe8a39129e302a056d6611219027604e80a58f2a029411e85d8814b1e5414a409dacc230c42a380878d0615bc209977b2df204f45a14085a88230b2040c2951866176427693d1047a57fc00583930c923084611851f0a6a32d46128c2d289a2294401406587861734203866f0d321cc424c8707125624a4491888d112e4e244e588a711664b14b31843508ba4ce40438a4509fe49c4061823880c7309438385a70b5a16ac6148c23184e158457897331192231c3e69005114e24b42608a450a3e0d9439d806301d230aa031c6690bce296413a84830ec5018679a80671e89017e3028c310f5e218a023c0611ce6297c79d40379c62604c7174029b062474c13a923c803f075c05683170dca011cb5786ed0286098c12d82cf00be041c28e93690296007cb5482470d0200a407996270ec6) (q (ReplayFast.packedGroup 6 0x493a03fc0150ae25dd43d88bf5290a1ecc5f94027810e15c49fc805e800315c4bba93510a3a594c01283d901860004b8780271afa380466f8e7b0a9216343bb81cb0cda172c46d97711a51009e2b88001018a0c6c4d593150186108cbba93510a3a594c01283d901925a1c01386530712033403f8c8917860e7404d80d1019e38d42ab8bf481a338742ab8da6819f14842dd91e2819b322402980ce819315c400080c50636030cbba93510a3a594c01283d90cee32240678bc3046203340648d6a819f342471885571b7d03163c797a10f210006061851d0ae25dd4b299351004a046c06285252ef6246c2d280011912159c18f80ce800338040008e86818b046c061851d0ae25dd4b299351004a0f6418d80c501a235f47008cdf049a16340e5977881a3030c28e85712eea594c9a8802507b20c6c06280cf199e35ac2c688e5105e5a8c5e440cfa6a20f645e180cd8aae2fe2064c9b1038e2f22062d3511911030e9a88c890a3a15c4bba965326a200941ec80c317f100962b8818b26ca1c6c012899a8187594c28e85710186391c7008cdf2cc21a0c2558413049a072c1918e8b1cce2d0c24c872b02361fb4bef40c381860314b308c48818b3124b2985710af21a0c2098b43027a5fec2258393259e23944218c9902ce1eecb7d8e30818714745e140bf8fa2351204fc3bf2cfa027a05dc7b3002902de5d58225178902d637f87031b6100067458d7d0002337a058c74108861d8448782be815f14d400540ad815a02bc31b8f3a815f1eac31d40ad9e6a26d479940a181421eac4dc40a580261ee463e409d9926014c3fb403da6b619543a285c1029a04dc18b84470dca00f204cc3dd09261b1200dc735003501760e5840b0ee6552cbb0938d1266190a029c0530f761ebc00940538132078c66b80530d1e30c463d840b00ba1474bdd858926a22efc5fa8139190a1ccc19f8c1a80bb014c0f18cd718f6102c3ba8c310d1e16dcbba942917ea321428e8bbf04620ca429b8d3280a7014c04c85ad18a9014e04c809d03c6510400a8c8d18f631542e68775041616cc0298c6f093a4e04392851d2f764d445df8bf5033a321402e8f26813b078c66b809995ee005204bc7b900290076a3f801c812312b47a4408b83aa0eca044c40b078616544a49584810b0cdc098808480d301a48c0918509e245f2040c24305e60202042c2552829020e121808182b20a3a03fd3730d7d00060e5824d064601fc1848ee310b6101c347800080ff09344a881cb06465de2000c32300025f1a035c319027a0c42014c255092601ec00b806330520c5a011c06b0e8e008c12a941502620c5c014982880eb05fc523406b8b7a4dc2032c5b726e1018e09889eb03820a4a014c255002e5d72011c5c50f3205f200bc1c30bc900560098795002a005c61780050d9a002c2ec4013802e30bc0098c29000a30d435086cd1866008c002858300c6005c6178015186a00c461880291846558c613801318522474616806509c603e4179819705f101960028017185e005461a80291846558c6138013185200c4618891d185a1924b454063800a005c61786cd186630d435080131852008c0028583002e30bc00a8c35006230c40098c292ac6309c24e802918460aac48e88c7185a22cc395943512061d5c93340318006053a014c48d0b5a160c2e34015800a005400b86cd185d0056619851f002e30bc0098c29000a14ac29a8533184e30c42ec86a1005200c461080150b2616549b8944118461bb4616848d00f62bec6158617007e2ebc0908be301f20ab4362403f882259da00ac017185e1cac6198013185212749ee88c7116613f41e08015092a308a018c017016100a600b8c2f0d4230cc0098c290047158c9d28c20802f001400b818b0a6a078a00bc6ab002e0a540118c310d8e0012011c3d5002f005c6188a250a3a2ebc3338005001e2f8c0098c29033a4d449b28c2318560cfc2e589511816236c0e58082802f14745d78005001e2f8c2c780131852005c613849d28521b6c6158c0b0112038c6164017800a163cc10814519d1004e00280130046005c617842701ad008e0098cd70116005e00985a70026001400b84a50046155200bc577000900561e083c32d1630b2009c013052a00142528575002a14d49b2935d0276266a00ac0c50027001400986cd1865004e25480050ada00140098c230e2a30d4252877d0a6a12cca1c801509a60e64396873d0216309c3248bfd185a0f0c05380032326495c151829f12f90056376800500065c0a009d2eb000b005400985d9000a30ac0098c31002e185c61680151866309404c8c21073a00c200bc015186600146158c25013230840098c310f6a30bc1ce8d250bb2238cab188ab184e0d94a264013984a0264610801500fe0014615801302d2309c01f8c350e6200a46118063091a002c362851f0b82005c0488593284a30a2031c48d0d461cf400586c50a3e005c2c988ae8053004c0b48c27007e30d4398800518560264612801500fe30842cd80290d3e1cf445780438a3e002a014c029002605a4613803f186a166c2278099184230940028c2b073a005403f8c33185a2984032809500160ea429c85b9065e10443624029802605a4613803f186a166c014403f802602646108c25000a30ac1ce80151866018c1d540138132308461280051856) (ReplayFast.packedGroup 6 0x14c64886a12946301464b86710ee20246bc7955f188a2abc646404d893a1a742ca804d0d921b5c2ad407d800201f4046c053013901f6ab186a1031201f400a808d0f6e306c6378c63188a0c8438385650cde1e244248923180a082c62a89d317b101f603e808d002901f60008c652ac631c43508189188e325c3ff8c1d04161d1c3bb8c5717b64dc4a6a869d039e01f463e8a09123a027a046c0010d420624ab1808d192e31946388c470122315c04d85930b4e01f463e891d2fe2027e64797a3190d026e0008909180e1a84a208c8f17b65034b128c86812300044848c070d42062462393d52abe19d4691408d8f6e318c0468c55091a1b12046c6a103123114337956318de12643838909180a1dc4203808d288232345ec840111d62efc5fa8335003d0236ab18c6f1212301439c87070d42062462285930b4e31eca3885ef01660c6c5fa8bbf0046069a03fc7d900f30004b6f406d825a01c2033c0011935018659885d680bf172c39c805d8e1a3c9a025c34d1805009e1aa8e270bd239ca012c0911e8d006608092d68003000466b851d2f7616249a88019004e1b34bdc956316960c6c1a5804b18ba01740128bbb19f233f465985cb09321cac51c8ca0804b017402585890002009c5a5834b00324d44bdd8cd7004a35cc73797811cd1009602e800119ae009c366804b18ba16245a5834b0d425ee418d8677268600649a897bb0a3a31d45f69781274a009202ec00119ae009c366804b18ba1624bb286dd26e2164c9c086772686558c00c93510a3a388c70f8e0b1c361264290871d182e0eb44cc404b8b12009cbb286dd00021a8433b93430d9a4d440258c11182a2b6c9d28c0c8097012c0e58775004e00042c497650dba4e045a5834b2f720c6c366801926a25eec28e87950026017c5f780b717d22f145f385cb0cda2b6c34e840b11fa2f94413805c80bf552c126885900be1f440638bd880bf552c974886910b220f41268c8517aa5bec22b8225275d0176b9b97fa80975eec28e8bab00024d4428e8589004e5d9436e8b4b06965ee418d80190d9a19dc9a18bbf2ac625dc5dd93710b264e04350804b198e33146618521285a1c746608c17075a0622025c24d060625dc42c87ed0e562eda013c027000200649a897bb0a3a335c64880b500ba1914352932d2686017c3ba804b19b233245dd8cb9194633cc681824d27c6172c24d872925d9012e0008cd70a3a5eec9a880270032324402e86452686017c2c4879106364cb435286a90d1202d40258bf3038e1dd40308e771bf6395c7258e7d0cda093424d840b013501860308e291dfa3cf412693e30b9a1ca4525885880c308940e387750fa2383c699405f9cda33ec7948da91c425d5c6a1405d8002006466b805d067e4d945d89351004e4d8c2c481390b26032a02ec0270a3a2ef4000802726a25eec0258c190f2a004c5f987d11905012e013801919224d44bdd8bcb1a2a352c3e58bc8804f014c00cca190001002628f801a8003005402580192f76000429e935100c2162402580192f76000429e935102920024bfd806c801305242c4804b004e002400c800126a201742e3974b00be09bc2cc87b10c0a142462a405f803231143d8802680bb009c00c805d0f62311202ec5bb028a052409a833f0b121474025802700120064bdd800126a201fc04f87b117ea13bc02e805f034a1b1202fc08706fe29d49b980bb06d226b202ec0792b7a0614061404b804e0064366805e804f0004bdd802726a2012a013c0190d9a2132004c0012f76009c38d805d26a214f4004801900ce0cfc030d7b900d9017600a801900120cfcbdc86048013147400a80270e36162423c80192f7600049a8806109221234bbd831b00121ec45fa808d06a202fc02e87b1017a3b342ab8cec817b0d442cc80e70a3602f205fceaf1776299476f4009af76018424880270e36000429e93510f0200240e4409b8b9a1ca452a408d9c0e38ac70880e71c2d01766728e8f0cda1a6402e4061804e1c6c00c97bb000214f49a8806c804f4d44bdd8019004e1624bb280010a7a01b401385892eca0064030890118cd01869a897bb0032009c2c4878b0d0a1e3cbb293df000214f424d805300c23244393833f0db239dc6fd8d790302336203fc53d00db18140298060804f4f7c2c493510316284c04684e480334d443889661003216040c58513028a4d9200cc0012cc2009c9a897bb0032598422c8344804f009c00a406780ce39ea013c5890a4a0c6c9618685290a5eec000935100961b6c3d9809b17e5000600a8027000201b419f97b915e901b600a8027000231fc48993510002147401380152f7631d40368bf5017e33f2036c001002a1ec463f4027acc2147400093512f76162467486db028a0c6c0138c5d17da2ee46148c13187a155c63a4027acc21c440c58512804b3a9c5fa8cfd1e56155c7114001804e009400086cd0b46594c33b806d090201fc06280151836315463787f118c503163d880148187021c05d8259018610ac8b0827323c9030e58090ac817702ec214842d213609cc85540bb817610bc8f0827322bd02ee85390dd213a43543ad95be804b000401385a30049009e4d58135123500962b88025026a149402f4025804e1b3c012965326a2147403f8571018a0c6c00a80bb013731845de8c830aae3062043c281218e)))) (q (q (ReplayFast.packedGroup 6 0x1e54066804d17b100fe3db884b180900f61928709049a087201ccc19185e2f5c6458321044100b600e93a1001d00a6099813505d1008e029969d0ca61aaca3c85b70b7a55e44f3802d2a46008ca1f93910f2a004c01487b900fe03cc0cf80e323e100a63ca8013014a1ee406d40238082279c9c8805328f2164c01480cf018e034405f80a1019a1dd42058abe80331a94a51801d00da1dec01e400f801e00749c0806d0ef61e5401080230d4a5104a518593002600e463c8c03003200f619b86f30c1e4f5c3708cb701f20e3a00ccc6d0e721274629877117e60cac38485ef0552318462181fb00322ef402f8c828047008c01cc00f00531e543dc801280470084007801d270201b46368c8b18f2314c011801d2702314c0368c79004231b42ca8bd7001e07ec19d8c432d424f744fa8c0280471e540098595177a02cc04686c718c1003e0078021807a279a007c09b001e1b1c029400f81a200841b080cb003a03349c080cf00da031c20587950026165401180bf001e02ec1258739093a1dd406280530be6027c2e5805f12a602840fd80fc801f1a9400e806d0ef6071419b86f3001e0e3c30786c127ae066a011c69d04fe03bc477847b0f9e02dc55d81fb014100863ca8013003a4e0406780cd0d3a01b406393910f421e8c05f86450caa194c2db931101762594065825b2966036c035811b089211e4044401f817e033406580c90176031c381824b0eea1274b6e401d809e00bc3ce879b00521d1c3a1873b0e8a1bac37686dd0f2a011c036801f05fa0c5c0a685c71136007401f94050071007617e8317029a171c05c801d0b820b2c9bb802300420142011d41f00a9007600e8568803f011c036804f005e1d1c3a2810b0f3a00a43a1873b0dd61bb436e8795091a124c2e185c501720f7400f8075028a008c41a82f30f0e0424034407582161714249848d07ba170c00f8491283e008402ac31702a207740554021866e0082023c02f2846013c3a3874502161e7401487430e761bac36e879500da02140988137007e008402385c50596014610080e70025011e2e3801f09260f72010c2f30216011c27285c70042124c1ee8068808f0bcc2e282cb00260b6409580e6807f12340b885c6805f013c3a3803f041e1d0c37683192e9a075c02080290e761d143ca8013005e1edc06c804700a100be0178c04809f1cec029809c809b1edc009403f808200a43a387430e761d14376804d009e4d84a52803f008e01540d0813504c1011e04c84df008d00fe3db803f1809015606c8051817e01e402880ce809f014c64887b7013501363ca8012808f529412182fd062204d418c403f802a00be5df804d17b100a600a87450e7628340684027815a39cc05e80171c4e0c840178dad0052379c0b5802703d6028c0b48c5d2e4a3c7a00bc017005300bc6d681c5017a1754a458b6103cd005e056802f1b5a0954ba38025066e00a45958017047d00be0568047017a099401580af18b9007e00f9199131a467200fc01f256a13ec954401f931a515a00ec143028a04c4039801d0c4603e41bb801f0b760154046401f838a54eca0e82552d5e5a8432692e100e900760a281310b8a16ec043802f01f614cc0808073009e007ca0f803f003a1bb43cf404f826252c4b50802d01f6136c26780b50b7617042e280810dda1e6c18b804f0c9a2c4a040c79526e24e0456a80b90105013e09894b12d421e543bf85c10b8a16ec02783170f361934595808f15aa020205ac77f05e62b6412d8312807f1a8401f402fac3e188c01780f701aa0ddc29d82f9016a037c0608073005a510406997e90dba58d40788c910e960432060c02f0c46195417e9517041258d436e879f018102d618b82fd018200b405a4087810e16ec039874726e20232043c1310c4617042e285bb0222021c178807106cd021e179844505b2021c8d5923d247e150461e411185e6014c03982d929624d840259238821f159462e402586d64c42000c001004902b600080ac808f000402340a58002029201dc00100750086000802081b7000406d410d800206ba02cc00100b104260008b38820f0004135410380020a52080c001101903fe00087c881bf000406f40fd800207ca079c00109cd039e00081028183000406040e38002450a06cc0012d6d03460008c70819f000462b40cd80022f6a065c001180d03260008c96818f000463e40c580023192061c001183902fe0008c8e817b000479d40bb80022fda05bc001188d02860008bc0813f000464340378002028401b409184ba5c7a01ec5ab007a02dc04f83630a2e0ad43b5403d813e16aca2085b30e8a253c01e8090816f558c046c001011902d604d80010fed027e04f852f2ac602763ca809c803b0074121409f8a5e014a04ec09b2c6e004a04dc001192502461fc85c6809b00040298c91009a31ec0488c45193a1762048c001012231540268c7b06a6071c64b8671044a014c6488771080e23fc039864b191902460268c7b0002014c64885d90b62508c20c404d8002325c338805319221dc40268c5501221762026c04d00e700042ec404d800208940e38353192e19c43b8840b11fe323414d939106c600040298c912ac631bc35081c7192e19c4112832d0ee2528c60287390136315434e840b0b2a0134513856318c631141da8073190a34cc5fa409b8002) (ReplayFast.packedGroup 6 0x158463c8565188612ac63684b7000a1dc460c808d00362fcc3d6824d192a004cac396e70696046c35294ad160a322a00dc08d0206004c1d4836280230d045f9400b8206002600a800b00e600243db801118f6535400e847080230054005807300121edc3508bb118de000400886790cea311400d8c8480230044005882d00e500460088015001601cc00487b70d422ec4637800108f2124424686bb188a005c2b1801b05520aac64286fb1192193c9704011801601cc00a800900021edc3508bb118de01f400886c480371c142e5877105521274a10801712524e041058725003a301445d82511835004624685c50b7a170c9b883cd2a4205140b9400b8036002c2dd83ab002214d411e8169002a041c0128001003d009603380b701a20334063803b0e622a7a00fc23d002a1eb4624866f02d231cc11180a70a3e14d429c810708221c1c04a849900062f744958929038e0e0445381ed098205841ce806f1911006eb4a800a801b0054004809b00a61cec51087630012026c029800d0b4e031c39d9381002e03340e28713013e172c330800f0176030c07f824d00c1006639c88708013009c0638019001205741d5823d018a027c2c980b70086509200cc027018e558c06886a101920094061801d121200549c0937100ca032c16d80170b260064062807d0a42007c9d280b701fa50b400d9261013e02fc016934c803f0094061801d0b764dc200cc0130696032401280c31212032c00a82db004e558c068801d26e20194014801f01764e0439580c7093a1dd435085bd0b762bec00c809f0c92172c02e84e314020284098941e805302142dd838a8033009406189090196005400e956301a203243958027018e12743ba801306961a8400c86132b5602ec0c380dd013d009617d96990049009e64e96fd00da0096029809b002611c41b180c70e8e036c9b84017819e005c62c87ad0029005e00b80cf004a314c00a80010f6e3154004823d27de5b9c0ae8c4b0b2615fc6274025812e033a00bc0cf0d42025c629400d875600849f786890c8a510458580d101c6033c05f809b1442003406380d7018a03a404f86150cc25f24474933d11ba242c5ad8d250d6e0e4c05b84790af500361d5809b14422c2c067802101a2510405f800d01d2027a006c59508161cd4be48a8501c1000e0018bb50f5a2f0c3db8bbf00120032001c027000600945db87ad1786005c00085610e0e14a43c4892311865ccc4ce8bb2804f1eb45e187b7177e05740064025801a1eb4ab18bc2802f2ee40368471001b1ee45de40098a6a00c2003c01d270100060008007065a000e3db8bbe80031eb400181fb000e002418d802704b65a24476801702360094006817b0f6e178c261800113e205844f540278006001c01280852d5d0096003832b01d9001e0018007003a003c0149370800f0024001832b06361eb40038059005602bc6d1400d8b060d62003c255000e51940128129024a27ac031864d03b600d403d800d2e8e05fa006c3a72011001e9ff8131000d0026001831b0435000e080800300720c840f5803e800700e4190803f008a00f40068989007204040e283210f0e00dc3d6804102d2000c0138e131c3a002460b4045931200e41908b5d006d00fe3db87ad1c6900f601e803902020c8418d87b70f5a38d40228147052500f6080831b13ae0dc4006898900720c8401e8047007e0dec1b49246808f19ec05484910b0e022a01fcc0d0092043a006c371131200e40808321007a1edc01f87ad1c6a51bc716952b0ae60034606839d008e0da49484047ae96002a020c69f0cf61cf423b84750ec900fe01c83210f5a386201ec039064200da01cc321007a303401c80130f721dec08081c506360d8c3a38253007e0baca4593ff291202c4a2c940b0122147c08280e502c2385471483570c6201da01fc3210f6e306a01ec0390f72040418d868701520a440ea96992c6e0d5c2c3877b038a1cec9f7809302a216f407a83b280730cb419087b91992558c009877b0202071418d87b719961cec0ae87610faa0d8a016c5ab0b5a1a04bd195ab2d1611dc075828703ea17c2014c5bb0015008e601809b18c231b402597248027008c00987472742026c00995130b4e1d1c9d08023005a31e40098747272200f402d93a12a2616dc2d396290c8a008c4f38041025e00a401c84792d7e00ba01cc11b0d12011c6294029807a004ca8985a70e8e4e4402d812f13ce010411a83df035a00fc9d096290072008c0148c18808f322c0448c6c805316dc32285bd294e00a4b5f82cd069e51ac53d8253099628fc6c8403d8082279c9c88023002658a4a8987472742169c2db803f296600e4344877b007a31e45eb8217030e322c6368c5330220aaa01ec5930f0631e460c877117ae322c6298c6d039e1734205803d10262fcc02b876c805f00bc63c403f808202e2017c5631885004e01f9391004600bca3c85b7013600e43ca804700962f5c026878724420df4009404d9806004c64589071831011e017800e807f0234017c04113ce4e4441593a1005e1e54009803f008d00e6011802d0f2a004c02680390e8e544c9d085bb2a460232026cbd7019a20ac3db8bd880731e54009822300464e444f38041009a00fc4158039180500fe02687b7191a31bc60d803f18a9013606180cb01a202fc42580ce808f)) (q (ReplayFast.packedGroup 3 0x26c000802f076a320c33485cb001e30645168bd680030084636800f1832004c1a5809b002a000400286d5055623240088bd680372fcc9f18bd68023000c6308005013616fc5168c830cde0ed46214005811a040c63c873b000631842d38b532aad000e0818003004231b2001c4b7000a006c081801118f2003c60c80130696026c000870709da008c105801717ae2a7415582a90b7e02cc4668c431906000c9c681d929262fca008c00f1832004c1a5809b00021c1c2b9835700e209dc2d385af0066046c00b944118da0c1c64583df0932000c39a83c3124a49ec1268010803712dc002809b0036003c1f2401b8136) (q (ReplayFast.packedGroup 2 0x2a000c0090002001404d8771002e040c0098021000e082caaf899d069631b460c8c031916324424e82510dfa2f5cb6e875902810006081808d0136000c63080050a7a000401783b519061c142e5802118da12740078c19002a1dc429a801110b60064601948b0035006612880188023000c63080050a7a) (ReplayFast.packedGroup 0 0x1500061ee40004003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32816 : (runProg 6 (evenMask 217) (s32816,get4 s32816 0) p32816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h112 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z6406,(R u1 Z5 1)⟩,⟨Z1116,Z4257,(R Z7595 u116 116),Z1116⟩,⟨(R u68 Z1862 68),(R (R Z4958 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,(R Z5520 u96 96),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3645,Z6657,(R u1 Z180 1)⟩,⟨Z1316,(R Z4426 u96 96),Z7755,Z1316⟩,⟨(R Z2052 u48 48),(R (R Z5042 u15 15) u79 79),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2786 117),(R Z5645 u96 96),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3805,Z6978,(R Z515 u15 15)⟩,⟨Z1461,Z4537,Z1461,Z1461⟩,⟨Z2219,Z5182,Z2219,Z2219⟩,⟨(R u57 Z2949 57),Z5778,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z914,(R (R Z4109 u15 15) u79 79),Z7243,Z914⟩,⟨(R Z1627 u16 16),Z4700,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u112 Z2386 112),Z5355,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3158,Z6030,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3501,Z6470,(R u65 Z24 65)⟩,⟨Z1151,Z4289,Z7656,Z1151⟩,⟨Z1919,(R (R (R Z4979 u15 15) u79 79) u96 96),Z1919,Z1919⟩,⟨Z2680,Z5562,Z2680,Z2680⟩⟩,⟨⟨Z251,Z3696,(R Z6746 u116 116),Z251⟩,⟨Z1348,(R Z4455 u96 96),(R Z7810 u116 116),Z1348⟩,⟨(R u57 Z2102 57),(R Z5065 u87 87),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z5675,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3868,Z7049,(R (R Z620 u14 14) u15 15)⟩,⟨Z1504,Z4573,Z1504,Z1504⟩,⟨Z2245,(R (R Z5239 u87 87) u96 96),Z2245,Z2245⟩,⟨(R u121 Z2981 121),Z5812,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z969 u87 87),(R Z4137 u96 96),(R Z7318 u116 116),(R Z969 u87 87)⟩,⟨Z1735,Z4728,Z1735,Z1735⟩,⟨(R (R Z2426 u15 15) u48 48),Z5380,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3259 u128 128),Z6114,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3569,Z6534,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1231 u72 72) u87 87),Z4337,(R Z7695 u116 116),(R (R Z1231 u72 72) u87 87)⟩,⟨Z1969,(R (R Z4997 u15 15) u79 79),Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R Z5594 u96 96),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3732,(R Z6827 u116 116),(R u4 Z346 4)⟩,⟨Z1381,Z4478,Z1381,Z1381⟩,⟨Z2157,Z5103,Z2157,Z2157⟩,⟨(R Z2908 u116 116),Z5705,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z3898 u15 15) u79 79),(R Z7116 u116 116),(R u78 Z688 78)⟩,⟨(R u78 Z1543 78),Z4608,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2299,(R Z5287 u87 87),Z2299,Z2299⟩,⟨(R u121 Z3029 121),Z5856,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z1010 68),Z4177,Z7502,(R u68 Z1010 68)⟩,⟨Z1765,(R (R Z4919 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u112 (R u80 Z2493 80) 112),Z5415,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3317,Z6194,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3601,Z6570,(R u4 Z151 4)⟩,⟨(R u121 Z1279 121),Z4389,Z7723,(R u121 Z1279 121)⟩,⟨Z2005,(R (R Z5017 u15 15) u79 79),Z2005,Z2005⟩,⟨(R u53 Z2754 53),(R Z5621 u96 96),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R Z6872 u116 116),(R u65 Z431 65)⟩,⟨Z1415,Z4508,Z1415,Z1415⟩,⟨Z2183,Z5128,Z2183,Z2183⟩,⟨(R u121 Z2932 121),Z5741,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z864,(R (R Z4064 u15 15) u79 79),Z7148,Z864⟩,⟨Z1592,Z4646,Z1592,Z1592⟩,⟨Z2354,Z5329,Z2354,Z2354⟩,⟨Z3094,Z5958,Z3094,Z3094⟩⟩,⟨⟨Z1076,(R Z4214 u87 87),Z7540,Z1076⟩,⟨Z1818,(R (R Z4938 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2581,Z5473,Z2581,Z2581⟩,⟨Z3373,Z6274,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3430,Z6416,(R u1 Z9 1)⟩,⟨Z1123,(R Z4263 u96 96),Z7600,Z1123⟩,⟨(R u53 Z1879 53),(R (R Z4965 u15 15) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z5531,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3671,Z6674,(R u65 Z202 65)⟩,⟨Z1328,(R Z4432 u96 96),Z7760,Z1328⟩,⟨(R u112 Z2058 112),(R (R Z5046 u15 15) u79 79),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2806,(R Z5650 u96 96),Z2806,Z2806⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z3823,Z6986,(R (R Z541 u76 76) u79 79)⟩,⟨Z1472,Z4549,Z1472,Z1472⟩,⟨Z2225,Z5189,Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z5782,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z922,(R (R Z4114 u15 15) u79 79),Z7250,Z922⟩,⟨(R u65 Z1692 65),Z4708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5362,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3183,Z6061,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,(R Z6486 u116 116),(R u65 Z28 65)⟩,⟨Z1191,Z4300,Z7667,Z1191⟩,⟨Z1935,(R (R (R Z4983 u15 15) u79 79) u96 96),Z1935,Z1935⟩,⟨Z2691,Z5573,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z274 78),Z3712,Z6794,(R u78 Z274 78)⟩,⟨Z1363,(R Z4460 u96 96),Z7823,Z1363⟩,⟨(R u121 Z2119 121),Z5074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2846 117),Z5686,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3876,Z7085,(R u78 Z633 78)⟩,⟨Z1511,Z4580,Z1511,Z1511⟩,⟨(R Z2268 u48 48),(R (R Z5246 u87 87) u96 96),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3001 57),Z5824,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4142,(R Z7341 u116 116),(R u4 Z978 4)⟩,⟨Z1743,(R (R (R Z4904 u15 15) u79 79) u87 87),Z1743,Z1743⟩,⟨(R u112 Z2432 112),Z5393,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u64 Z3265 64),Z6129,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,Z6542,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,Z4360,(R Z7703 u116 116),Z1235⟩,⟨Z1974,(R (R Z5001 u15 15) u79 79),Z1974,Z1974⟩,⟨(R u117 Z2739 117),(R Z5600 u96 96),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3738,(R Z6837 u116 116),(R u1 Z389 1)⟩,⟨Z1388,Z4484,Z1388,Z1388⟩,⟨Z2161,Z5111,Z2161,Z2161⟩,⟨(R u57 Z2916 57),Z5712,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z3926,(R Z7126 u116 116),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1548 u96 96),Z4617,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2318,(R Z5291 u87 87),Z2318,Z2318⟩,⟨(R u121 Z3039 121),Z5861,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u53 Z1030 53),Z4185,Z7508,(R u53 Z1030 53)⟩,⟨Z1789,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1789,Z1789⟩,⟨Z2507,Z5423,Z2507,Z2507⟩,⟨Z3325,Z6210,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3614,Z6602,(R u4 Z155 4)⟩,⟨Z1293,Z4408,Z7733,Z1293⟩,⟨Z2012,(R (R Z5021 u15 15) u79 79),Z2012,Z2012⟩,⟨(R u53 Z2758 53),(R Z5626 u96 96),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z456,Z3786,Z6891,Z456⟩,⟨Z1422,Z4512,Z1422,Z1422⟩,⟨Z2187,Z5142,Z2187,Z2187⟩,⟨(R u121 Z2936 121),Z5749,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z885,(R (R (R Z4072 u15 15) u79 79) u96 96),(R Z7165 u116 116),Z885⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z4678,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2371 u14 14) u48 48),Z5338,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨(R Z3102 u116 116),Z5978,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z1093,(R Z4224 u87 87),(R Z7555 u116 116),Z1093⟩,⟨(R u4 Z1828 4),(R (R Z4942 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2605,Z5502,Z2605,Z2605⟩,⟨Z3382,Z6354,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3477,Z6434,(R u1 Z15 1)⟩,⟨Z1127,Z4272,Z7627,Z1127⟩,⟨(R u117 Z1903 117),(R (R Z4969 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2663 u116 116),Z5539,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3679,(R Z6694 u116 116),(R u65 Z214 65)⟩,⟨Z1336,(R Z4440 u96 96),Z7772,Z1336⟩,⟨(R u112 Z2070 112),(R (R Z5051 u15 15) u79 79),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u53 Z2810 53),Z5661,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3835,Z6998,(R u4 Z554 4)⟩,⟨Z1495,Z4554,Z1495,Z1495⟩,⟨Z2235,(R Z5200 u87 87),Z2235,Z2235⟩,⟨(R u121 Z2973 121),Z5786,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z940,(R (R Z4119 u15 15) u79 79),Z7259,Z940⟩,⟨Z1706,Z4718,Z1706,Z1706⟩,⟨(R u78 Z2394 78),Z5369,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3208 u128 128),Z6074,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z6498,(R u65 Z32 65)⟩,⟨Z1197,Z4310,(R Z7676 u116 116),Z1197⟩,⟨Z1945,(R (R (R Z4988 u15 15) u79 79) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2724 53),Z5583,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3718,(R Z6804 u116 116),(R Z303 u15 15)⟩,⟨Z1370,(R Z4467 u96 96),(R Z7838 u116 116),Z1370⟩,⟨(R u121 Z2126 121),Z5078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2877 64),Z5697,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z3881,Z7098,(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1521 u14 14),Z4586,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2276,(R Z5260 u87 87),Z2276,Z2276⟩,⟨(R u57 Z3011 57),Z5831,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4157,(R Z7368 u116 116),(R u4 Z986 4)⟩,⟨Z1750,(R (R Z4909 u15 15) u79 79),Z1750,Z1750⟩,⟨Z2441,Z5404,Z2441,Z2441⟩,⟨(R u64 Z3271 64),Z6146,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,Z6549,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),Z4368,(R Z7710 u116 116),(R u57 Z1248 57)⟩,⟨Z1982,(R (R Z5007 u15 15) u79 79),Z1982,Z1982⟩,⟨(R u117 Z2743 117),(R Z5609 u96 96),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3750,Z6852,(R u65 Z415 65)⟩,⟨Z1392,Z4494,Z1392,Z1392⟩,⟨Z2167,(R Z5115 u96 96),Z2167,Z2167⟩,⟨(R u57 Z2921 57),Z5720,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z703 78),Z3958,Z7131,(R u78 Z703 78)⟩,⟨Z1557,Z4625,Z1557,Z1557⟩,⟨Z2334,(R Z5311 u87 87),Z2334,Z2334⟩,⟨Z3060,Z5866,Z3060,Z3060⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4190 u87 87),Z7514,(R u53 Z1041 53)⟩,⟨Z1799,(R (R (R Z4927 u15 15) u79 79) u87 87),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5439 u96 96),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,Z6222,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3629,Z6618,(R u68 Z162 68)⟩,⟨Z1300,Z4416,(R Z7739 u116 116),Z1300⟩,⟨Z2026,(R (R Z5027 u15 15) u79 79),Z2026,Z2026⟩,⟨(R u53 Z2762 53),(R Z5630 u96 96),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3793,Z6920,(R Z465 u14 14)⟩,⟨(R (R Z1441 u76 76) u96 96),Z4517,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2194,Z5148,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z5755,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z895,(R (R Z4092 u15 15) u79 79),Z7211,Z895⟩,⟨(R u64 Z1610 64),Z4684,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u112 Z2377 112),(R Z5342 u96 96),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z5990,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z1101,(R Z4238 u87 87),Z7569,Z1101⟩,⟨(R u4 Z1836 4),(R (R Z4947 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2609 u116 116),Z5507,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3388,Z6366,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z6458,(R u65 Z20 65)⟩,⟨Z1137,Z4277,Z7639,Z1137⟩,⟨(R u117 Z1911 117),(R (R Z4975 u15 15) u79 79),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2669,Z5550,Z2669,Z2669⟩⟩,⟨⟨Z228,Z3689,Z6738,Z228⟩,⟨Z1340,(R Z4450 u96 96),(R Z7792 u116 116),Z1340⟩,⟨(R u57 Z2086 57),(R (R Z5055 u15 15) u79 79),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),Z5668,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3841,(R Z7025 u116 116),(R u4 Z566 4)⟩,⟨Z1499,Z4566,Z1499,Z1499⟩,⟨Z2239,(R (R Z5222 u87 87) u96 96),Z2239,Z2239⟩,⟨(R u121 Z2977 121),Z5792,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z964 u87 87),Z4126,Z7283,(R Z964 u87 87)⟩,⟨Z1724,Z4724,Z1724,Z1724⟩,⟨Z2415,Z5376,Z2415,Z2415⟩,⟨Z3237,Z6090,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,Z6517,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1207,Z4321,Z7688,Z1207⟩,⟨Z1961,(R (R Z4992 u15 15) u79 79),Z1961,Z1961⟩,⟨(R u53 Z2728 53),(R Z5588 u96 96),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u87 87),Z3726,Z6823,(R (R (R Z332 u72 72) u79 79) u87 87)⟩,⟨Z1375,Z4472,(R Z7849 u116 116),Z1375⟩,⟨Z2147,Z5084,Z2147,Z2147⟩,⟨Z2895,Z5701,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z683 78),Z3885,Z7112,(R u78 Z683 78)⟩,⟨Z1533,Z4597,Z1533,Z1533⟩,⟨(R u112 Z2285 112),(R Z5273 u87 87),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3015 57),Z5836,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4170,Z7491,(R u68 Z999 68)⟩,⟨Z1761,(R (R Z4913 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u112 Z2485 112),Z5409,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u64 Z3279 64),(R Z6164 u116 116),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3593,Z6557,(R u4 Z146 4)⟩,⟨(R u121 Z1271 121),Z4374,Z7715,(R u121 Z1271 121)⟩,⟨Z1995,(R (R Z5011 u15 15) u79 79),Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R Z5614 u96 96),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3763,Z6860,(R u65 Z424 65)⟩,⟨Z1398,Z4501,Z1398,Z1398⟩,⟨Z2177,(R Z5123 u96 96),Z2177,Z2177⟩,⟨(R u57 Z2928 57),Z5728,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4054 u15 15) u79 79) u87 87),(R Z7135 u116 116),(R u65 Z840 65)⟩,⟨Z1564,Z4637,Z1564,Z1564⟩,⟨Z2346,Z5325,Z2346,Z2346⟩,⟨(R u64 Z3070 64),Z5871,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z4204 u87 87) u96 96),Z7527,(R u117 Z1059 117)⟩,⟨Z1814,(R (R (R Z4934 u15 15) u79 79) u87 87),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5452,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,Z6254,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3639,Z6638,(R u68 Z173 68)⟩,⟨Z1310,Z4420,Z7749,Z1310⟩,⟨Z2030,(R (R Z5032 u15 15) u79 79),Z2030,Z2030⟩,⟨(R u117 Z2782 117),(R Z5640 u96 96),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3799,Z6967,(R u78 Z485 78)⟩,⟨(R (R Z1446 u76 76) u96 96),Z4524,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z2206,Z5157,Z2206,Z2206⟩,⟨(R u121 Z2945 121),Z5767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z905,(R (R Z4104 u15 15) u79 79),Z7234,Z905⟩,⟨Z1617,Z4690,Z1617,Z1617⟩,⟨Z2382,(R Z5348 u96 96),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6010,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z1108,(R Z4246 u87 87),Z7579,Z1108⟩,⟨(R u68 Z1851 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2618,(R Z5513 u96 96),Z2618,Z2618⟩,⟨Z3417,Z6382,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z6409,(R u1 Z6 1)⟩,⟨Z1117,Z4260,Z7597,Z1117⟩,⟨(R Z1865 u116 116),(R (R Z4962 u15 15) u79 79),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2634,Z5524,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z181 1),Z3647,Z6658,(R u1 Z181 1)⟩,⟨Z1317,(R Z4428 u96 96),Z7756,Z1317⟩,⟨Z2053,(R (R Z5043 u15 15) u79 79),Z2053,Z2053⟩,⟨(R u117 Z2787 117),(R Z5646 u96 96),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z517,Z3806,(R Z6980 u116 116),Z517⟩,⟨Z1469,Z4544,Z1469,Z1469⟩,⟨Z2220,Z5183,Z2220,Z2220⟩,⟨(R u57 Z2950 57),Z5779,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z915,(R (R Z4110 u15 15) u79 79),Z7244,Z915⟩,⟨(R u1 Z1663 1),Z4703,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5357,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R u64 Z3172 64),Z6034,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,Z6474,(R u65 Z25 65)⟩,⟨Z1182,Z4290,Z7661,Z1182⟩,⟨Z1924,(R (R (R Z4980 u15 15) u79 79) u96 96),Z1924,Z1924⟩,⟨Z2684,Z5563,Z2684,Z2684⟩⟩,⟨⟨(R Z254 u14 14),Z3707,Z6752,(R Z254 u14 14)⟩,⟨Z1349,(R Z4456 u96 96),Z7812,Z1349⟩,⟨(R u121 Z2112 121),(R Z5069 u87 87),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2835 117),Z5681,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3873,(R Z7051 u116 116),(R (R Z621 u14 14) u15 15)⟩,⟨Z1505,Z4574,Z1505,Z1505⟩,⟨(R Z2264 u48 48),(R (R Z5241 u87 87) u96 96),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z2982 121),Z5814,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z970,(R Z4138 u96 96),Z7332,Z970⟩,⟨Z1736,Z4730,Z1736,Z1736⟩,⟨(R u112 Z2428 112),Z5381,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3260 u128 128),Z6118,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,Z6537,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z4345,Z7698,(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z1971,(R (R Z4998 u15 15) u79 79),Z1971,Z1971⟩,⟨(R u53 Z2736 53),(R Z5595 u96 96),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3733,Z6831,(R u4 Z347 4)⟩,⟨Z1384,Z4480,Z1384,Z1384⟩,⟨Z2158,Z5104,Z2158,Z2158⟩,⟨(R Z2909 u128 128),Z5706,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z3902,Z7120,(R u80 (R u78 Z689 78) 80)⟩,⟨Z1544,Z4609,Z1544,Z1544⟩,⟨Z2306,(R Z5288 u87 87),Z2306,Z2306⟩,⟨(R u121 Z3036 121),Z5858,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z1013 68),Z4178,Z7504,(R u68 Z1013 68)⟩,⟨Z1782,(R (R Z4920 u15 15) u79 79),Z1782,Z1782⟩,⟨(R u112 (R u80 Z2495 80) 112),Z5416,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3319,Z6198,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3602,Z6578,(R u4 Z152 4)⟩,⟨(R u121 Z1280 121),Z4390,Z7724,(R u121 Z1280 121)⟩,⟨Z2008,(R (R Z5018 u15 15) u79 79),Z2008,Z2008⟩,⟨(R u53 Z2755 53),(R Z5622 u96 96),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z3782,(R Z6876 u116 116),Z436⟩,⟨Z1418,Z4509,Z1418,Z1418⟩,⟨Z2184,Z5134,Z2184,Z2184⟩,⟨(R u121 Z2933 121),Z5742,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z873,(R (R Z4068 u15 15) u79 79),(R Z7156 u116 116),Z873⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z4648,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2356,Z5330,Z2356,Z2356⟩,⟨(R (R Z3099 u116 116) u128 128),Z5962,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z1087,(R Z4220 u87 87),Z7541,Z1087⟩,⟨(R u4 Z1822 4),(R (R (R Z4939 u15 15) u79 79) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z5485,Z2582,Z2582⟩,⟨Z3375,Z6278,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,Z6418,(R u1 Z12 1)⟩,⟨Z1124,(R Z4264 u96 96),Z7601,Z1124⟩,⟨(R u53 Z1885 53),(R (R (R Z4966 u15 15) u79 79) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,Z5534,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z206 65),Z3674,Z6678,(R u65 Z206 65)⟩,⟨Z1329,(R Z4436 u96 96),(R Z7761 u116 116),Z1329⟩,⟨Z2059,(R (R Z5047 u15 15) u79 79),Z2059,Z2059⟩,⟨(R u53 Z2807 53),(R Z5651 u96 96),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z3828,Z6989,(R (R Z544 u76 76) u79 79)⟩,⟨Z1473,Z4550,Z1473,Z1473⟩,⟨Z2228,Z5191,Z2228,Z2228⟩,⟨(R u57 Z2954 57),Z5783,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z928,(R (R Z4116 u15 15) u79 79),Z7252,Z928⟩,⟨(R u65 Z1694 65),Z4713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2391,Z5365,Z2391,Z2391⟩,⟨(R Z3205 u128 128),Z6062,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,Z6493,(R u65 Z29 65)⟩,⟨Z1193,Z4301,Z7673,Z1193⟩,⟨Z1937,(R (R (R Z4985 u15 15) u79 79) u96 96),Z1937,Z1937⟩,⟨Z2692,Z5574,Z2692,Z2692⟩⟩,⟨⟨(R Z277 u72 72),Z3713,Z6798,(R Z277 u72 72)⟩,⟨Z1364,(R Z4462 u96 96),Z7827,Z1364⟩,⟨(R u121 Z2121 121),(R Z5075 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z5693,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z634 78),Z3877,(R Z7093 u116 116),(R u78 Z634 78)⟩,⟨Z1513,Z4582,Z1513,Z1513⟩,⟨(R u112 Z2269 112),(R Z5250 u87 87),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3002 57),Z5825,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4145,Z7343,(R u4 Z980 4)⟩,⟨Z1744,(R (R Z4905 u15 15) u79 79),Z1744,Z1744⟩,⟨(R u112 Z2433 112),Z5394,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u64 Z3266 64),Z6130,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,Z6544,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),Z4362,Z7706,(R u57 Z1239 57)⟩,⟨Z1975,(R (R Z5002 u15 15) u79 79),Z1975,Z1975⟩,⟨(R u117 Z2740 117),(R Z5604 u96 96),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3739,Z6839,(R u1 Z392 1)⟩,⟨Z1389,Z4489,Z1389,Z1389⟩,⟨Z2162,Z5112,Z2162,Z2162⟩,⟨(R u57 Z2917 57),Z5713,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z3934,Z7128,(R u80 (R u78 Z693 78) 80)⟩,⟨Z1553,Z4618,Z1553,Z1553⟩,⟨Z2319,(R Z5299 u87 87),Z2319,Z2319⟩,⟨(R u121 Z3040 121),Z5862,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u53 Z1032 53),Z4186,Z7509,(R u53 Z1032 53)⟩,⟨Z1790,(R (R (R (R Z4924 u15 15) u79 79) u87 87) u96 96),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5431 u96 96),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z6214,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3615,Z6606,(R u4 Z156 4)⟩,⟨Z1294,Z4409,Z7735,Z1294⟩,⟨Z2021,(R (R Z5023 u15 15) u79 79),Z2021,Z2021⟩,⟨(R u53 Z2759 53),(R Z5627 u96 96),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3787,Z6895,(R Z461 u14 14)⟩,⟨Z1424,Z4513,Z1424,Z1424⟩,⟨Z2188,Z5143,Z2188,Z2188⟩,⟨(R u121 Z2937 121),Z5751,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z887,(R (R Z4076 u15 15) u79 79),Z7167,Z887⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z4680,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2374 u14 14) u48 48),Z5339,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R (R Z3103 u116 116) u128 128),Z5982,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z1097,(R Z4230 u87 87),Z7561,Z1097⟩,⟨(R u4 Z1831 4),(R (R Z4943 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,Z5504,Z2606,Z2606⟩,⟨Z3384,Z6358,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3481,(R Z6442 u116 116),(R u1 Z16 1)⟩,⟨Z1128,Z4273,Z7633,Z1128⟩,⟨(R u117 Z1905 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,Z5541,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3682,(R Z6702 u116 116),(R u65 Z218 65)⟩,⟨Z1337,(R Z4445 u96 96),Z7778,Z1337⟩,⟨(R u112 Z2073 112),(R (R Z5052 u15 15) u79 79),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2817 53),Z5663,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3837,Z7005,(R u4 Z555 4)⟩,⟨Z1496,Z4556,Z1496,Z1496⟩,⟨Z2236,(R Z5202 u87 87),Z2236,Z2236⟩,⟨(R u121 Z2974 121),Z5787,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z941,(R (R Z4120 u15 15) u79 79),Z7274,Z941⟩,⟨Z1712,Z4719,Z1712,Z1712⟩,⟨Z2401,Z5370,Z2401,Z2401⟩,⟨Z3209,Z6078,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,Z6502,(R u65 Z33 65)⟩,⟨Z1198,Z4312,Z7678,Z1198⟩,⟨Z1947,(R (R (R Z4989 u15 15) u79 79) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2725 53),Z5584,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3719,Z6809,Z304⟩,⟨Z1372,(R Z4468 u96 96),(R Z7840 u116 116),Z1372⟩,⟨(R u121 Z2128 121),Z5080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z5698,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z3882,(R Z7105 u116 116),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1526 u14 14),Z4587,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u112 Z2279 112),(R Z5262 u87 87),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3012 57),Z5833,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z987 4),Z4158,(R Z7386 u116 116),(R u4 Z987 4)⟩,⟨Z1752,(R (R Z4910 u15 15) u79 79),Z1752,Z1752⟩,⟨Z2444,Z5405,Z2444,Z2444⟩,⟨(R u64 Z3273 64),Z6150,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,Z6550,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1265 121),(R Z4369 u96 96),Z7712,(R u121 Z1265 121)⟩,⟨Z1984,(R (R Z5008 u15 15) u79 79),Z1984,Z1984⟩,⟨(R u117 Z2744 117),(R Z5611 u96 96),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3754,(R Z6854 u116 116),(R u65 Z418 65)⟩,⟨Z1393,Z4496,Z1393,Z1393⟩,⟨Z2171,(R Z5117 u96 96),Z2171,Z2171⟩,⟨(R u57 Z2922 57),Z5721,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z811,Z3970,Z7132,Z811⟩,⟨Z1558,Z4630,Z1558,Z1558⟩,⟨Z2342,(R Z5312 u87 87),Z2342,Z2342⟩,⟨Z3061,Z5867,Z3061,Z3061⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4198 u87 87),Z7518,(R u53 Z1043 53)⟩,⟨Z1805,(R (R (R Z4929 u15 15) u79 79) u87 87),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5440 u96 96),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R Z6226 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3632,(R Z6622 u116 116),(R u68 Z163 68)⟩,⟨Z1302,Z4417,Z7743,Z1302⟩,⟨Z2027,(R (R Z5028 u15 15) u79 79),Z2027,Z2027⟩,⟨(R u53 Z2763 53),(R Z5631 u96 96),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3794,Z6949,(R Z466 u14 14)⟩,⟨(R (R Z1443 u76 76) u96 96),Z4520,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2195,Z5153,Z2195,Z2195⟩,⟨(R u121 Z2942 121),Z5756,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z899,(R (R Z4097 u15 15) u79 79),Z7221,Z899⟩,⟨Z1611,Z4686,Z1611,Z1611⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z5344 u96 96),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5998,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z1102,(R Z4240 u87 87),Z7572,Z1102⟩,⟨(R u4 Z1837 4),(R (R Z4948 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2610 u116 116),Z5508,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3412,Z6370,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6462,(R u65 Z21 65)⟩,⟨Z1141,Z4281,Z7640,Z1141⟩,⟨(R u117 Z1913 117),(R (R Z4976 u15 15) u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,Z5551,Z2671,Z2671⟩⟩,⟨⟨Z244,Z3690,Z6740,Z244⟩,⟨Z1341,(R Z4452 u96 96),Z7803,Z1341⟩,⟨(R u57 Z2089 57),(R (R Z5056 u15 15) u79 79),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),Z5669,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z599,Z3854,Z7031,Z599⟩,⟨Z1500,Z4568,Z1500,Z1500⟩,⟨Z2240,(R Z5234 u87 87),Z2240,Z2240⟩,⟨(R u121 Z2978 121),Z5793,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z966 u87 87),Z4128,(R Z7285 u116 116),(R Z966 u87 87)⟩,⟨Z1726,Z4725,Z1726,Z1726⟩,⟨Z2418,Z5377,Z2418,Z2418⟩,⟨Z3255,(R Z6094 u116 116),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,(R Z6526 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1208,Z4322,Z7692,Z1208⟩,⟨Z1962,(R (R Z4993 u15 15) u79 79),Z1962,Z1962⟩,⟨(R u53 Z2729 53),(R Z5590 u96 96),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z6824,(R u4 Z335 4)⟩,⟨Z1376,Z4473,Z1376,Z1376⟩,⟨Z2149,Z5086,Z2149,Z2149⟩,⟨Z2901,Z5702,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z684 78),Z3886,Z7113,(R u78 Z684 78)⟩,⟨(R u78 Z1534 78),Z4600,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2292 u76 76),(R Z5274 u87 87),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u121 Z3026 121),Z5837,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z1002 68),Z4173,Z7492,(R u68 Z1002 68)⟩,⟨Z1762,(R (R Z4915 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u112 (R u80 Z2487 80) 112),Z5411,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨(R u64 Z3282 64),Z6178,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3594,(R Z6561 u116 116),(R u4 Z148 4)⟩,⟨(R u121 Z1274 121),Z4380,Z7719,(R u121 Z1274 121)⟩,⟨Z1998,(R (R Z5012 u15 15) u79 79),Z1998,Z1998⟩,⟨(R u117 Z2751 117),(R Z5615 u96 96),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R Z6867 u116 116),(R u65 Z427 65)⟩,⟨Z1401,Z4502,Z1401,Z1401⟩,⟨Z2178,(R Z5124 u96 96),Z2178,Z2178⟩,⟨(R u57 Z2929 57),Z5729,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4056 u15 15) u79 79) u87 87),Z7141,(R u65 Z843 65)⟩,⟨Z1566,Z4642,Z1566,Z1566⟩,⟨Z2347,Z5326,Z2347,Z2347⟩,⟨(R u64 Z3071 64),Z5872,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4206 u87 87),Z7528,(R u117 Z1067 117)⟩,⟨Z1815,(R (R (R Z4935 u15 15) u79 79) u87 87),Z1815,Z1815⟩,⟨Z2560,Z5460,Z2560,Z2560⟩,⟨Z3357,Z6262,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z3641,Z6642,(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1311,(R Z4421 u96 96),Z7750,Z1311⟩,⟨Z2033,(R (R Z5033 u15 15) u79 79),Z2033,Z2033⟩,⟨(R u117 Z2783 117),(R Z5642 u96 96),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z490 u76 76),Z3800,Z6971,(R Z490 u76 76)⟩,⟨Z1447,Z4529,Z1447,Z1447⟩,⟨Z2207,Z5168,Z2207,Z2207⟩,⟨Z2946,Z5774,Z2946,Z2946⟩⟩,⟨⟨Z908,(R (R Z4105 u15 15) u79 79),(R Z7236 u116 116),Z908⟩,⟨(R u64 Z1619 64),Z4692,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u78 Z2383 78),(R Z5350 u96 96),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6014,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z1113,(R Z4248 u87 87),Z7580,Z1113⟩,⟨(R u68 Z1853 68),(R (R Z4952 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2620,(R Z5517 u96 96),Z2620,Z2620⟩,⟨Z3418,Z6386,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z6412,(R u1 Z7 1)⟩,⟨Z1119,(R Z4261 u96 96),Z7598,Z1119⟩,⟨Z1871,(R (R Z4963 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2635,Z5528,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z186 1),Z3649,Z6662,(R u1 Z186 1)⟩,⟨Z1325,(R Z4429 u96 96),(R Z7757 u116 116),Z1325⟩,⟨(R Z2055 u48 48),(R (R Z5044 u15 15) u79 79),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2788 117),(R Z5648 u96 96),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3808,Z6983,(R Z519 u15 15)⟩,⟨Z1470,Z4546,Z1470,Z1470⟩,⟨Z2222,Z5186,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z5780,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z916,(R (R Z4112 u15 15) u79 79),Z7245,Z916⟩,⟨Z1680,Z4704,Z1680,Z1680⟩,⟨(R u112 Z2388 112),Z5359,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u64 Z3173 64),Z6046,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,Z6477,(R u65 Z26 65)⟩,⟨Z1184,Z4297,Z7663,Z1184⟩,⟨Z1929,(R (R (R Z4981 u15 15) u79 79) u96 96),Z1929,Z1929⟩,⟨Z2689,Z5564,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z262 78),Z3708,(R Z6762 u116 116),(R u78 Z262 78)⟩,⟨Z1358,(R Z4457 u96 96),Z7819,Z1358⟩,⟨(R u121 Z2115 121),(R Z5071 u87 87),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2843 117),Z5683,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3874,Z7056,(R u78 Z631 78)⟩,⟨Z1507,Z4576,Z1507,Z1507⟩,⟨Z2266,(R (R Z5243 u87 87) u96 96),Z2266,Z2266⟩,⟨Z2999,Z5815,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z973 4),(R Z4140 u96 96),Z7337,(R u4 Z973 4)⟩,⟨Z1737,Z4731,Z1737,Z1737⟩,⟨(R u112 Z2429 112),Z5382,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3261 u128 128),Z6122,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,Z6538,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z4352,Z7699,(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z1972,(R (R Z4999 u15 15) u79 79),Z1972,Z1972⟩,⟨(R u117 Z2737 117),(R Z5596 u96 96),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3735,Z6833,(R u4 Z353 4)⟩,⟨Z1386,Z4481,Z1386,Z1386⟩,⟨Z2159,Z5105,Z2159,Z2159⟩,⟨(R (R Z2910 u116 116) u128 128),Z5707,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z3910,Z7123,(R u80 (R u78 Z690 78) 80)⟩,⟨(R u78 Z1545 78),Z4612,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2308,(R Z5289 u87 87),Z2308,Z2308⟩,⟨(R u121 Z3037 121),Z5859,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z1023,Z4182,Z7505,Z1023⟩,⟨Z1787,(R (R (R Z4921 u15 15) u79 79) u87 87),Z1787,Z1787⟩,⟨(R u112 (R u80 Z2498 80) 112),Z5417,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3321,Z6202,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3603,Z6590,(R u4 Z153 4)⟩,⟨Z1288,Z4405,Z7727,Z1288⟩,⟨Z2009,(R (R Z5019 u15 15) u79 79),Z2009,Z2009⟩,⟨(R u53 Z2756 53),(R Z5623 u96 96),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3783,Z6878,Z440⟩,⟨Z1419,Z4510,Z1419,Z1419⟩,⟨Z2185,Z5135,Z2185,Z2185⟩,⟨(R u121 Z2934 121),Z5743,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z879,(R (R (R Z4069 u15 15) u79 79) u96 96),Z7159,Z879⟩,⟨(R (R Z1601 u87 87) u96 96),Z4676,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2365,Z5332,Z2365,Z2365⟩,⟨(R (R Z3100 u116 116) u128 128),Z5966,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z1088,(R Z4221 u87 87),Z7542,Z1088⟩,⟨(R u4 Z1825 4),(R (R Z4940 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2583,Z5486,Z2583,Z2583⟩,⟨Z3376,(R Z6286 u116 116),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z6426,(R u1 Z13 1)⟩,⟨Z1125,Z4265,(R Z7621 u116 116),Z1125⟩,⟨(R u53 Z1891 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2660 u116 116),Z5536,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3675,(R Z6682 u116 116),(R u65 Z212 65)⟩,⟨Z1330,(R Z4437 u96 96),Z7763,Z1330⟩,⟨(R u112 Z2064 112),(R (R Z5048 u15 15) u79 79),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u53 Z2808 53),(R Z5652 u96 96),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3830,Z6996,(R Z545 u79 79)⟩,⟨Z1475,Z4552,Z1475,Z1475⟩,⟨Z2230,Z5192,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z5784,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z935,(R (R Z4117 u15 15) u79 79),Z7253,Z935⟩,⟨(R u65 Z1698 65),Z4716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2392 78),Z5367,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R Z3206 u128 128),Z6066,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,Z6494,(R u65 Z30 65)⟩,⟨Z1195,Z4302,Z7674,Z1195⟩,⟨Z1939,(R (R (R Z4986 u15 15) u79 79) u96 96),Z1939,Z1939⟩,⟨(R u53 Z2722 53),Z5576,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3715,Z6802,Z281⟩,⟨Z1367,(R Z4464 u96 96),(R Z7835 u116 116),Z1367⟩,⟨(R u121 Z2123 121),Z5076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2865,Z5694,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z635 78),Z3878,Z7095,(R u78 Z635 78)⟩,⟨Z1515,Z4584,Z1515,Z1515⟩,⟨Z2271,(R Z5256 u87 87),Z2271,Z2271⟩,⟨(R u57 Z3003 57),Z5827,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z982 4),Z4149,Z7349,(R u4 Z982 4)⟩,⟨Z1746,(R (R Z4907 u15 15) u79 79),Z1746,Z1746⟩,⟨(R u112 Z2435 112),Z5396,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u64 Z3268 64),Z6138,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,Z6545,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),Z4364,Z7707,(R u57 Z1242 57)⟩,⟨Z1976,(R (R Z5003 u15 15) u79 79),Z1976,Z1976⟩,⟨(R u117 Z2741 117),(R Z5607 u96 96),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3741,Z6844,(R u1 Z396 1)⟩,⟨Z1390,Z4490,Z1390,Z1390⟩,⟨Z2164,Z5113,Z2164,Z2164⟩,⟨(R u57 Z2919 57),Z5714,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u80 (R u78 Z694 78) 80),Z3938,Z7129,(R u80 (R u78 Z694 78) 80)⟩,⟨Z1554,Z4619,Z1554,Z1554⟩,⟨Z2320,(R Z5308 u87 87),Z2320,Z2320⟩,⟨(R u121 Z3041 121),Z5864,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u53 Z1033 53),Z4187,(R Z7510 u116 116),(R u53 Z1033 53)⟩,⟨Z1793,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1793,Z1793⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5433 u96 96),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z6218,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,Z6610,(R u4 Z158 4)⟩,⟨Z1296,Z4410,Z7736,Z1296⟩,⟨Z2024,(R (R Z5025 u15 15) u79 79),Z2024,Z2024⟩,⟨(R u53 Z2760 53),(R Z5628 u96 96),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3789,Z6905,(R Z462 u14 14)⟩,⟨Z1429,Z4514,Z1429,Z1429⟩,⟨Z2189,Z5145,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z5752,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z888,(R (R Z4080 u15 15) u79 79),(R Z7168 u116 116),Z888⟩,⟨(R (R Z1605 u79 79) u87 87),Z4681,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 Z2375 112),(R Z5340 u96 96),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R (R Z3104 u116 116) u128 128),Z5986,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z1098,(R Z4232 u87 87),(R Z7562 u116 116),Z1098⟩,⟨(R u4 Z1833 4),(R (R Z4944 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2607 u116 116),Z5505,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3385,Z6361,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3483,Z6453,(R u1 Z17 1)⟩,⟨Z1134,Z4274,Z7635,Z1134⟩,⟨(R u117 Z1907 117),(R (R Z4973 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,Z5547,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3683,Z6719,(R u65 Z219 65)⟩,⟨Z1338,(R Z4446 u96 96),Z7783,Z1338⟩,⟨(R Z2079 u72 72),(R (R Z5053 u15 15) u79 79),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u53 Z2818 53),Z5666,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,Z7018,(R u4 Z560 4)⟩,⟨Z1497,Z4557,Z1497,Z1497⟩,⟨Z2237,(R Z5204 u87 87),Z2237,Z2237⟩,⟨(R u121 Z2975 121),Z5788,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z942,(R Z4122 u87 87),Z7279,Z942⟩,⟨Z1718,Z4720,Z1718,Z1718⟩,⟨Z2412,Z5371,Z2412,Z2412⟩,⟨Z3211,Z6082,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,Z6510,(R u65 Z34 65)⟩,⟨Z1202,(R Z4318 u96 96),(R Z7683 u116 116),Z1202⟩,⟨Z1949,(R (R (R Z4990 u15 15) u79 79) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2726 53),Z5585,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R (R Z328 u72 72) u79 79) u87 87),Z3721,(R Z6816 u116 116),(R (R (R Z328 u72 72) u79 79) u87 87)⟩,⟨Z1373,Z4469,Z7843,Z1373⟩,⟨Z2131,Z5082,Z2131,Z2131⟩,⟨(R u64 Z2879 64),Z5699,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z3883,Z7107,(R u80 (R u78 Z681 78) 80)⟩,⟨Z1531,Z4588,Z1531,Z1531⟩,⟨(R u112 Z2280 112),(R Z5263 u87 87),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3013 57),Z5834,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z989 4),Z4165,Z7489,(R u4 Z989 4)⟩,⟨Z1755,(R (R Z4911 u15 15) u79 79),Z1755,Z1755⟩,⟨(R Z2453 u79 79),Z5407,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u64 Z3275 64),Z6154,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,Z6553,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1268 121),(R Z4370 u96 96),Z7713,(R u121 Z1268 121)⟩,⟨Z1985,(R (R Z5009 u15 15) u79 79),Z1985,Z1985⟩,⟨(R u117 Z2745 117),(R Z5612 u96 96),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3756,Z6857,(R u65 Z421 65)⟩,⟨Z1394,Z4497,Z1394,Z1394⟩,⟨Z2173,(R Z5119 u96 96),Z2173,Z2173⟩,⟨(R u57 Z2926 57),Z5722,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4049 u15 15) u79 79),Z7133,(R u1 Z814 1)⟩,⟨Z1560,Z4633,Z1560,Z1560⟩,⟨Z2344,Z5317,Z2344,Z2344⟩,⟨Z3062,Z5868,Z3062,Z3062⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4200 u87 87),(R Z7520 u116 116),(R u117 Z1056 117)⟩,⟨Z1808,(R (R (R Z4931 u15 15) u79 79) u87 87),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5441 u96 96),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,Z6238,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,Z6630,(R u68 Z166 68)⟩,⟨Z1305,Z4418,Z7744,Z1305⟩,⟨Z2028,(R (R Z5030 u15 15) u79 79),Z2028,Z2028⟩,⟨(R u117 Z2780 117),(R Z5638 u96 96),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3795,(R Z6957 u116 116),(R u78 Z472 78)⟩,⟨(R Z1444 u76 76),Z4521,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨Z2196,Z5154,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z5758,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z901,(R (R Z4098 u15 15) u79 79),Z7232,Z901⟩,⟨(R u64 Z1613 64),Z4688,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2380,(R Z5346 u96 96),Z2380,Z2380⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6002,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z1103,(R Z4242 u87 87),Z7574,Z1103⟩,⟨(R u4 Z1838 4),(R (R Z4949 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,(R Z5509 u96 96),Z2611,Z2611⟩,⟨Z3413,Z6374,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6463,(R u65 Z22 65)⟩,⟨Z1146,Z4282,(R Z7641 u116 116),Z1146⟩,⟨(R u117 Z1914 117),(R (R Z4977 u15 15) u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,Z5558,Z2677,Z2677⟩⟩,⟨⟨(R Z249 u14 14),Z3691,Z6742,(R Z249 u14 14)⟩,⟨Z1346,(R Z4453 u96 96),Z7805,Z1346⟩,⟨(R u57 Z2095 57),(R Z5057 u87 87),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2822 53),Z5670,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z618,Z3861,Z7041,Z618⟩,⟨Z1501,Z4570,Z1501,Z1501⟩,⟨Z2241,(R (R Z5235 u87 87) u96 96),Z2241,Z2241⟩,⟨(R u121 Z2979 121),Z5794,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z967,Z4134,Z7287,Z967⟩,⟨Z1729,Z4726,Z1729,Z1729⟩,⟨(R (R Z2423 u15 15) u48 48),Z5378,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3256,Z6102,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R Z6528 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1221,Z4328,Z7693,Z1221⟩,⟨Z1963,(R (R Z4994 u15 15) u79 79),Z1963,Z1963⟩,⟨(R u53 Z2731 53),(R Z5592 u96 96),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3729,Z6825,(R u4 Z340 4)⟩,⟨Z1377,Z4474,Z1377,Z1377⟩,⟨Z2151,Z5087,Z2151,Z2151⟩,⟨(R (R Z2906 u116 116) u128 128),Z5703,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z3890,Z7114,(R u78 Z686 78)⟩,⟨Z1535,Z4604,Z1535,Z1535⟩,⟨Z2295,(R Z5276 u87 87),Z2295,Z2295⟩,⟨(R u121 Z3027 121),Z5853,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z1004 68),Z4174,(R Z7499 u116 116),(R u68 Z1004 68)⟩,⟨Z1763,(R (R Z4917 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u112 (R u80 Z2489 80) 112),Z5412,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6186,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3595,(R Z6562 u116 116),(R u4 Z149 4)⟩,⟨(R u121 Z1276 121),Z4382,Z7720,(R u121 Z1276 121)⟩,⟨Z2003,(R (R Z5013 u15 15) u79 79),Z2003,Z2003⟩,⟨(R u117 Z2752 117),(R Z5616 u96 96),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3776,Z6869,(R u65 Z428 65)⟩,⟨Z1406,Z4504,Z1406,Z1406⟩,⟨Z2179,(R Z5125 u96 96),Z2179,Z2179⟩,⟨(R u121 Z2930 121),Z5730,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4057 u15 15) u79 79),(R Z7143 u116 116),(R u65 Z849 65)⟩,⟨Z1568,Z4644,Z1568,Z1568⟩,⟨Z2348,(R Z5327 u96 96),Z2348,Z2348⟩,⟨Z3072,Z5914,Z3072,Z3072⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4208 u87 87),Z7535,(R u117 Z1069 117)⟩,⟨Z1816,(R (R (R Z4936 u15 15) u79 79) u87 87),Z1816,Z1816⟩,⟨Z2573,Z5470,Z2573,Z2573⟩,⟨Z3359,Z6266,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3642,(R Z6646 u116 116),Z175⟩,⟨Z1313,(R Z4422 u96 96),Z7751,Z1313⟩,⟨Z2034,(R (R Z5034 u15 15) u79 79),Z2034,Z2034⟩,⟨(R u117 Z2784 117),(R Z5643 u96 96),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3801,Z6976,Z493⟩,⟨Z1450,Z4532,Z1450,Z1450⟩,⟨Z2210,Z5169,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z5775,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z911,(R (R Z4106 u15 15) u79 79),Z7241,Z911⟩,⟨(R u64 Z1621 64),Z4694,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u78 Z2384 78),(R Z5351 u96 96),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6018,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z1114,(R Z4250 u87 87),Z7582,Z1114⟩,⟨(R u68 Z1857 68),(R (R (R Z4953 u15 15) u79 79) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2621,(R Z5518 u96 96),Z2621,Z2621⟩,⟨Z3420,(R Z6394 u116 116),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z6414,(R u1 Z8 1)⟩,⟨Z1121,(R Z4262 u96 96),Z7599,Z1121⟩,⟨(R u53 Z1874 53),(R (R Z4964 u15 15) u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2637,Z5529,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z187 1),Z3651,(R Z6666 u116 116),(R u1 Z187 1)⟩,⟨Z1326,(R Z4430 u96 96),Z7759,Z1326⟩,⟨(R Z2056 u48 48),(R (R Z5045 u15 15) u79 79),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2789 117),(R Z5649 u96 96),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z3809,Z6985,(R (R Z540 u76 76) u79 79)⟩,⟨Z1471,Z4548,Z1471,Z1471⟩,⟨Z2224,Z5188,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z5781,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z917,(R (R Z4113 u15 15) u79 79),(R Z7246 u116 116),Z917⟩,⟨(R u65 Z1689 65),Z4706,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5360,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u64 Z3174 64),Z6054,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,Z6478,(R u65 Z27 65)⟩,⟨Z1186,Z4298,(R Z7665 u116 116),Z1186⟩,⟨Z1933,(R (R (R Z4982 u15 15) u79 79) u96 96),Z1933,Z1933⟩,⟨Z2690,Z5565,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z263 78),Z3710,Z6773,(R u78 Z263 78)⟩,⟨Z1359,(R Z4458 u96 96),(R Z7821 u116 116),Z1359⟩,⟨(R u121 Z2117 121),(R Z5072 u87 87),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2844 117),Z5684,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3875,(R Z7066 u116 116),(R u78 Z632 78)⟩,⟨Z1509,Z4577,Z1509,Z1509⟩,⟨(R Z2267 u48 48),(R (R Z5245 u87 87) u96 96),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3000 57),Z5816,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4141,Z7339,(R u4 Z976 4)⟩,⟨Z1741,Z4732,Z1741,Z1741⟩,⟨(R u112 Z2430 112),Z5389,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3263,Z6126,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,Z6541,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1234 u72 72) u96 96),Z4354,Z7701,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1973,(R (R Z5000 u15 15) u79 79),Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R Z5597 u96 96),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z3737,Z6835,Z387⟩,⟨Z1387,Z4482,Z1387,Z1387⟩,⟨Z2160,Z5106,Z2160,Z2160⟩,⟨(R (R Z2911 u116 116) u128 128),Z5711,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z3922 u96 96),Z7124,(R u80 (R u78 Z691 78) 80)⟩,⟨(R u78 Z1546 78),Z4616,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2316,(R Z5290 u87 87),Z2316,Z2316⟩,⟨(R u121 Z3038 121),Z5860,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u53 Z1027 53),Z4184,Z7506,(R u53 Z1027 53)⟩,⟨Z1788,(R (R (R Z4922 u15 15) u79 79) u87 87),Z1788,Z1788⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z5418 u96 96),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3323,Z6206,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R Z6594 u116 116),(R u4 Z154 4)⟩,⟨Z1291,Z4406,(R Z7728 u116 116),Z1291⟩,⟨Z2010,(R (R Z5020 u15 15) u79 79),Z2010,Z2010⟩,⟨(R u53 Z2757 53),(R Z5624 u96 96),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z450,Z3784,Z6889,Z450⟩,⟨Z1420,Z4511,Z1420,Z1420⟩,⟨Z2186,Z5137,Z2186,Z2186⟩,⟨(R u121 Z2935 121),Z5745,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z882,(R (R (R Z4070 u15 15) u79 79) u96 96),(R Z7161 u116 116),Z882⟩,⟨(R (R Z1602 u79 79) u96 96),Z4677,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z5334,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3101 u128 128),Z5974,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1090,(R Z4222 u87 87),Z7553,Z1090⟩,⟨(R u4 Z1827 4),(R (R Z4941 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z5487,Z2585,Z2585⟩,⟨Z3380,Z6350,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,Z6430,(R u1 Z14 1)⟩,⟨Z1126,Z4266,(R Z7625 u116 116),Z1126⟩,⟨(R u117 Z1900 117),(R (R Z4968 u15 15) u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u116 116),Z5538,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3677,Z6690,(R u65 Z213 65)⟩,⟨Z1335,(R Z4438 u96 96),(R Z7764 u116 116),Z1335⟩,⟨(R u112 Z2067 112),(R (R Z5049 u15 15) u79 79),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2809 53),Z5660,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3833,Z6997,(R u4 Z548 4)⟩,⟨Z1476,Z4553,Z1476,Z1476⟩,⟨Z2233,(R (R Z5195 u87 87) u96 96),Z2233,Z2233⟩,⟨(R u57 Z2956 57),Z5785,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z938,(R (R Z4118 u15 15) u79 79),Z7254,Z938⟩,⟨(R u65 Z1700 65),Z4717,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2393 78),Z5368,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R Z3207 u128 128),Z6070,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z6497,(R u65 Z31 65)⟩,⟨Z1196,Z4308,Z7675,Z1196⟩,⟨Z1942,(R (R (R Z4987 u15 15) u79 79) u96 96),Z1942,Z1942⟩,⟨(R u53 Z2723 53),Z5582,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3716,Z6803,(R Z302 u15 15)⟩,⟨Z1368,(R Z4466 u96 96),Z7837,Z1368⟩,⟨(R u121 Z2125 121),Z5077,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2876 64),Z5695,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z651 u79 79),Z3880,Z7097,(R Z651 u79 79)⟩,⟨Z1518,Z4585,Z1518,Z1518⟩,⟨(R u112 Z2274 112),(R Z5257 u87 87),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3010 57),Z5830,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4150,(R Z7351 u116 116),(R u4 Z984 4)⟩,⟨Z1749,(R (R (R Z4908 u15 15) u79 79) u96 96),Z1749,Z1749⟩,⟨Z2439,Z5403,Z2439,Z2439⟩,⟨(R u64 Z3269 64),Z6142,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,Z6546,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1244 57),Z4366,Z7708,(R u57 Z1244 57)⟩,⟨Z1977,(R (R Z5004 u15 15) u79 79),Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z5608 u96 96),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3749,Z6845,(R u1 Z398 1)⟩,⟨Z1391,Z4492,Z1391,Z1391⟩,⟨Z2166,Z5114,Z2166,Z2166⟩,⟨(R u57 Z2920 57),Z5719,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z695 78),Z3942,Z7130,(R u78 Z695 78)⟩,⟨Z1555,Z4620,Z1555,Z1555⟩,⟨Z2321,(R Z5309 u87 87),Z2321,Z2321⟩,⟨Z3052,Z5865,Z3052,Z3052⟩⟩,⟨⟨(R u53 Z1038 53),Z4188,Z7512,(R u53 Z1038 53)⟩,⟨Z1796,(R (R (R Z4926 u15 15) u79 79) u87 87),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5435 u96 96),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,Z6220,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3621,Z6614,(R u68 Z159 68)⟩,⟨Z1299,Z4414,Z7738,Z1299⟩,⟨Z2025,(R (R Z5026 u15 15) u79 79),Z2025,Z2025⟩,⟨(R u53 Z2761 53),(R Z5629 u96 96),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z3792,Z6913,Z464⟩,⟨Z1435,Z4516,Z1435,Z1435⟩,⟨Z2190,Z5146,Z2190,Z2190⟩,⟨(R u121 Z2939 121),Z5753,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z890,(R (R Z4088 u15 15) u79 79),(R Z7186 u116 116),Z890⟩,⟨Z1608,Z4682,Z1608,Z1608⟩,⟨(R u112 Z2376 112),(R Z5341 u96 96),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3105,Z5989,Z3105,Z3105⟩⟩,⟨⟨Z1100,(R Z4237 u87 87),Z7567,Z1100⟩,⟨(R u4 Z1834 4),(R (R Z4946 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2608 u116 116),Z5506,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3386,Z6362,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6454,(R u1 Z18 1)⟩,⟨Z1135,Z4276,Z7637,Z1135⟩,⟨(R u117 Z1909 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2668,Z5548,Z2668,Z2668⟩⟩,⟨⟨Z225,Z3684,Z6736,Z225⟩,⟨Z1339,(R Z4448 u96 96),Z7787,Z1339⟩,⟨Z2083,(R (R Z5054 u15 15) u79 79),Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z5667,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3840,Z7023,(R u4 Z561 4)⟩,⟨Z1498,Z4565,Z1498,Z1498⟩,⟨Z2238,(R (R Z5209 u87 87) u96 96),Z2238,Z2238⟩,⟨(R u121 Z2976 121),Z5791,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z952,(R Z4124 u87 87),(R Z7281 u116 116),Z952⟩,⟨Z1720,Z4722,Z1720,Z1720⟩,⟨Z2413,Z5374,Z2413,Z2413⟩,⟨(R u64 Z3221 64),Z6086,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,Z6514,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1205,(R Z4320 u96 96),(R Z7685 u116 116),Z1205⟩,⟨Z1951,(R (R Z4991 u15 15) u79 79),Z1951,Z1951⟩,⟨(R u53 Z2727 53),Z5586,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z329 u72 72) u79 79),Z3725,Z6821,(R (R Z329 u72 72) u79 79)⟩,⟨Z1374,Z4470,(R Z7844 u116 116),Z1374⟩,⟨Z2136,Z5083,Z2136,Z2136⟩,⟨Z2882,Z5700,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z3884,Z7111,(R u80 (R u78 Z682 78) 80)⟩,⟨(R u78 Z1532 78),Z4589,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2282,(R Z5264 u87 87),Z2282,Z2282⟩,⟨(R u57 Z3014 57),Z5835,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4166,Z7490,(R u4 Z990 4)⟩,⟨Z1760,(R (R Z4912 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5408,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨(R u64 Z3277 64),(R Z6162 u116 116),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3591,Z6554,(R u4 Z145 4)⟩,⟨(R u121 Z1270 121),(R Z4372 u96 96),Z7714,(R u121 Z1270 121)⟩,⟨Z1986,(R (R Z5010 u15 15) u79 79),Z1986,Z1986⟩,⟨(R u117 Z2747 117),(R Z5613 u96 96),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3757,Z6859,(R u65 Z422 65)⟩,⟨Z1395,Z4498,Z1395,Z1395⟩,⟨Z2176,(R Z5122 u96 96),Z2176,Z2176⟩,⟨(R u57 Z2927 57),Z5723,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z833,(R (R Z4052 u15 15) u79 79),Z7134,Z833⟩,⟨Z1562,Z4634,Z1562,Z1562⟩,⟨Z2345,Z5319,Z2345,Z2345⟩,⟨(R u64 Z3069 64),Z5869,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4202 u87 87) u96 96),Z7526,(R u117 Z1058 117)⟩,⟨Z1813,(R (R (R Z4933 u15 15) u79 79) u87 87),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5442 u96 96),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,Z6253,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,Z6634,(R u68 Z167 68)⟩,⟨Z1309,Z4419,Z7745,Z1309⟩,⟨Z2029,(R (R Z5031 u15 15) u79 79),Z2029,Z2029⟩,⟨(R u117 Z2781 117),(R Z5639 u96 96),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3797,Z6962,(R u78 Z473 78)⟩,⟨(R (R Z1445 u76 76) u96 96),Z4522,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2198,Z5156,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z5759,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z903,(R (R Z4101 u15 15) u79 79),Z7233,Z903⟩,⟨(R u64 Z1615 64),Z4689,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u78 Z2381 78),(R Z5347 u96 96),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6006,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z1104,(R Z4244 u87 87),(R Z7576 u116 116),Z1104⟩,⟨(R u68 Z1848 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,(R Z5511 u96 96),Z2613,Z2613⟩,⟨Z3415,Z6378,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6466,(R u65 Z23 65)⟩,⟨Z1147,Z4284,Z7649,Z1147⟩,⟨(R u117 Z1917 117),(R (R Z4978 u15 15) u79 79),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z5560,Z2678,Z2678⟩⟩,⟨⟨(R Z250 u14 14),Z3692,Z6744,(R Z250 u14 14)⟩,⟨Z1347,(R Z4454 u96 96),(R Z7806 u116 116),Z1347⟩,⟨(R u57 Z2100 57),(R (R Z5060 u87 87) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z5671,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z619,Z3866,Z7043,Z619⟩,⟨Z1502,Z4572,Z1502,Z1502⟩,⟨Z2242,(R (R Z5237 u87 87) u96 96),Z2242,Z2242⟩,⟨(R u121 Z2980 121),Z5795,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z968 u87 87),Z4136,(R Z7288 u116 116),(R Z968 u87 87)⟩,⟨Z1734,Z4727,Z1734,Z1734⟩,⟨(R (R Z2425 u15 15) u48 48),Z5379,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R Z3258 u128 128),Z6106,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,Z6533,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z4330,Z7694,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z1968,(R (R Z4996 u15 15) u79 79),Z1968,Z1968⟩,⟨(R u53 Z2732 53),(R Z5593 u96 96),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3730,Z6826,(R u4 Z341 4)⟩,⟨Z1379,Z4477,Z1379,Z1379⟩,⟨Z2154,(R Z5102 u96 96),Z2154,Z2154⟩,⟨(R (R Z2907 u116 116) u128 128),Z5704,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z3892,Z7115,(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),Z4605,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2296,(R Z5277 u87 87),Z2296,Z2296⟩,⟨(R u121 Z3028 121),Z5855,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z1008 68),Z4176,Z7501,(R u68 Z1008 68)⟩,⟨Z1764,(R (R Z4918 u15 15) u79 79),Z1764,Z1764⟩,⟨(R u112 Z2491 112),Z5414,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u64 (R Z3289 u48 48) 64),Z6193,(R u64 (R Z3289 u48 48) 64),(R u64 (R Z3289 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3596,(R Z6564 u116 116),(R u4 Z150 4)⟩,⟨(R u121 Z1277 121),Z4385,(R Z7721 u116 116),(R u121 Z1277 121)⟩,⟨Z2004,(R (R Z5015 u15 15) u79 79),Z2004,Z2004⟩,⟨Z2753,(R Z5617 u96 96),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3778,Z6871,(R u65 Z430 65)⟩,⟨Z1407,Z4506,Z1407,Z1407⟩,⟨Z2182,(R Z5126 u96 96),Z2182,Z2182⟩,⟨(R u121 Z2931 121),Z5740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z859,(R (R Z4058 u15 15) u79 79),Z7146,Z859⟩,⟨Z1571,Z4645,Z1571,Z1571⟩,⟨Z2353,Z5328,Z2353,Z2353⟩,⟨Z3088,Z5954,Z3088,Z3088⟩⟩,⟨⟨(R Z1070 u87 87),(R Z4212 u87 87),(R Z7537 u116 116),(R Z1070 u87 87)⟩,⟨Z1817,(R (R Z4937 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2576,Z5472,Z2576,Z2576⟩,⟨Z3372,Z6270,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3644,Z6654,(R u1 Z176 1)⟩,⟨Z1315,(R Z4424 u96 96),Z7754,Z1315⟩,⟨Z2042,(R (R Z5035 u15 15) u79 79),Z2042,Z2042⟩,⟨(R u117 Z2785 117),(R Z5644 u96 96),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3803,Z6977,(R Z514 u15 15)⟩,⟨Z1455,Z4536,Z1455,Z1455⟩,⟨Z2215,Z5171,Z2215,Z2215⟩,⟨(R u57 Z2948 57),Z5776,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z913,(R (R Z4108 u15 15) u79 79),Z7242,Z913⟩,⟨(R u64 Z1624 64),Z4696,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2385 112),Z5352,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6022 u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z1115,(R Z4252 u87 87),(R Z7586 u116 116),Z1115⟩,⟨(R u68 Z1859 68),(R (R Z4954 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2622,(R Z5519 u96 96),Z2622,Z2622⟩,⟨Z3422,Z6402,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32816 ok32816)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s21116 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954870333990141982) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 954846691940007960) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015844126878) (lf 8559928836122088685576) (lf 105015844126878) (lf 105015844126878)) (lf 1941613)) (node (node (lf 110511187435657) (lf 13087244352) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189349415) (lf 86869875294238) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 8560036925811680657422) (lf 130305886871693) (lf 130305886871693)) (lf 8523849851)) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 900814491930394668) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8781695121958818873412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522869)) (node (node (lf 221197) (lf 6420178589958019465240) (lf 221197) (lf 221197)) (node (lf 35737953558553) (lf 954865381221597242) (lf 35737953558553) (lf 35737953558553)) (lf 106994141370981130044981282) (lf 3178869))) (node (node (node (lf 1597587) (lf 107213658980392) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 7379472335485979164702) (lf 128104984289445) (lf 128104984289445)) (node (lf 7822338331541218279556) (lf 8781415865796572561416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1076488969238724782)) (node (node (lf 11476885643) (lf 112163273293900) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 7822230227550390878248) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 792714902036152340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3195139)) (node (node (lf 10403094675) (lf 810727102059282448) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 837765196658720814) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2023623) (lf 3178821)) (node (node (lf 204817) (lf 6862963498122637312024) (lf 204817) (lf 204817)) (node (lf 94300641436780481642561560) (lf 112158508154944) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 7315726437) (lf 3441021))) (node (node (node (lf 11074117765) (lf 107214061666350) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 6863008537417445982238) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259970569) (lf 8707908112678497615880) (lf 57729259970569) (lf 57729259970569)) (lf 111830139851395719213236274)) (node (node (lf 918828891447050372) (lf 13087260796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904783) (lf 7822338313941447966760) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 8560172045895129923620) (lf 14027448521) (lf 14027448521)) (lf 3490077)) (node (node (lf 954846693886673028) (lf 7822257235954015617040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16443154611) (lf 837768495059386420) (lf 16443154611) (lf 16443154611)) (lf 1007709) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 7822230218754297856024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12550840493) (lf 109959485259848) (lf 12550840493) (lf 12550840493)) (lf 15369543845) (lf 89619861864464))) (node (node (node (lf 1122313) (lf 954870335869190202) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 86869740617758) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 7674611223571009454092) (lf 13893214411) (lf 13893214411)) (lf 134706416484532)) (node (node (lf 113810124972175) (lf 6346391609265000529936) (lf 113810124972175) (lf 113810124972175)) (node (lf 91880723694654925561987088) (lf 7527082324569524437036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 942163) (lf 792726996664057898) (lf 942163) (lf 942163)) (lf 3244331)) (node (node (lf 1677893641) (lf 7822338300747308433424) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 954862085371232308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 761933) (lf 3318163)) (node (node (lf 1368103) (lf 954846689523925016) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 116556689277012) (lf 69823350956063) (lf 69823350956063)) (lf 13282196222757367775272) (lf 927848735823216664)))) (node (node (node (node (lf 1106053) (lf 89620801880094) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 83571340410904) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592305) (lf 6125057697579801018376) (lf 4362592305) (lf 4362592305)) (lf 13429788191944845590604)) (node (node (lf 7379454313395251101828) (lf 109964249989192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 6715389554328785485864) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 7674728318260832927758) (lf 130306960629901) (lf 130306960629901)) (lf 14020088513050675347548)) (node (node (lf 79724190736521) (lf 774698308798349328) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225878437907) (lf 927836089560449068) (lf 63225878437907) (lf 63225878437907)) (node (lf 729111) (lf 8781713156148537688168) (lf 729111) (lf 729111)) (lf 3211577)) (node (node (lf 1302559) (lf 711652312329994264) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 7822338323837052616762) (lf 66524279136281) (lf 66524279136281)) (lf 1876163) (lf 3375481))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957384) (lf 774706005782396958) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1630279) (lf 936823494652919816) (lf 1630279) (lf 1630279)) (lf 16040927409)) (node (node (lf 5167521805) (lf 113260637421646) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155307) (lf 819747499211669544) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656526) (lf 7674593222366639472676) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3350935)) (node (node (lf 1220629) (lf 7822230214356251344912) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 95665565204526) (lf 31339638579221) (lf 31339638579221)) (lf 1777753) (lf 3342661)) (node (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 11585104751532957843482) (lf 113258019799104) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7852630117) (lf 3383707))) (node (node (node (lf 13221798021) (lf 107214598045750) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 819742001921966110) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 6124958620587021942796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727597867123)) (node (node (lf 43432789811215) (lf 6641512492847125954576) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 954855488033030184) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 8781695104366632828964) (lf 14027448465) (lf 14027448465)) (lf 3277089)) (node (node (lf 1237015) (lf 900799095143661584) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 98964100087860) (lf 16443154597) (lf 16443154597)) (lf 104576584825608356753915930) (lf 3473749)) (node (node (lf 95119098552453) (lf 7822239225953552613400) (lf 95119098552453) (lf 95119098552453)) (node (lf 1523884) (lf 954875279510765644) (lf 1523884) (lf 1523884)) (lf 15638257831) (lf 954852740864573456))) (node (node (node (lf 40134926016521) (lf 107214866989114) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234469) (lf 900806795214782494) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 8707800028486463782924) (lf 1679437) (lf 1679437)) (lf 8121147507)) (node (node (lf 96217938911367) (lf 711647910256951312) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132547092496) (lf 837764097012875308) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728659) (lf 8560226092389193351210) (lf 1728659) (lf 1728659)) (lf 3457327)) (node (node (lf 972861642219094152) (lf 7822347307946563190800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 837769594705231926) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3342691)) (node (node (lf 88859811084653856798556166) (lf 7822320290746845429784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 950363985986175012) (lf 69823216705567) (lf 69823216705567)) (lf 128108474212521) (lf 89620399226904)))) (node (node (node (node (lf 1597573) (lf 86869874860062) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8781388844198808289288) (lf 1614019) (lf 1614019)) (lf 1067481769849749676)) (node (node (lf 2885787659) (lf 927853686511222860) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743847) (lf 7600833269868454576168) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132620) (lf 8707800029585975410702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711436585663037532)) (node (node (lf 792713258540826760) (lf 6715398548333900709904) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031319405306755432466) (lf 810743594733699118) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 581655) (lf 3506491)) (node (node (lf 104464276209814) (lf 756688304577249304) (lf 104464276209814) (lf 104464276209814)) (node (lf 66524279119913) (lf 918844280247222336) (lf 66524279119913) (lf 66524279119913)) (lf 1892547) (lf 3473785))) (node (node (node (lf 4630618117) (lf 107214061174830) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 783713204634501150) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512007) (lf 8560145008904202862600) (lf 13490512007) (lf 13490512007)) (lf 1941713)) (node (node (lf 112709673787531) (lf 116559172304980) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524477583) (lf 918826688061112360) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 8781415881189735350308) (lf 44535523155985) (lf 44535523155985)) (lf 3293455)) (node (node (lf 5704687637) (lf 819734301314039824) (lf 5704687637) (lf 5704687637)) (node (lf 64324987412501) (lf 918829989951537198) (lf 64324987412501) (lf 64324987412501)) (lf 8120901705) (lf 3391821)) (node (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 16845889723) (lf 116556688949312) (lf 16845889723) (lf 16845889723)) (lf 7852564517) (lf 3506559))) (node (node (node (lf 2617368583) (lf 100066497888310) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 837756400163045406) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 8707502790911056789516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727597867061)) (node (node (lf 81605370723237347941498886) (lf 7379382255796850196496) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 6641611587432091074604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712333) (lf 855775192826708006) (lf 1712333) (lf 1712333)) (lf 3326245)) (node (node (lf 10671562903) (lf 79172890787856) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930803) (lf 900818889842688052) (lf 34638441930803) (lf 34638441930803)) (lf 1810587) (lf 3408215)) (node (node (lf 125906229502117) (lf 837753097870065688) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244535) (lf 112158642765900) (lf 35738356244535) (lf 35738356244535)) (lf 16577781927) (lf 89619862355984))) (node (node (node (lf 92918464454791) (lf 113262784528448) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686285) (lf 918821193724297246) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710733) (lf 6125057700878335901710) (lf 59928551710733) (lf 59928551710733)) (lf 8523800631)) (node (node (lf 7600842263877932630150) (lf 711647914283483152) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524493969) (lf 954857684640202796) (lf 97318524493969) (lf 97318524493969)) (node (lf 102762089264516544363790356) (lf 9002947953457562779696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326257)) (node (node (lf 118757524668552) (lf 954842293893496848) (lf 118757524668552) (lf 118757524668552)) (node (lf 1107989974220161174) (lf 100063611715638) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14765719760) (lf 3260777)) (node (node (lf 100617059360903) (lf 7822338305145354944536) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216607263) (lf 7674476113383164837896) (lf 69823216607263) (lf 69823216607263)) (lf 7449976939) (lf 878297595452440606)))) (node (node (node (node (lf 1597575) (lf 92363473551400) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 756691607138664478) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 8781397851398063046664) (lf 46734412161093) (lf 46734412161093)) (lf 16040943791)) (node (node (lf 13624254603) (lf 112163273244748) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585067) (lf 774711503340535848) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 8781695092272004923406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 14093884494345342271550)) (node (node (lf 936845489248256136) (lf 783705508053106704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 102816485367955) (lf 819750793988456494) (lf 102816485367955) (lf 102816485367955)) (lf 1777863) (lf 3375425)) (node (node (lf 253977) (lf 756688308335345688) (lf 253977) (lf 253977)) (node (lf 66524279021593) (lf 109959484866624) (lf 66524279021593) (lf 66524279021593)) (lf 1990851) (lf 3219847))) (node (node (node (lf 9463472261) (lf 954870335063883822) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 7822230222052832739358) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 1712305)) (node (node (lf 774698310208405636) (lf 10939760760) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 92367298756648) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513254010252492816) (lf 936838887815708708) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3408153)) (node (node (lf 99516071190661) (lf 819734305340571664) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 95665834098734) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 14564368537) (lf 3408207)) (node (node (lf 1351717) (lf 783709906099617816) (lf 1351717) (lf 1351717)) (node (lf 12550758555) (lf 918844283602698312) (lf 12550758555) (lf 12550758555)) (lf 16443613413) (lf 878285499884830736))) (node (node (node (lf 11208351879) (lf 107214866481210) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 918821190502973470) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 6494001588452941152268) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 112434528969722038816768052)) (node (node (lf 87420906365063) (lf 684626316250775568) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365777) (lf 783720901484331052) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027399313) (lf 8560172046994641551398) (lf 14027399313) (lf 14027399313)) (lf 3260711)) (node (node (lf 12282159251) (lf 7822320286348798918672) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 918833288486420532) (lf 31339772698647) (lf 31339772698647)) (lf 6241820749) (lf 3359067)) (node (node (lf 8412526040113757855906) (lf 837753102030815256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356211759) (lf 113258020143182) (lf 35738356211759) (lf 35738356211759)) (lf 66527500509225) (lf 878301993096364056))) (node (node (node (lf 92918464454789) (lf 116561319460928) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 954849990474891294) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 8560027918612425900046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13872496543863466164280)) (node (node (lf 9346855575561) (lf 7822176171160722800656) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686313) (lf 7527172396562072010796) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 1099009158747635768) (lf 134704470204565) (lf 134704470204565)) (lf 3277107)) (node (node (lf 10671579275) (lf 79173293899792) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 918834387998048310) (lf 31339772813353) (lf 31339772813353)) (lf 827459) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 7822347312344609701912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911243935) (lf 6124958618387998687240) (lf 105015911243935) (lf 105015911243935)) (lf 15906726059) (lf 878304192522305566))))) (node (node (node (node (node (lf 90119) (lf 89620801847326) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 954846692208443416) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015575691422) (lf 8781289765007005958152) (lf 105015575691422) (lf 105015575691422)) (lf 68726792478797)) (node (node (lf 110512261177481) (lf 13087260736) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637904994347) (lf 86869875327006) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306960629957) (lf 7674611224670521081870) (lf 130306960629957) (lf 130306960629957)) (lf 8389615675)) (node (node (lf 5435957263) (lf 774698305040252944) (lf 5435957263) (lf 5435957263)) (node (lf 32439284441139) (lf 918828890037256236) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 8707908152260916215888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359031)) (node (node (lf 1812111373) (lf 711652308303462424) (lf 1812111373) (lf 1812111373)) (node (lf 66524816023607) (lf 102262634971194) (lf 66524816023607) (lf 66524816023607)) (lf 1892581) (lf 3195253))) (node (node (node (lf 7158066364012550996100) (lf 92369916493864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 7822194193255813709854) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412634141899923931268) (lf 7674638242969750470664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958125)) (node (node (lf 13624500363) (lf 954876383787122766) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585039) (lf 810740299956912168) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 1098959680723943444) (lf 131405532684431) (lf 131405532684431)) (lf 3219847)) (node (node (lf 12013707411) (lf 7379508356586416799760) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 900815587818078254) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1630359) (lf 3195205)) (node (node (lf 532505) (lf 774702703086764056) (lf 532505) (lf 532505)) (node (lf 1531963) (lf 112158642372672) (lf 1531963) (lf 1531963)) (lf 7852597349) (lf 3506557))) (node (node (node (lf 13221601413) (lf 107214061682734) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 819741997895434270) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 8781695088973470040072) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515)) (node (node (lf 918828891648401540) (lf 5829855753602429288464) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458746027) (lf 918826691014000680) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 8560226089090658467876) (lf 14027448521) (lf 14027448521)) (lf 3522845)) (node (node (lf 954862087250813074) (lf 837748703581650960) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 837768495193604148) (lf 134702322573477) (lf 134702322573477)) (lf 680011) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 810731503863889944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12483723436) (lf 109959619477576) (lf 12483723436) (lf 12483723436)) (lf 7449944167) (lf 107212047908880))) (node (node (node (lf 40133315338247) (lf 107214866939962) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318390292645) (lf 86869874835486) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 1044912086343680012) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292)) (node (node (lf 113811198713999) (lf 6420178585559972954128) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908654132681343016) (lf 819749694476828716) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 1044928579018096682) (lf 1745107) (lf 1745107)) (lf 3260715)) (node (node (lf 3825410069) (lf 918813496874467344) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841255) (lf 954862085505450036) (lf 105015642841255) (lf 105015642841255)) (lf 1024093) (lf 3514795)) (node (node (lf 30239724216359) (lf 83570937298968) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 8456732792) (lf 34638576148527) (lf 34638576148527)) (lf 13282196222757233557544) (lf 954852741401444376)))) (node (node (node (node (lf 1138821) (lf 86869740642334) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 83571340443672) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362543153) (lf 6493992579054663139336) (lf 4362543153) (lf 4362543153)) (lf 13429720636300764741676)) (node (node (lf 7379454317793767399558) (lf 109962102538312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 6862963506918730334248) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 8560172033800502018062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1711436586065756268)) (node (node (lf 97316511015053) (lf 774698309066784784) (lf 97316511015053) (lf 97316511015053)) (node (lf 92484965266054652776169490) (lf 954857687056285740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 680007) (lf 3277113)) (node (node (lf 4228112399) (lf 711652312464211992) (lf 4228112399) (lf 4228112399)) (node (lf 35737953542185) (lf 918836587021303866) (lf 35737953542185) (lf 35737953542185)) (lf 1876131) (lf 3408249))) (node (node (node (lf 4630585349) (lf 94568939716652) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915941000) (lf 6715398556030482104350) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302198343) (lf 1044909887320424456) (lf 5302198343) (lf 5302198343)) (lf 1958065)) (node (node (lf 42334217707533) (lf 113262784921678) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 819747499614322728) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 765702100364902436) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3547567)) (node (node (lf 3556974613) (lf 810727105817378832) (lf 3556974613) (lf 3556974613)) (node (lf 64325255864371) (lf 95665833639982) (lf 64325255864371) (lf 64325255864371)) (lf 5973385289) (lf 3375433)) (node (node (lf 319523) (lf 774702706844860440) (lf 319523) (lf 319523)) (node (lf 12819325107) (lf 113258154016832) (lf 12819325107) (lf 12819325107)) (lf 7315693637) (lf 3408255))) (node (node (node (lf 1105927) (lf 927848737836482614) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 819742002056183838) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485861384) (lf 6272532573176966791180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528306159701)) (node (node (lf 43433863553039) (lf 6715299469142098378768) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 954855488435683368) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 8781713118765142343716) (lf 14027448465) (lf 14027448465)) (lf 3178789)) (node (node (lf 3691192343) (lf 918813493921579024) (lf 3691192343) (lf 3691192343)) (node (lf 16443154581) (lf 98964368523316) (lf 16443154581) (lf 16443154581)) (lf 1810643) (lf 3490133)) (node (node (lf 125905692598437) (lf 819738703118647320) (lf 125905692598437) (lf 125905692598437)) (node (lf 12483723436) (lf 954875279644983372) (lf 12483723436) (lf 12483723436)) (lf 16577847527) (lf 954870333050617872))) (node (node (node (lf 40134926082057) (lf 109962102112320) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234445) (lf 900806795349000222) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162635) (lf 8781587004781436207116) (lf 59928820162635) (lf 59928820162635)) (lf 8523817079)) (node (node (lf 113810124955783) (lf 7379409277394614468624) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524526761) (lf 900814488306450476) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 8707908131370195288106) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 118757524684948) (lf 927820696129224720) (lf 118757524684948) (lf 118757524684948)) (node (lf 135802505322663) (lf 900819985864589366) (lf 135802505322663) (lf 135802505322663)) (lf 778319) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 900803496411463704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 792724799452741670) (lf 34638307647519) (lf 34638307647519)) (lf 15638012073) (lf 107212585271320)))) (node (node (node (node (lf 1138823) (lf 107212987940894) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 756691603112132638) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 6494001586253917896712) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 2885804043) (lf 954875282128011340) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 7822194198753371848744) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 8781587005880947834894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 14093884496544902529118)) (node (node (lf 936828446616682632) (lf 6862972500923845558288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816619602099) (lf 7822230230848925761582) (lf 102816619602099) (lf 102816619602099)) (lf 974871) (lf 3522875)) (node (node (lf 104464276209806) (lf 7379454317788934766616) (lf 104464276209806) (lf 104464276209806)) (node (lf 66524279119897) (lf 927851479636181056) (lf 66524279119897) (lf 66524279119897)) (lf 1892515) (lf 3506553))) (node (node (node (lf 2483200005) (lf 900827139535339566) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 783713204902936606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 8781505937789120135176) (lf 15503843527) (lf 15503843527)) (lf 1941681)) (node (node (lf 95117487743109) (lf 116561319788628) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221927) (lf 927833887450071080) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523123217) (lf 792723698129174564) (lf 44535523123217) (lf 44535523123217)) (lf 3178773)) (node (node (lf 83418980840614172431630340) (lf 7379517363785671557136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 954858786567913518) (lf 31339638464533) (lf 31339638464533)) (lf 8120901657) (lf 3457357)) (node (node (lf 1368227) (lf 6862972505321892069400) (lf 1368227) (lf 1368227)) (node (lf 12550824107) (lf 8322482240) (lf 12550824107) (lf 12550824107)) (lf 6778560549) (lf 3539327))) (node (node (node (lf 9597689991) (lf 107214598537270) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 837756400431480862) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 8781289767206029213708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66528306045013)) (node (node (lf 87420906365067) (lf 7526956208386795044880) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 6715398563727063498796) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1044926379994841126) (lf 14027432081) (lf 14027432081)) (lf 3162407)) (node (node (lf 10268893319) (lf 79173159223312) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 7822338320538517733428) (lf 31339772796967) (lf 31339772796967)) (lf 1663131) (lf 3424599)) (node (node (lf 125905692565637) (lf 7822257240352062128152) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356244527) (lf 954876378753957966) (lf 35738356244527) (lf 35738356244527)) (lf 15503777959) (lf 107212048400400))) (node (node (node (lf 92919001325703) (lf 116553870213155) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250925) (lf 918821193858514974) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162629) (lf 6272631653468280750094) (lf 59928820162629) (lf 59928820162629)) (lf 135805928259766)) (node (node (lf 7600842271574581174410) (lf 711647914417700880) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702697) (lf 94566053576748) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 9003074054247129382960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162419)) (node (node (lf 253979) (lf 954842294161932304) (lf 253979) (lf 253979)) (node (lf 1107986125593821334) (lf 100063880151094) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 843877) (lf 3342697)) (node (node (lf 6715398561535624495238) (lf 918817894920978456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 96111964126363120197550110) (lf 8559919828922833928200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7315742763) (lf 878300893987373086)))) (node (node (node (node (lf 1204363) (lf 107213658521640) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 756691607272882206) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 7010528434717234380808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911055)) (node (node (lf 10403045515) (lf 112161125793868) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 783718698434543656) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 9003056021156922195982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 115457101795695841518534718)) (node (node (lf 936845489248239752) (lf 783705508321542160) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6863008549520194945170) (lf 7822239238048180518958) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2023641) (lf 3440961)) (node (node (lf 253969) (lf 756688308603781144) (lf 253969) (lf 253969)) (node (lf 94298575369917379513745432) (lf 109959619084352) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1990819) (lf 3375485))) (node (node (node (lf 10000343173) (lf 95668451344430) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 810734802398773278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 8707800026287440527368) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469257216176)) (node (node (lf 918813498284261508) (lf 10939777144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904807) (lf 92367432974376) (lf 105015105904807) (lf 105015105904807)) (node (lf 1513254010118275088) (lf 1044925280483213348) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3522841)) (node (node (lf 117108257235077) (lf 819734305474789392) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716797751741415444) (lf 819754096281436212) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1777865) (lf 3457359)) (node (node (lf 29140078370853) (lf 783709906368053272) (lf 29140078370853) (lf 29140078370853)) (node (lf 16845856939) (lf 954873080219074632) (lf 16845856939) (lf 16845856939)) (lf 15906676901) (lf 810727101253836816))) (node (node (node (lf 13355835527) (lf 900827140340645946) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 927828389891932190) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 7231871351402665394188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 134705544077493)) (node (node (lf 96216999387271) (lf 684626316519211024) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622121) (lf 6715425585324827770924) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027399313) (lf 8560226090190170095654) (lf 14027399313) (lf 14027399313)) (lf 3326247)) (node (node (lf 10671546503) (lf 900799098364952592) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 927840487338524724) (lf 34638307680295) (lf 34638307680295)) (lf 8389369941) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 900803493190172696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 113258154360910) (lf 35738356211743) (lf 35738356211743)) (lf 13282196222757368004648) (lf 878304192119652376))) (node (node (node (lf 92919001325701) (lf 10939727936) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218125) (lf 954849990743326750) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 8707601871202370748430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872496543863466033208)) (node (node (lf 26939175854093) (lf 756683910288834576) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 8707746012778725933118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326259)) (node (node (lf 12550660251) (lf 79173293932560) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 954863184614424630) (lf 31339772813337) (lf 31339772813337)) (lf 876647) (lf 3285391)) (node (node (lf 1384489) (lf 927825094175735832) (lf 1384489) (lf 1384489)) (node (lf 105015642808479) (lf 6272532570977943535624) (lf 105015642808479) (lf 105015642808479)) (lf 16040943787) (lf 107212987432990))))) (node (node (node (node (node (lf 548875) (lf 107212987891742) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 954846692342661144) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356228145) (lf 7674512142180183867400) (lf 35738356228145) (lf 35738356228145)) (lf 68726792429645)) (node (node (lf 110512261243017) (lf 954873085252239432) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 6420241649148895789096) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 8560054940210190172174) (lf 121509793800333) (lf 121509793800333)) (lf 8523833451)) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439150206995) (lf 918828890305691692) (lf 32439150206995) (lf 32439150206995)) (node (lf 729171) (lf 8781695128555888640080) (lf 729171) (lf 729171)) (lf 3424567)) (node (node (lf 172045) (lf 7822131139562495524888) (lf 172045) (lf 172045)) (node (lf 31339772715033) (lf 102262903406650) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3277173))) (node (node (node (lf 1089541) (lf 94568939257900) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957412) (lf 774706005379743774) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412670170696942895236) (lf 7674647250169005228040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960177)) (node (node (lf 1155085) (lf 113260637388878) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 819747495453573160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416656582) (lf 8781695095570539806740) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3252619)) (node (node (lf 12013756563) (lf 7527082309176361648144) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 927837185984954414) (lf 1482805) (lf 1482805)) (lf 2023575) (lf 3227973)) (node (node (lf 532497) (lf 7379472332187444281368) (lf 532497) (lf 532497)) (node (lf 34638576115755) (lf 954876376337989696) (lf 34638576115755) (lf 34638576115755)) (lf 7047258181) (lf 3539325))) (node (node (node (lf 11074183301) (lf 98966986227764) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 7822239229252087496734) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135164195684672269221896) (lf 9003056017858387312648) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9224480056519836713138)) (node (node (lf 1171471) (lf 6198790635077291409424) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 918826691416653864) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858284177) (lf 8707800041680603316260) (lf 114912858284177) (lf 114912858284177)) (lf 3408159)) (node (node (lf 954862087049461892) (lf 837748703850086416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 900818886352961588) (lf 134702322573461) (lf 134702322573461)) (lf 1007691) (lf 3391829)) (node (node (lf 88255274414894044026257412) (lf 810731504132325400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12483723436) (lf 7822347340931912024140) (lf 12483723436) (lf 12483723436)) (lf 7047274535) (lf 900827137522073616))) (node (node (node (lf 22541666230281) (lf 107214866972730) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686315) (lf 7822320294045380313118) (lf 11879686315) (lf 11879686315)) (node (lf 13893197963) (lf 7674701295563557027852) (lf 13893197963) (lf 13893197963)) (lf 134705476960436)) (node (node (lf 96217938911371) (lf 6641539514444890226704) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 837764092986343468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 1062942977796014122) (lf 1728707) (lf 1728707)) (lf 3309867)) (node (node (lf 84628054252196339615170568) (lf 918813497142902800) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015642841239) (lf 98964503199796) (lf 105015642841239) (lf 105015642841239)) (lf 1810645) (lf 3162467)) (node (node (lf 88858040197222780681601030) (lf 83571205734424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 950373879711924232) (lf 69823216705591) (lf 69823216705591)) (lf 15638257833) (lf 954870333587488792)))) (node (node (node (node (lf 1204357) (lf 107212987924510) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 6346436652957855711262) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047669808) (lf 7674584199774221926408) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906726061)) (node (node (lf 7379454317793767399556) (lf 109964250021960) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 774711499179786280) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 8781532962685419290638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1711436586065756252)) (node (node (lf 97316511015049) (lf 774698309201002512) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319406406334308386) (lf 94566322470956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 679959) (lf 3359035)) (node (node (lf 86441664369572064459407374) (lf 6346436649659320827928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953542169) (lf 954865383637680186) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3424633))) (node (node (node (lf 1409392645) (lf 94568939749420) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 783713200876404766) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 1071931485487300616) (lf 13893181639) (lf 13893181639)) (lf 1941737)) (node (node (lf 5167751181) (lf 116559172272212) (lf 5167751181) (lf 5167751181)) (node (lf 131403519221931) (lf 837761897721184296) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 7674611236765148987428) (lf 1712209) (lf 1712209)) (lf 3326217)) (node (node (lf 5704458261) (lf 810727106085814288) (lf 5704458261) (lf 5704458261)) (node (lf 29140480991253) (lf 95665967857710) (lf 29140480991253) (lf 29140480991253)) (lf 8120901717) (lf 3408201)) (node (node (lf 352291) (lf 774702707113295896) (lf 352291) (lf 352291)) (node (lf 12819325099) (lf 116556286296128) (lf 12819325099) (lf 12819325099)) (lf 7315693605) (lf 3441023))) (node (node (node (lf 1006706695) (lf 954870335600754742) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 837756396404949022) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7674485122781442850828) (lf 114912455614601) (lf 114912455614601)) (lf 68727597867109)) (node (node (lf 43433863667727) (lf 6862873421732043227152) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458745999) (lf 92367299215400) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 792724797640802342) (lf 14027432137) (lf 14027432137)) (lf 3195173)) (node (node (lf 3691241495) (lf 927820693310537744) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 98964502741044) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3539285)) (node (node (lf 125906229469349) (lf 819738703387082776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1474732) (lf 112158508515404) (lf 1474732) (lf 1474732)) (lf 16040911047) (lf 89619862323216))) (node (node (node (lf 79791760533807327459983364) (lf 109964249595968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 7822338308443889827870) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 9002947933666353479692) (lf 59928551710789) (lf 59928551710789)) (lf 8121147495)) (node (node (lf 113811198828687) (lf 7822131135164449013776) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526737) (lf 918828887084367916) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 8781695107665167712298) (lf 64327135043605) (lf 64327135043605)) (lf 3211569)) (node (node (lf 972861642219094152) (lf 927820696397660176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 918834384642506806) (lf 855784546461073558) (lf 855784546461073558)) (lf 1040479) (lf 3211625)) (node (node (lf 100617059377319) (lf 900803496679899160) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 5239505895649074839560) (lf 69823216672815) (lf 69823216672815)) (lf 1049465172316979368) (lf 107212585287704)))) (node (node (node (node (lf 1204359) (lf 92363272028195) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 7822176178857304195102) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 7674593206973476683784) (lf 1663171) (lf 1663171)) (lf 69826438324303)) (node (node (lf 9597722763) (lf 954875284275494988) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 774711502937882664) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 9002947934765865107470) (lf 61028331806791) (lf 61028331806791)) (lf 14093884496544902398014)) (node (node (lf 7674638247921714299016) (lf 783705504295010320) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100617462112403) (lf 810743598491795502) (lf 100617462112403) (lf 100617462112403)) (lf 103367511432038938879508502) (lf 3162431)) (node (node (lf 104464276177038) (lf 7527028270378879615000) (lf 104464276177038) (lf 104464276177038)) (node (lf 66524816023593) (lf 954873077803057216) (lf 66524816023593) (lf 66524816023593)) (lf 1990891) (lf 3539321))) (node (node (node (lf 4630683653) (lf 918841538044854318) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 783713205037154334) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 7674728314962298044424) (lf 13893165191) (lf 13893165191)) (lf 1908945)) (node (node (lf 112709673787525) (lf 116559172321364) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015240155279) (lf 954855485616947240) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388905489) (lf 7010555471708161441828) (lf 44535388905489) (lf 44535388905489)) (lf 3277077)) (node (node (lf 99516071190675) (lf 7822239221555506102288) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 954858786836348974) (lf 64325255864357) (lf 64325255864357)) (lf 1777877) (lf 3490125)) (node (node (lf 1400995) (lf 783709902341521432) (lf 1400995) (lf 1400995)) (node (lf 12550824091) (lf 8456699968) (lf 12550824091) (lf 12550824091)) (lf 15638241477) (lf 684626310546522128))) (node (node (node (lf 11208302727) (lf 100066497904694) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 837756400565698590) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 7674584201973245181964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66528305913909)) (node (node (lf 96216999387275) (lf 7600743184681767469072) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365801) (lf 783720897457799212) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 1071947978161717286) (lf 14027432081) (lf 14027432081)) (lf 3211559)) (node (node (lf 12282175639) (lf 79173293441040) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 918833288083767348) (lf 34638441930791) (lf 34638441930791)) (lf 1126020867216195738) (lf 3473751)) (node (node (lf 125906229436549) (lf 837753101628162072) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356244511) (lf 954876379022393422) (lf 35738356244511) (lf 35738356244511)) (lf 1908841) (lf 107212048416784))) (node (node (node (lf 110511187370119) (lf 116559171977280) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185293) (lf 927828392710619166) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 738668407972724750) (lf 59928820162573) (lf 59928820162573)) (lf 66528306077753)) (node (node (lf 7600842271574581174406) (lf 6346436645261274316816) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 94566322012204) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 936856480001851448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195187)) (node (node (lf 483355) (lf 954842294296150032) (lf 483355) (lf 483355)) (node (lf 1107989974220062870) (lf 100064014368822) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 876645) (lf 3178861)) (node (node (lf 8486322024707362447522) (lf 918817895189413912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015911309487) (lf 8707493781512778776584) (lf 105015911309487) (lf 105015911309487)) (lf 7449960491) (lf 819744752982736926)))) (node (node (node (node (lf 1335435) (lf 954855490918711336) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 6420241643651337650206) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 7674611221371986198536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911023)) (node (node (lf 11476787339) (lf 112163273277516) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 783718702192640040) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 9003083042754686468110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3162371)) (node (node (lf 3422724115) (lf 6715425569931664982032) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 819750798149206062) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1777815) (lf 3522881)) (node (node (lf 532511) (lf 756688308737998872) (lf 532511) (lf 532511)) (node (lf 94300641436780481776877608) (lf 954875276826345536) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 8929278100447367282850) (lf 3391869))) (node (node (node (lf 13221568645) (lf 107214061633582) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 810734802667208734) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 8781587002582412951560) (lf 57729796874309) (lf 57729796874309)) (lf 1990771)) (node (node (lf 7527046280383705464964) (lf 13087260792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 7822320299542938452008) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 1062939679261130788) (lf 14027448525) (lf 14027448525)) (lf 3375389)) (node (node (lf 117110136316053) (lf 837748699823554576) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170917) (lf 819754096549871668) (lf 12148170917) (lf 12148170917)) (lf 1777817) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 783709906502271000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911276715) (lf 954873080487510088) (lf 105015911276715) (lf 105015911276715)) (lf 16443547845) (lf 810727102260609040))) (node (node (node (lf 11208417415) (lf 918841538850160698) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 954849988058808350) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 7674593209172499939340) (lf 1663051) (lf 1663051)) (lf 134706416615636)) (node (node (lf 113809185431687) (lf 684626316653428752) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622097) (lf 810742495222071340) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712273) (lf 8707908129171172032550) (lf 1712273) (lf 1712273)) (lf 3162411)) (node (node (lf 12282224791) (lf 900799098633388048) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 927840487606960180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 761941) (lf 3473755)) (node (node (lf 8412526037914533249156) (lf 918817891968090136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956087) (lf 116556555026516) (lf 69823350956087) (lf 69823350956087)) (lf 13282128667113555558440) (lf 89620398735384))) (node (node (node (lf 110511187370117) (lf 13087211584) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 954849990877544478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 8781388847497343172622) (lf 130305886871749) (lf 130305886871749)) (lf 13872496543862660726840)) (node (node (lf 44531361898509) (lf 756683910557270032) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879653521) (lf 900814491527741484) (lf 11879653521) (lf 11879653521)) (node (lf 8117540287063797563540) (lf 8560226103384309628990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3424565)) (node (node (lf 12550627475) (lf 6198817661073102192664) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 954863185017077814) (lf 66524279136309) (lf 66524279136309)) (lf 942183) (lf 3482023)) (node (node (lf 26940786663461) (lf 927825094444171288) (lf 26940786663461) (lf 26940786663461)) (node (lf 860289795624386718) (lf 7010402333927667777544) (lf 860289795624386718) (lf 860289795624386718)) (lf 16846250155) (lf 927848736225869854))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 86869740380190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 83571206193176) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592313) (lf 8559955857719852957704) (lf 4362592313) (lf 4362592313)) (lf 68726792233005)) (node (node (lf 7379382255801213173892) (lf 109962102505544) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060971) (lf 6641602578033813061672) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 792711603501269006) (lf 130305886822541) (lf 130305886822541)) (lf 8523833403)) (node (node (lf 5435957257) (lf 7822194185559232315408) (lf 5435957257) (lf 5435957257)) (node (lf 63225878470707) (lf 918828890439909420) (lf 63225878470707) (lf 63225878470707)) (node (lf 974937) (lf 9003083079038570184784) (lf 974937) (lf 974937)) (lf 3178809)) (node (node (lf 1279072873453092876) (lf 711652312061558808) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 66524279136297) (lf 102263037624378) (lf 66524279136297) (lf 66524279136297)) (lf 1990885) (lf 3252619))) (node (node (node (lf 872488965) (lf 107213926957100) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 774706005648179230) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 8560090965708674318344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1958121)) (node (node (lf 3020038157) (lf 113262784872526) (lf 3020038157) (lf 3020038157)) (node (lf 97318524510375) (lf 7822239234749645635624) (lf 97318524510375) (lf 97318524510375)) (node (lf 936862535504150670) (lf 6494001601647080685604) (lf 936862535504150670) (lf 936862535504150670)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 7600869285471334072336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 954858784151830574) (lf 31339638579237) (lf 31339638579237)) (lf 1108004269683425430) (lf 3260741)) (node (node (lf 1297071879068254224) (lf 7527046284777389129752) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 11585104751532957909018) (lf 113257751363648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7047258149) (lf 3359103))) (node (node (node (lf 13221666949) (lf 107214464286772) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 819742001653530654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 6051171644292049518604) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2007157)) (node (node (lf 25840603766799) (lf 6420151563962208682000) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 927833890268758056) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712335) (lf 8707908128071660404772) (lf 1712335) (lf 1712335)) (lf 3490079)) (node (node (lf 954862087250813060) (lf 837748703984304144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148056213) (lf 954862082686713908) (lf 12148056213) (lf 12148056213)) (lf 1007643) (lf 3424597)) (node (node (lf 99517413531813) (lf 819738699360550936) (lf 99517413531813) (lf 99517413531813)) (node (lf 1523892) (lf 954875279242330188) (lf 1523892) (lf 1523892)) (lf 7449927719) (lf 927848735286345744))) (node (node (node (lf 40133852274697) (lf 102265521160250) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 900806794946347038) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 8560226075896518934540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543)) (node (node (lf 113810124955787) (lf 6715326490739862650896) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132681342992) (lf 7379535393577343860780) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1990867) (lf 8560172049193664806954) (lf 1990867) (lf 1990867)) (lf 3326251)) (node (node (lf 84122707067016) (lf 918813497277120528) (lf 84122707067016) (lf 84122707067016)) (node (lf 100617327796375) (lf 98964503232564) (lf 100617327796375) (lf 100617327796375)) (lf 1810637) (lf 3195235)) (node (node (lf 88859811120685952419553314) (lf 83571339952152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216705583) (lf 792711605313208334) (lf 69823216705583) (lf 69823216705583)) (lf 15638241449) (lf 107212585238552)))) (node (node (node (node (lf 1335429) (lf 89620801896478) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 6420223629252828135454) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 8560027915313891016712) (lf 565315) (lf 565315)) (lf 15906480301)) (node (node (lf 1006739467) (lf 109964250038344) (lf 1006739467) (lf 1006739467)) (node (lf 61027123601455) (lf 7379472340983537303592) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707800064226900869260) (lf 8560226076996030562318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436586065690716)) (node (node (lf 114908697059465) (lf 6641611572038928285712) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 94566456721452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 974919) (lf 3391803)) (node (node (lf 87421510402190) (lf 6715371531134182948888) (lf 87421510402190) (lf 87421510402190)) (node (lf 66524816023605) (lf 102262903865402) (lf 66524816023605) (lf 66524816023605)) (lf 1990887) (lf 3449251))) (node (node (node (lf 2483134469) (lf 107213927448620) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 7822203200455068467230) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 7674701293364533772296) (lf 15503794375) (lf 15503794375)) (lf 15906709681)) (node (node (lf 95117487743115) (lf 116561319755860) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155303) (lf 900812289283194920) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523156041) (lf 8560054952304818077732) (lf 44535523156041) (lf 44535523156041)) (lf 3244303)) (node (node (lf 46732801155093) (lf 810727106220032016) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 7822338317239982850094) (lf 64324987412517) (lf 64324987412517)) (lf 5973385241) (lf 3457353)) (node (node (lf 417827) (lf 774702707247513624) (lf 417827) (lf 417827)) (node (lf 12819325083) (lf 116556554731584) (lf 12819325083) (lf 12819325083)) (lf 7852564549) (lf 3473791))) (node (node (node (lf 2617319431) (lf 100066497855542) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 7822257243650597011486) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 8559928838321111941132) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867093)) (node (node (lf 81604190059559036492267526) (lf 684626312492679184) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 92367433433128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 7010555472807673069606) (lf 14027432137) (lf 14027432137)) (lf 3227941)) (node (node (lf 10268893331) (lf 954842291477413904) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 900818889574252596) (lf 1499191) (lf 1499191)) (lf 2056413) (lf 3359063)) (node (node (lf 99517413499013) (lf 819738703521300504) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 112158642733132) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 107212048367632))) (node (node (node (lf 84122371432583) (lf 112163272884288) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686309) (lf 918821193455861790) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 8781316789903305113614) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 6420178585566483398790) (lf 711647914015047696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 927836086473326636) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 1062946276330897456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244337)) (node (node (lf 118757524684936) (lf 927820696531877904) (lf 118757524684936) (lf 118757524684936)) (node (lf 1107989974220161190) (lf 954863182198341686) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778271) (lf 3228009)) (node (node (lf 96218610196615) (lf 900803496814116888) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216672799) (lf 6051162634893771505672) (lf 69823216672799) (lf 69823216672799)) (lf 1925227) (lf 878294296917508126)))) (node (node (node (node (lf 1335431) (lf 92369916002344) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 756691606870229022) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 8560036922513145774088) (lf 1613893) (lf 1613893)) (lf 69826438094895)) (node (node (lf 11476770955) (lf 112161125761100) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 774711503206318120) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 8707908115977032499214) (lf 61028331806735) (lf 61028331806735)) (lf 14093884496544365527102)) (node (node (lf 936845489248256140) (lf 7822203192758487072784) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 133602945179827) (lf 810743598760230958) (lf 133602945179827) (lf 133602945179827)) (lf 1777875) (lf 3350935)) (node (node (lf 855771350710796430) (lf 7822176175558769311768) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524816023577) (lf 109959216431168) (lf 66524816023577) (lf 66524816023577)) (lf 1925283) (lf 3187075))) (node (node (node (lf 4630814725) (lf 954858789453594670) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 810734798640676894) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 8560172030501967134728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908913)) (node (node (lf 112711552868493) (lf 116561319805012) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 92367030321192) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396576851988690042896) (lf 8560081973902582349860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3375385)) (node (node (lf 117108257235091) (lf 819734305072136208) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 954858786970566702) (lf 64325255864341) (lf 64325255864341)) (lf 14564368585) (lf 3359055)) (node (node (lf 1466531) (lf 7822203197156533583896) (lf 1466531) (lf 1466531)) (node (lf 16845856947) (lf 8456732736) (lf 16845856947) (lf 16845856947)) (lf 15638241445) (lf 684626312694005776))) (node (node (node (lf 13355786375) (lf 107214598553654) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 900806791725056030) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 8560027917512914272268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727329169461)) (node (node (lf 113809185431691) (lf 7822104113566684741648) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416622125) (lf 783720901215895596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712329) (lf 8560145025396877279270) (lf 1712329) (lf 1712329)) (lf 3227943)) (node (node (lf 10671546515) (lf 7527172381168909221904) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930775) (lf 918833288352202804) (lf 34638441930775) (lf 34638441930775)) (lf 1810525) (lf 3490135)) (node (node (lf 6641602578041397330052) (lf 837753101896597528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956091) (lf 954876379156611150) (lf 69823350956091) (lf 69823350956091)) (lf 66527500755017) (lf 878288798956634136))) (node (node (node (lf 84122371432581) (lf 116553870237760) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218149) (lf 927828392979054622) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 7674584203072756809742) (lf 59928551661581) (lf 59928551661581)) (lf 13872496543863466164312)) (node (node (lf 1187857) (lf 756683906530738192) (lf 1187857) (lf 1187857)) (node (lf 97318390276241) (lf 94566456229932) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704738771093) (lf 1071971067906097208) (lf 134704738771093) (lf 134704738771093)) (lf 3227955)) (node (node (lf 10671579283) (lf 79173159682064) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 7822338321638029361206) (lf 35737953558581) (lf 35737953558581)) (lf 942181) (lf 3195245)) (node (node (lf 8486285992611741450374) (lf 918817895323631640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911309471) (lf 6051171642093026263048) (lf 105015911309471) (lf 105015911309471)) (lf 16040960235) (lf 878301993499017246)))) (node (node (node (node (lf 1597579) (lf 92369916461096) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 774706001621647390) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 8560054936911655288840) (lf 117111747322053) (lf 117111747322053)) (lf 16040714415)) (node (node (lf 13624270987) (lf 112161125810252) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585063) (lf 810740296198815784) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 7231871355800711905300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3187075)) (node (node (lf 3422740499) (lf 6862999522521609830416) (lf 3422740499) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 837765196256067630) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728711) (lf 3547567)) (node (node (lf 2080579601) (lf 6715389545532692463640) (lf 2080579601) (lf 2080579601)) (node (lf 94300641405253634983526424) (lf 112158239719488) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1876069) (lf 3416479))) (node (node (node (lf 10000375941) (lf 95668451377198) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 810734802801426462) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120437257) (lf 9002947931467330224136) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219)) (node (node (lf 918828891648401546) (lf 10939777148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403384971431) (lf 900812292504485928) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448525) (lf 1071946878650089508) (lf 14027448525) (lf 14027448525)) (lf 3391773)) (node (node (lf 810731505810817156) (lf 7527109330774125920272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170901) (lf 819754096684089396) (lf 12148170901) (lf 12148170901)) (lf 14564270233) (lf 3244369)) (node (node (lf 88255274414894044227608610) (lf 810731500105793560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9224227823600260169882) (lf 954873080621727816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547813) (lf 878304191582781456))) (node (node (node (lf 13356032135) (lf 927848738104918074) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 86869472182302) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 8781397853597086302220) (lf 5302231115) (lf 5302231115)) (lf 134706416615604)) (node (node (lf 96217938927759) (lf 6198817656675055681552) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605737) (lf 7379508371979579588652) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 8781695105466144456742) (lf 696403) (lf 696403)) (lf 3195179)) (node (node (lf 1253401) (lf 900799098767605776) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 954862085102796852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369933) (lf 3490139)) (node (node (lf 8412526040113556504708) (lf 927825091357048856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956079) (lf 116556689244244) (lf 69823350956079) (lf 69823350956079)) (lf 108807751456828358694338600) (lf 107212584779800))) (node (node (node (lf 92919001391241) (lf 10939760704) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 86869741076510) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7674593210272011567118) (lf 112713566560397) (lf 112713566560397)) (lf 13872496542763149099064)) (node (node (lf 1140973577) (lf 6641602564839673528336) (lf 1140973577) (lf 1140973577)) (node (lf 797232803100295312) (lf 900814491796176940) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 9002947964452679057476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3506485)) (node (node (lf 12550627467) (lf 6346391613663047041048) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558569) (lf 100064014860342) (lf 35737953558569) (lf 35737953558569)) (lf 942187) (lf 3391859)) (node (node (lf 31338833174565) (lf 927825094578389016) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015844192430) (lf 7674485120582419595272) (lf 105015844192430) (lf 105015844192430)) (lf 15772246187) (lf 954852741804097566))))))
set_option maxRecDepth 524288 in
private def p21116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x308a6b4c099180a0c940674d679a460a0c1b18c2e819f048c0d8831b008a033a6aac2e31aa71b4c3cb86ea8133026460e82691a7f06c41928d3e9a7701045f8800b0096308c0d8825f187618961d98d54863f0cdc6144221836216fc32181df001a0c7a04cc099044230a22d2c1d5046a2fc42f98279187508860e58325066e30fc10dc6430cbd02666148337013230fa0eac09104a208ca04cc1fb064a012c61181b10b7e077c006804107962fc41d5809104a230bc14182330dba1a7c3758c29080a0b8a025c1b104de30a404c8c0500960c941948d3b066e07546128c1d187e07ec10d82210c8606b42df8c151872077c2e2800d00820f2c18f8bf107460eac1a78c2f053e079c31286d5073f1e6436f404b813230141378c2903620e7c10d8d49186a07546b68d53185e0abc02581db001207dc0f985c9069e0d8c61c8c250b4a04741a48c3f09da19d431f8d69061d354e1cf8d6d043607546b78d528097026460285bf187e09bc1cf821b1a9216dc22a8d59185230e433a859f0b062c0c60e8d6d03aa30d401a840f036207d40fb804b00b22ffc0498d6b1ac230bc1b18c25023a18fc00386591ace1a726b5c34f013230142df8c3f04de0e7c10d8d490b6e11546ac8c29187219d42cf8d6d03aa354c61783631ad52c0e10d81b1054e35c40ed85830b0a2c0a6b6c21b03aa09bc0d881ad035e307461282a71ae2076c2c1858503ea0c4c6b64d718012002c0fb858d048d35be10d81d504de06c41d18d61183a0a9c6b682430b0a002c0ed4d61874a35826b6c2a7048907561378d49186a06c40ec81d503ad35ae612863f061635a632c86f31acf1e5c3c04d539852354c1a88d61867a30926a9c09904de0e7c10d8d49186a358419e8d529acb18bc61c4d53980a30fc2768035184a047418586f30d3e1acc6a94d61873e086c6a1c26f036216fc698c34903b10e7e04c8c0504de30a40d88c1503560e7c61f85bf1ac230bc1aa834903b2077c0fd8221001600340208c3917e21714698829f03ce1b5435186df0dea189460e830b1a863092185c11d06151896048823b0bea17cc61e862518750a7e148829f183934c61d183cb184a0e9460e82f304850a7e13f829f053a34c26b1c2470bf630f26b0c39f187e18cc61d85bf04de06c41a481df001601040248bf1186a123c23b8ae104b2307415483ad0485357e1ce86f31abb1e5c3834d2d83620cf46964d5b882201242e084229ab313ac2768c351aaf104402485c1084935562fc8248873f3054137839f184a0cf41e64d539a2204ca6a8c7970db90e7e0d58099180a09bc614811d0c7e0d4c18786f30d3e1e041cf8d49186a16bc27686590cea1abe31b8c38873f30a41a981ab0c7e0264602811d061e1bcc34f870703f6088461c86751a220e7a04cc0990c6630ea249c6d50f321bd204cc34709262fc4022826f185206c40ef81d70b0e167c2db85c10b7e086c61c8c3f182a354460e8099065630940918d0d019f051409f81550a7205ba04cc5c5187e19d40fd80991aa607ec05c80f702162ffc049829300a2308458886d7033a1a9435780ce9aa7171404a8bff184215a6369869f0ed6176a04cc60105e202e4061801b013205142b4848a9aa309bc0d880451a1e075c2498bf1012e0bcc12344938c02011413781b1014a124c60e834703be34ec2db85c10b7e30d42478477187e30a461c867516a92c0e0fb8013048d124e12c8347014a1804022826f185206c40ef85b70b8216fc61c8c35187e11dc33a8b03091f124c2a6848e9a9f159427f4d4d8f0e1c926a5c7750c150f2e321832083ab0114602804117e20094006800b081e06c42c285870b3e16dc2dd85bf03aa30e461d8c3f08ee13b420e87210d3e1b4c36e87651a9630740d685f30122096411c83a30795352e123827f055a0aac1538c3d17fe30542f885c300a206ac2c081eb0c7e0d3c18f8c249a9306c402485c103b5351e3bc87870d9d35162d680330389350e3218d4187660c8269dcd3b180a34fe6148329066e309461f83b31a7b16fc3218321001a077a69dc04503be161c2df8c29187e0cac61283b302460c82414c09d05a6175441481df0b0a16ec12382c50c7534e63908d378262107269ac5bb0c7534ce144828b1a632ffc61e809d0bf6091a697c60b0dba1e5c3ba4d2d87560c7618d831d001a161c0ef4d2b843a0d2461c8c3f0b4634a62e185da9a4f2fc41698bff022a03ec4824c338aca14d42b84c21835a014414981e881eb154c24640f381e6004c07a498f872a0e0c1cb898e983730dc620847717e52ff602785c503d12fee5fe8bfb18060a5c6104bfb85460a645fd4bfd98362ff414d8c329a4b1e343c7871a8e5f1df43974d23982a308c1408c1c9a4314ec26c8570877b06dc1de83210b2a091222dc179004510be217843103f1115622d851908a9347e20884f90b7a109a68ec53f02dd178e3cf87448bc3178c2b985e09a37117c23c4d19898210b42554d17885a13042534d158bf6092a39ec6c70ec61ec2391c175074d05c60508249077615520b3c1710a3a059a050c3b90142092225dc43f083612ec39187990e790b2e16581f89a2705ec0c84b3b8a660e2433d438d96760e345b8837b16912cee4f189cb06ee270a1c6c38d07022cea688cc0502c630a2687c5970b0a01140ef4d0d82460c7a685c1a90381) (ReplayFast.packedGroup 6 0x109c1a48c3f067a309431f8c29013207ec018804b0c2217dc61e862d187208a42d186750cb234ac3c187990ed9109e27584ed186a104420ec487084d0cde20785af09da1072128c24d042a06146024215836201141a381de83bb120c23e855483b31a7c379830e813300c40258c23036202641268d49186a103c10a81db03b20094020804517e23014128825f183a30ec69d85f90692309461f8c290c2216bc27681dc842b02641268d49186a103c018804b1846167c2dd85bf187630fc12f825317e230740208337012e0d1c19e8c05184a30a406084ed006a0776234836b0839074e35586ba83a3104421341cf8c5a30e2099c05f0a4d02660e98c3f0096308c0d88c290132010413a81db0b6e30e410a8675152902660ee8c29067a30941a38c0503a630fc0188bf1005a073c6a48c35081e16bc276836b083a11a404c8477187616ec2fc861081332fc40e78d49186a074c61f85af03ba0d1c602802d081e13b4018833d184a30a41b5841d023a18fc0258c230362307404c81d10b76076c00484a30d3e1acc3758781026619640548399072e0b82251c09103ba0d1c602833d184a04740e98c3f0c7e06bc61480310096308c0d886dd0de6075411b830f1ac217d41a98c2f187a30542e782c903ed0dae08e863f035e1c84393869f0d4e1bcc35a878509460c3a0e8cc3517e2033c61d41cf83ba0d1c602802d067a309408e81d3187e18fc0d78c29006209a413b81cf03a2307404c8c3b0be602442d482370dba1b8434f86a50d661dd43c086f7061e0dac2348477186a104421384eb094719641c4813286d7182c61d41dd83a630fc0188829186a16bc0ee85bb18760cdc5f8848f08ee2b841348c1d0132033a19bc1b1008209d40eb40cf8be606b40488477019d07760e98c3f105230d42d7840f036207640ee826904ea09dc0128045183a02645f88c3b180a06b404885f308ee13b411b841d0dba1e5c39041d3836216fc0e9834904d20762198c05903ed0ca63cc86ec863f09fc0258c2303620a2c144831d987a2ffc18dc09d1a29086e2e48c3883a716fc0d88d31183a09dc61d85f3013206b41a4827510522fc461a809108ee16ac067cd2f046d026660e804b1846348c142809900b22ffa04ccc1d0096308c0d8827f1a460a1c0fb85cf187900c6067821b049a00c461f82770b4900c619280cf036200c40ee8045180a01045f88025001a086c1268829186a103c69f80990746012c2d78331184a0c6c13482771ace307461d85cd012211dc11b8d511a7100c610d8d270436093406785bb1a1e30740258c3b0b7e30fc2e681d30b3e160c1928829186a103c69f81b10062024423b860b0eea1de434f86a50dba1c9411b841d04fe348c27584ed03ee301400a81448437033c192804b184606c40ec81d70b76010461d8d37063d033e69f809907460c940d880cf185213dc612831d187e0cdc10d431d836234f210dcc05008a048c0ef8587064107260d8831c819f30a40e48c251a7e02641d18325043630fc19b80cf1809086e0e48c2503960c9410d41c998520cac61f8329180a34fc126826901320c0c60e827517e2024413b8c3b0be60e9461781c903960c940258c2303622f946b48d75043a30e42d0860b0eea1a7c36e8237050a0a1c5ff8c3d00b2173c165836906d6128c3324d75983a17cc0fd8c151a4608dc36e86df0d3e1a8c3ba86d503ce15cc3054d418f2e1b4a69fc1ad183a09a40d78c25035a307419281b11a7e3014022812303be161c6a04d0f84d20c7a04cc3250096308c0d880991a1e09340ec81d70b76010461d8d3784be2fc2687c325013206c468785bb04ee0762687c0990b4a30fc18f8269183a173461d85a9064a20a461a8d0f1a4f09d45f84d0f812211dc6978238905306c402485c103b90c7e2d28c3f064a06c40eb8045063e30122e6cc3b064a012c61181b10bde17c42f98c3d183a09a46a481d7186a002c020824717e2123c16284771a4d169661d8325036216fc0ec81dd004a0104024804517e230d460285cd0be616922e6cc3b0b5611dc207860b0ef21a943928d368b4b09a460e40998096308c0fd8099184a343c61483290656173427b8c05187e307412681c904ea09dc2d28bf118761b7436f85f30d3e1a8c37587750daa35a4171860b06ee15cc2d081e71872087460a46d78d4a1b5a3b4c1b103be170461a85bb1876012c6118bf1091e11dc4148d268d53160435487689adb01040ef4d0f81323094687824d185213de19281b106520cac60284f7187d343e04c8c25064a012c0d88d0f183a348c10e8c2918720ca41958c05187e01142df81df04ea09dc5f88c3b012216842f982390dba1a7c3ba860b1ad311a423b8d1f1869343e2e68c288d931dec36445cd864a06c4194832b180a30fc13484f7808a16fc0ef44a389ee13e42938455077b104c02d84a30b9a10da04cc3250096308c0d88099180a01140918d691a1e077c2c385bb1a1a0c8461d8d6d1aee35d413f8d67048e0ef404e8c2f051a2ffa6bbc2531ae535d60fd82e30dd61a7c36e8d6f1ae70ecc60e4d6f8be608d26b6c099180a06c419280451ad2077c2c381230642012c61183ab185e10146144d69985235a41348c1d049a07ec0258c2304ea0eac5f88c2f01220a0c20282330dba1a7c6b5c6eb05c51696126804b0b4a308a6b3cc1d1ace)) (q (ReplayFast.packedGroup 6 0x2fc42f98091046e1b7434f86eb090900c60028099042a087461c8c29022a307401681fb00620afc1a781d9044208c413b827518762fc42d081cb073a1c2438586a30d4e1ddc3b8860b0bc211a423b843904bd072e04c8005038e072c10a821d187230a433a8c3f18661992110c115183a001413481d90096045415f8d67184a0d3c04c8005038e072c10a821d187230a460e81ad005a07ec018822104f22fc404882390dba1b8434f86a50e0e1bdc1ce830d0cea18f432f8c3e8443001413a8115183a012c6118099042a087461c8c3b0b4207640d6802d03f62fc404882390dba1a7c375877505d202a430541d98096308c2058c28800b045460e80050bea072661e85f30c4630ea002c0051852012c1a18c22800b00142be85730132085410e8c391852045460e81ad03f600c419e8347069230946028c3f023a19d40e482bf069e0c3c379869f0ed61e0424185e08393026410a8c29043a30e41a48c3f0cea0cf461280050b8630f401681c9185e0b2456b41c9813230a408a8c1d035a00b40fd80310096308c2028d6106a208d41ce8d5d0db9001608a8c1d0096308c0ec8c2f0506072419e80051849072604c82151852012c61181d9185e101408a8c1d0506087461c81ad005a07ec0188ad103da2b6c1a88c25039208841d18c3f046a19d436e869f0dd61c1c17081a10741076610a8c290096308c1a98c2509ee0afc1a781d90687102c1a141d9822a30740d68031068e0d246028c3f023a18fc0ec84a289ef08541a98c25013208740168031009606c40028ad1058e0b242d280411a6a077a002c099042a087461c8115183a06b401683470692301461f863f0b46128c34f86dd0eca08dc00285808947026410a8c29043a30e433a85a303f600c43b587810bbe120e32c84391ab10d4e1b18d2c857f085408a8c1d0096308c0d882be82ff05fc0be8022868700b40188adc857f0a1c1428c3d17fe173c02c82ca842b04540258d23182a30740d6809903f630a411485b70686120c612835303ce1b5435186df0dea0afc08a8c1d035a00b401881b1042a301408e830f0afe18fc11b8c3f01220d246b68bf0857f045460e84f7057d120e04c81fb185230542418c2f06aa012c6118405022a30740d68d230686079c369869f005a35aa241c483094516fe0d686d30dba07a42d7c003046d128e19e83ab0789120e1a18c29022a012c6918c15183a06b4016809903f6308c2518c3d0bea16bc0f48003046e1b7434f86eb0816120a2d7c115183a30f42fa81ad005a1b5435186df046e13de0488d268947026402586270451121620582e28907026408a804b1a4600b40fd82e3184511fe0cf839a8687012c04c8229182a171c3138c3c863f30f41668bfe86371ea43c442bf822a30740d6802d046e09a62f982771875073637086d7184106be2fa8c3c82e31a740034115813207ec018804b184606c4614826908fe073408a8405185e08541d68349067a301461f8c25023a18fc0d78171182a0c7c1a9830f0dea1a8c36a81e703ca171c0288c3d17fe0b0c18d41719852012c6118115080a30bc1d68269013206c410e82bb0946091208ac269005a012c611811502e230bc15f8c150576026410e8269009606c427b42bf84d200b40258c23022a06ac0b88c2f185200b404c81fb0096308c15f827f05822ffc6aa847c857f09a4016804b184606c412385fb187a0a2c56a417184d200b40258c2302e2045604b809d17e204545ff80fb120505c6241869f0da6121404c847f04d230a401681fb0096308c0d8824704fe109c1718c150dde08740f682bf0d4a30e431d876f15c60d446128343187e168c0b84485985202640fd804b184617e42fd8c3d0c760a3c10e8c1503560d542e381e6890709a4016809903f6012c61181b10dd6120c171827f051e358a241c02d013207ec0258c23012e02745f88bff051a03ec170447f84d206c423f84830b6e077c02085a50582121461745a597e200b4018804b18462ffc08a80fb11fd121604c8483043a305423f827f185200b40fd804b18461014242448388fe09a4614802d013200c40258c2304520aec617840515b911fe1348099009606c423f8c15043a30e424184f7848e128e2fc85fb0c75120e134802d090512161718d53084d11f613f842700a230bc23e81e88907002c04b876888ff00b4018804b184606c46998ad084bf356c61a4251835609fc0f381e906b6014461782c117fd00b6614804b184600b42dd8c3b04a630742c2824d0362097c5f8809704920eb46178d77184a0e8c12385bf187e16dc61c809903f600c433a8251080a0d446af447d8b8e0b0c61e442784fe06ac1aa81e703ca171c0288c3d058a2ffa128c1af0c7e109c18641718c4618b461e8c390cea34a2016c24d0096308c10a8c0504a20094016803517e230d423e8c3b04a605c460e447d890e11f20b8c1b117ca025c0b880c0884f0d441a98c2f05763052128c24d042a30140258c230362094461d825f04a62fc460e8041012e077c060833d184a0d2461f8c29012e06c45f2847f09da109a23fc469187616a404b803103622f941b58337084f30d40b8c48508fe05c42fe855507720f22128c24d042a301401881b104a22fc402081df06920cf461f8c251852109c23e8469090e30d42d7836b066d11f610a8c05008206c40ef8349187e) (q (ReplayFast.packedGroup 6 0x2ffc203818b05ea28b205fc0bf0016030a016c03103f6087c016833f000a303401881fb043e0a7c61f85b1005a0c941b283a3185206a460280330766071460e86cb0f2e1b741198a8d15120e0c54a4233985206dc0028c0d035207fc1078c151872172419881f517fe09fc0498232853f0d04016cc29036e0014606802d15ba2b6c1bf8a86843f07ec1b28031185200146068313043e1204543421f83f630bc0188c29080e2a341c88af283f70d941d18c2f006230a40db8005181a06a45f281fb06ce307410f8c1506aa0a7c10a87970d960de4189837b06660cd46028c3f04d20edc1da81c103bb16cc2d68c351876011c0ee8d1e86f7001460681a9037e06f42d88269187d0de6614840715c5087e0fd8367183a0d941d18c29036e001460681a9043e30e42d3837904fe07b41598c3d0bea08d437087870d9e06fc192802d86660cd4602802d187d0de60028c0d1872169c1b38c1d06ca00c41bc831307990de61d18c2f185206dc0028c0d03520de40fc85cf187a17d414c823515aa2b4c37083770f0e1b3c0df4379985e016402e8bff052e2b5456983db143a0ed40cb436787660d9601883c88523001460681a906820cfc61f8c050b6200cc0e1427380b207e2092c33f02cd048e614800502463032018cc29000a30340d4824d024a057c132827304e2307461d8bf10b5a17cc0178091006230e410781c10d961b343cb87990dba1c2411b823907460a4461783e307a60e6c091c333066a30140918c3e8523099460e827117e202441268005181a06a41398c3b0be600bc2d68c29006230e410781c10d961e5c36e823907460f1c0928265183a09c45f88091049a001460681a904e630ec2f9802f0b5a30a40188c39041e070436587970dba08e41d1823704fe0d9419f853d02d900c61328c1d04e22fc40028c0d005e09cc61d85ad049a30a40d48031052230540ff81c10d961e5c1a1862918790a460db83630b92087c15781f48063099460e81b7185e0a440188c15052e0d9a1b2c15106ca0ff2091c1b702450d9e1988bfe868717d427b4277987a2ffc10dc5f50536024c11b4125824a099460e8271068602445f8412584ee30541bc80590562086c09243318562172410f8330843730a40db8005181a07ec107821b03ed04961328c1d04e22fc40488005181a00bc1398c3b0be616b413b8c1506f20ac402c824d185206dc0d481c10d961b343cb87990dba1c2411c83a306f630bc1f1829907a630f42e781f906620d9c17b821f187204941ce83cb187e0cd4244439d98520c941a0839d0cea30fa092c01b024a0644077437b84ca30741398c3b0be609340028c0d035209c45f880910dba08e41d18277182a0de4158836307fd0de613b8c1504ca30745ff8379052e0a6c6178c3d0b9e0be4251437984ca3074049834384ee30541328c1d049a30a40028c0d035209cc138803118762fc415783630b5a17cc01782370dc21e1c36781c503820e2c1bc8b1884ef099460e824d1852001460681ff05220d0c5ff8093052601441a2832506660cd46028c3f0c8609da1a2c051052606a41a281e90ae615ec0df83a109f10d160d486d30daa1e5c3cc86cb0dbe06fc2ba84f8852330bc1488031849a001460681a904e609c461d803117e10d0e1328c1d0686120c6148005181a07fc12681a90bea0a542e381e70daa1e6436f8237012209c45f84343856a120c6148005181a07fc1328c1d049a06a42fa829509ee1e5c3658343136a0ddc0df82730b5a30ea1a1cc29000a30340d4837b070234440df8b11068a0d0a091c123068a0f2a27cc093052608da27bc2950b8e16fa251c1b7055e0d8c0fa44898cea0e72241c62b1879120610786ae883b001460682a70552305461781ff084d102e2bd81ea874335443654353800a303412a8d72868716c461f4323890212242aa40318be602440188d51046d0c860db858d0b2a07e400a832285d31b3419482e2839706dc13f81cb057f004c00d81f90b1e0c8a0e5c27f036e0afc0fc801500b20c8c5ff8595050a072a15fc27f0b1a173c1258c3d050e307213bc123036e001460681a91a1a0c841a783a30766079460e86d5073e08ca13ac1b7000a3034126825b049e09745f88c1d1876025c3124269800a30340128037006630d460284f90246051210ec5b9000a30340128037006600bc61a8c0517e2104427c841c842b1b743698235046615ec00181e883b30014606824d049e092460e41cb84963072018c091000a303401781a90d9600c411b85750be6342c61d827304bd00c637086a50dee00c460a86df0d461b543658005181a00bc6178005181a06a40e58d0b0ae6079c1aa8c288397001460680cf83fe30a2018c6cb000a30340178c2f006230e40e58c2503b20854685821d186a033c61d8005181a18bc12fcc2304430824614421d864a0014606821d187e30a41998c050246011c27c8144843b00146068335185108561928005181a167c2d885b3187e30d4321866309f230a41998c0483b317240d98005181a06a40e2859f0b5a16c42d98c3b187e30d432184110c1a16720e5c6cb000a303401781a9074a02640e28577022b0c341a88c2881330014606804b864e30a2018c6cb000a303401785a71a16083c614402d8c863432002c031013200146148115183a06b401681fb0096308c13b82751876) (ReplayFast.packedGroup 6 0xaf40da83a30002308c0028c0d04da045461d85ef0b5a097401286cf0f0e1de4305846904d6046405f40258002030c0008c23000a303401b8c2f005a30941d28c1d036a0e8c1368c3b04ba16b413581a9037a06fa003c037185e00b461283a5183a06d41d18001184609fc0028c0d035230541ad81fd000e2ffc1628c3d0b8e079c36987970eea1b2c0478bf104da045461d85ef0b5a0974012408f800a303412d81d4800f00046118005181a30540fe802d184a00dc617835b074a30741d1827f0352031402882d103ca17ec36986d50f2e1e6436586a1019e00c4182811517e200bc04781c10af2001a08ac1b5012e09ac12440cf836a0014606825b03b2025c5f84001806e30bc13f802d184a001460681a9039230fc19785b10c7e04541d28c1d05560a9c1568bff182a30f4028835b0b8e07ac36986d50f2e1e6436586f5061e000406781c2822b00b461281c9187e18fc0028c0d065e00dc617827f0352072c60e81b7182a0ac40d78bff012608ec37087870dee04520dbc1cb183a00b461281c9187e18fc0028c0d065e00dc617827f03520d6c18686f90ef61b6437181cd17fe0ae461e85f50b8e06da0e6c09300a2102c11d41cb805a30940e48c3f0c7e0014606832f006e30bc13f81a905560a9c1568bff182a30f41ad80510b8e0c3424981ea8393001460681c90b5a169c6b28c3a835f0a9c15981af183907263198c3b006e30bc13f802d184a001460681cb0f321b3436f86f5039a30740e483a304ca0f220e4c02d184a00dc61782a7182a0d6c0028c0d0352077412681c9061630141a583cc83bb0a9c60a81d5985200b46128005181a0c9c0ff8030839b06a41d282571add072e35786d50c6630ec6148037185e09fc0168c25000a30340d48327083a083c60e83a504ae35bc1d081be83930c941e641b783d6000c11d40c3800a097c606404b84f60f3201bc037000a303412f8037000a303415780cf182900de0168c25000a30340d4804b182a0abc15d82c9058e308c60e8c3d17fe093c10d86e10f0e1b3c0914025805a30940028c0d00620cbc61f832d180a06a40e08025006e087461a8c3b0186347a025c02d184a001460681b7183a072461d8257009507260db8c1d04fe001460681a903960e8c0e4824f18460ad415b8bff187a024c2fa85c7039a08ea0e4c1cb07620ebc1d181b7183a09fc0168c25000a30340d481c9042a0cb41978797180a30fc36581dd043a07020e5c02d184a001460681c50097012c0e4c1b7183a00146068031068a1b2c5ff8797059a0d0c61e41c5849a0f220dec325078906de0168c25000a30340da82a90586308c61e85c704a21b4c3cb86cb036e096c12e8bf118760eb413641b7805a30940028c0d0247012c018c005181a06a40de81bf004a00dc019802f0b5a16c461a8c0517e230ec61f84871a3d00b60028c0d035230a40168c2304120754091827300621b2c3cb86d3038a30540db81c9185e072c60e82c108fa2ffa0e5c1c9185e06dc0e28c1503aa048c13980310d961e5c6148005181a00b4611820906860d1418f41c9836e09fc0e28c1503aa048c13980310d961e5c36e86d318520014606802d184608240d48355084e079c0f28c1d0af616ba0dbc1c504e60754091803118520014606802d184608240db8d230d9a1e643768484836f07245ff81c5182a0754091827300621b2c3cb86d318520014606802d184608240db81a9046602746178d15187a0a2c2e381e7069e0ffa0e4c1c5182a0754091827300621b2c3cb86d318520014606802d184608240d4828900a207a42e385c5187a189c61c41c583aa048c13980310d961e5c36e802d184606dc0028c0d035209a46178363039609d419081c5043e092c5ff8c1d0126086c0e4823684eb09a461781d5024609cc01886cb0f2e1b740028c0d03520aec16482c704ee307210fc059043e08ac0f94273805a09d46114269985200b4611840503aa048c0028c0d041206dc0d4827304fe09a460e82bd17fe0a0c5f8826d187616b412e82e3046a06fa141c1d5024630a40028c0d005a308c104828e84db17e404b826d049109a6139827f185200b4611840503aa048c0028c0d0412093c1344273985200b4611840503aa048c0028c0d041208cc60e824f050609a2119cc29005a308c20281d502460014606820904660a345ff8273012e2fc4147c25b01f600c411a82e084e707540918c29000a30340168c23041206dc139428d83aa048c6148005181a00b46118209036e0274139c243049a09a61748030846b0ca4366423383aa00b461181b7051e0a3418e41d583aa35ca10fc5c904e507561d58c2f005a308c1418005181a093c6148405074608240d48be5076e0ed410f80310d961b343cb87990dba1bb40ea8d6f05c22fc461d80f7064609ec05f421f805a308c0028c0d049e30a410481a917ca0c941998335180a30fc13481dd03821b2c3cb86dd03aa35bc11a8bf1187617bc191827b03f716e430841dd800a30345f281dc806330a40028c0d005a308c104829106f500b6018802d079107160db82be805b0eac01640c388d2182a016c0c306ca00b41a98bf1185e00c40028c0d17ca0ecc1db83b5183a095c14b8c3b17fe0c8c08580be81870d94016835317e230bc0188c29000a30345f283b3076e0ed460e825718760c8c05f810b0326)))) (q (q (ReplayFast.packedGroup 6 0x1d8c360447f8f3211fa278c7990d9913a63cc877689cf1df4399442f8f1e10ba266c78f0f19128e3c786fc89071e7c24144498f3e112224fc79f0e61112e3d4844a89271ea438644898e2e1dca243c7170e5112163b086b089031e5c24041718f2e05c2241c77f0c8112063b2858088ff1d9c2c0447d8eba1522233c75f0a91112e3ac854888931d6c2a444378eaa1452217c7530a29109e3ab8514884b1d4428a442382a20642210c56d0d3110763378b3a866314fc1984337806a0cda205c1b3085d077e0d881de880b104421243fd89ce1912093c4e9024d076e0d881da83af06c40eb41f9836607e2121c1b5048507de0d981f683eb06cc0fa41f3836607ca1fbc4e30a050fce27184fc87c7138c28043cb882a119a1e2c41108410f0e2088422876f104c21b424b836a092a122c1b50489091e0da824686df14ec1b742b787ee0ada131c26316050ed60a781688767037c1d5c17b07f2064a1d2c2750cf50e763408af6873705ac0b7813703b1070632b81c086ff02040a88d1c86f71e8c3b187348383137c2b181c086f30b8c3d141af8856346c22281af0e6105b60aa816c83831a3409881c081a7034c06c8022851b14cc2b1828c86df159c266857086db136c04081690a4611621adc3870cde19ea1a1caf315ee19ac57a8343134602341cc82bb15e2068461984dd12050d0e5798af70cd62bd4340808d068614a429c853f15e22bac1a9c64f0bb20d4c33b434395ea2bcc57b808d06862bc41ad8391070e2b7414b8ae286871a042b184df0a5a193c1aa868d070e1e8c571876302aa1d2c1a184f286cf159c25e848a86c719ac34085630ca20d8a1b2c52d0c9e0d8e33d878b0f3e1e74346435d8f1619da1adc35515e230cc26e84d109ae18d44818aed017e2bac05485d918c50d5633586810a5a193c33d83538f160d463cf879d04910a5e09e8296868b34942064343825205aa1a0c26d081900c6018840c86370c6c39b43358e3e1b0a199c1a313550cc60a8808102d10cbe33e87890f5215b43d38694865b1a1c2b683e50ce21a52067c0cf0e1d088634383e504410ca60a882f501be0c9e08c818f00de01dc0bb845a86430684481431f870e0c76337867c86230b4439540b5816a008a187c4df09e10c3621584488617066c48143058102136c08c42e98a7e020408d8119012a0304021803f08a6148c0b442e38ec61d2a170cc431822080c60c42d18f521cda164c3ed05850b1e26f852d026219542ae84f2858b05440c7816f02d6034c09a81d88587078c1b042c18efa1ba210fc4e3043d0afe33d82af855e1e7215dc5330ac6137c096864f09e60ae6128867a851b137c096828c856f05740bd81968567148c290837083e3055415683710a3607640f8816d0272008a157c79f0f150ab61b6852506dd0aa6341829f8ca21a3214bc155052314e40b5428f89be0a3632784f283cb15440f2428b81023472128c5e30f15076603b806f00450236128808d131a068c546408d8a7a2a340468571034a0762046c08d02ba2a542a885570aca06445498a97079e193c54c82898cd60452141c79f0e1d09ee34081cc84ef1ea4381427583aa1e22139c7a90e9e1452136c71f0e3909ae3d782698efa1cea046c08d04a30944506425f8ca219ea128c19d151909262b182358c9e1a32046c08d151a068c29e898c823f0d741b0811f062108ce26e8c3284430c0c391408d952a2a243378a8d034a068c47a898d02a22a641ee8221011a0f0a110c151152a19bc1ee808d15161a1c0e787a70f521e6c54b8563005a191c3278a9309c6159410fc13d09fd023654a856d02f6344c0c783f9018a03845428a910c2e1a643d387af0f521df43cd873b011a155c2b28a93152e193c016408d8ae23484256808d151d087626584aa8437138c6a742158ace134c2b842098f1e1c12018c0310f4d07f600d80c083f7138c27f41eb89c613ea046c42b093d022e04580090119079e341868c83cb05740c841dd82f2034c0c741d989ba23d20eac7a90f4d073e2b6867107ba1a520e6c56d0ce20fbc34a41cb8ce20f7408a41c98f3e1e720e0c7a1024613ca0dec7470d1a1e3c3d041b788961d140d7c79f0e59048e3c78746823b0fdc0ae8d12822b15b4340802d0d2a03ee3ce80cf8f3e1eaa061c15102d502860aa816a8133191c34640378ec61b1a019c79f0d7d00c63d48718805b1a04346402582a2344a003c5d30ba2149a000c02d184a001460681a917ca00046118007004a0934127825d04b6307461d8bf1036a17e4136809701420eec1918031180a00cc196811d006e02640e186cb0f2e1bcc188863f03f630fa04ccbe50002308c0028c0d004a097461d824f183a09340da85f90142096c5f8826d07760c8c2cf8610806f00046118005181a009412e8c3b0416073a018c03f0181009604c8025000e00046118037185e09fc0168c25000a303461483510412101401886cb0d9a1e5c3cc87150e1211fc1f94099805a026461240258002308c01b8c2f08120092047c23d079900966148001184609fc0168c25000a3034193820905c208d401840078002308c0028c0d04420004611802d184a00945f88005181a096c0918001184600dc617802d184a0e9460e8007057a2ffc0128bf101f60014606825b04fe1b343cc86ed05c9009601b8c2f005a30941d28c1d000e) (ReplayFast.packedGroup 6 0x1672122cab7156a193c55c4243976a185c5d341db8486091400581da8de72c3c30b8b088a9306ac2a445db8de6176a007c00f0181076e2c281da8e3b025c121471794ba106452b471583362552389c5f3046d056609a815880b301640f9470f964a032448a470d87c20fbc58c408980760222385c3e107ba0f5c52047098b861772383c0510542171e2e381e8850f024c14347058336298a381c19b11f51c06467819911d11bd60f4860b8bba122436d439f9a8e182a172c5c30b4e1bd4017c02f1a150a1e2fa828705ca0e7c11b46ff8a7a085237ec6170a05186e44a8893004510ce01c81090df9048630d84330949026e090809b004513ee0f183ed19a107fe27d81ff041a305a27dcc2b0402334a10bc4fb0416081410b8c0889f713ec1088203182513ee37f8c0a8677195416381310e9a13ec19d46ff840e329a2e7c561015a061a165c5cf059509e636082788dfb025405d46f9808a01241f945ef89b617ac22c445b88ca008a0cbc4ab0952148c2a9819683bf00fc02183f282b7185c215845f0bde13fa069c15701a6055c0ca819302b6116a06ac0d501b6008a03cc07900e2008a020c04103bd1bde04a80f08deb1774379c4890da11bbe28e852308ad037621a80dd094d1b5e04186d682af05dc0ab81908ddb136c08d458f82ee163a375c67b055e1a422fdc4db0bf5088611080cf06591ba601c80ba893b117c24e469b8a761a6a371c43b09dd17360ad85cc8dc314b429889e8884f109c33e46df8a76136422c46dd8ada15ac4b746bb89e61aec19c46d98c0e1a3a36bc5eb09b61152369c66f0cd62dfa358c6510d6116ee071811884f319c44e54275884209d433e41df8b7609e40ef46cf8cd619bc49d46cd88320c3a363c37900591b0e303841919f50e9634083a50a291b06335866f139d178620c85e08d7f14b4327855b0c891aee17186fe8d6b1074359c27506591ac615f82a8873f0e7c37644c3885a130c22c4343868611420a3c68107d2160407d85148287051c00681428d5f11bc18745c98c9e19ea0fcc5c903f11a9621586428d3f1a040e045e98d0e0f9c28a457d812e091a2a2c61f097f12fc2544343807a0742190c41709190896335867a83df07b4112417983de088a073c17901ce063a039c32100e60d0c09e83cc873b13446194343864214f4039856507e607ec2de869f06860c8429e80730aca0fcc619844f02cd0d0e1e1857502cd0c2e1db852680e71a945768af1064214f457a830b143e05441a1854500e62b741ce852b15d602140b7407386860c840a88af10ab214f4039816f03ba05e403080851206063c57580a9096a039c2958419035e2bba2a2c3210a7a05aa185caf515e20c2c56e86b1073b0e740e0430b95e21a9457a830b068604a419081390d662bbc2f48aeb0a562bb42ac8419061e1d0c0ea817315ea1abc2a28af315ee19ac13d857d0a2917a629e84c1010a10b422985e908b11ace0b98aed08be1abc358c52d15e51abe2b7855909be1abc5758419061e1d0c1ce844a8d5f0c8429e80851a3a148c34d45e18ab2346c2f084ee8d5713bc353c2510ced0c2e190834302ce01fc18546a586421a8e29e86a18ace13442b84073864214f44128827026a04e4011834300e605ba34fc3210a7a1a7c0618a1e8d3f0c8429e82150615109e21387928d3b053413d8671085e1eb234dc5eb09ae116227ec4fd0f4915f62be8ae28d33025405c469786fa19ea34ac15502dd1a4e22f844a8ccb010c1e2457f885615fa074c19701cb0394074802285970164165431f8bb20c7a306c4811a9510f621e85d508821832331c07f02cd198603f816e8cb319c42dc45c18b8207422cfc15102dd015602a82248643268c2cf8320836f10642ac81b7061d191615c84f28c8715b40a58671084e1ec428046298c521eba24cc49904d61402320c5750455174e1db85d306e5144e289867a8bd317a40e8463f8f5607242c0462f8a660e4c1b1462984d21272313c6810cd614022d9c4df08b211542148417084a178c27741d383a61eca0acc1590b650c761c4831c8c4b10b425346118856126a306c005045517f601e83c48bf70bf404185eb0236046422a80430bf3025406045f78d021a222cfc4dd0b3d17be13584988bc3139c3a445df88ce1ec22e8c121031d17360ab80228b7f19ac2dcc6810a2916de0c7817b07fd167e4d1859f15e60e245718199143e04741e445b3862a049a2d8c5bd0785167e4d18af30b3e268c619812d15e116be12884ee8b3f167c57a45a588c212922cfcc3315e214bc327855b09e6178c3c5867b0cd62bda2c3c6650b0e19822c7c157024d15f61e783e907e215f457245818ac6079a2bec57d15a915fe22f84988afb07b42bdc313055915e602383c28aef07b41564575807600f41f944bb80ae149a1cdc5390735103e20784ba86d70cac1b5436d8a7e0db2164c671059115ce2b1802c89f306ac27c4549840e2ff20dac1b51ae114960d48d44859706cc16541e9835607a211bc1ad046d08e60d68238847706b411d441b881e106a0dfc1a9037d126e2b5849a89e7137c27944ef89be13ba27ac4df09e914562b68694831b15bc0c645038ada1a5a280c56d0d2513fe2b6869a894315ac25044998ad6126224ec56b0939070e0d481c289fb1c7c38944fb8e3e1c02233c76308cd109e3b1842689ef)) (q (ReplayFast.packedGroup 6 0x10431d44478f0a1e5a1f5cabb08f62a92186c52d0c9e1d4429e855f0ade02040b983750f16178c236828f0d0204a4331830c86eb020433b85d506b70a2c29186de861b14b432784df0ea215bc55d8b7506b60e1c0a6878907d60ae2109cb9b16d605cc23d403797622dbc0b9827b07de05343d687b1099a00dc0c680c504262e5418f8ab500fe0bf408c4213818a0c14262879883170acc29e84dd0ae215342af8233033a0554330818b04260a2c186853106ea106422387730d0219ac0e085f70bb22a7a223c5310b5e18721bacbb1156a2d1c1c88362861b1dc45ca852d0a35084e33081550abe062434a80a100c201dc0378081025204d41098531061a0a3c20c87490e5e13041ba80d7088e176440d88170045111e29885f70a1e111a260c42b095e11121bacbab06ea2aca186c53110f221d45d88ab5004619ac2ec80d70cee2e943c884af0e5e0c321bac5d90cd617da109c55f0ade06245ca886d10d62e6c0b984df0a5a0a3c01186810e86035c3ba418b856614f4330815509ba15c42a68233033a0624327874f10f221d45d88ab50d2a0284030807700de020409a8b95004614c42ec80d7174a117c21584af061a1cac16881d50936062c2df40d78426035c26081210a4207dc1b9837506261002159c233033206744f0819d033205cc15989c713ce11ee2b786810ea90ace26e852d0c9e06740cc81730ade11ec1638769137e105c20c89db0a76279c340866b028e11b44e8878b0f560c4c33b85bf0baa0f3c159845088f714b4327855f02461e842c089d113ce1a0423d81c100e60f044df47a782aa0a2a3cfc5f70f120fae20b82730852114a1dac3b500450b0e0a683eb05851de626d808106da01d431b877905d11e7605987648d2f194434b461d95760d8c54f451b97360d8c5a243718a3a146c1b883131622187454f4799974a0bd40668b268f2f071c060479380fe1e4a398c3910e611e4e17e811a837b156c0de412f8ab604ba3c7c45d09211e36128867c8b9314b42e447878b6a148c145431f8a620c7a19fc4d502350ab619f82ac8bdb25cc4ae841912c90bde0be85ec83f301fc17b816f0456088c0a981f88f0b01ec09c81668f07134c61947818c9e079a06dc0db01651dfe26a81168efb148c0b7457f895e15fa3bdc4dd0ae11d6e2ad875a8e63176433c45a58ab6079a25ec567097a1cc42d2451389b230ca120c241077d1426284851285db020417687798166046a3bbc383072e27323bac44b08be2e4a3b9cb4d07222aea3b8cb4507222aba3b7c4190ed11db65b58387155d1da6296855909dd1d9e1b08679040a1032375c66f0dd51d9617d81f48db3157c36c46ab8c3e131c25445f78a5a1aaa260c61f0951086e29a821a885b07b42bd4343898210b429d834309850bae17585f68c5b0bac31647639736345c5d540dd899203723b0c6470d6504be09781bc8ebf1a043418b868ebb19bc1c1867a8ddf117c33f40878abe021a316c1ed0c5913f6341855f09f9166e2c5859b0cbd1bb62c485990cbd191637781688b8316442cc867309c90e4e296864483eb02043764049809217020f9c39307122cf202ec1f303ea0174003444f8a6a086c2d885148787113c2ba83c282f3028c125407180e205e23adc52d051d1d66502841913dd1d5e337866b15551d5613d846d0f551d4e30f80e3095108f611e82ce8b5f17642ac84190b5d015602a822a844b1334112470d8b0e328a27ec087045e13f2043c6830db1015602a808689fb13f41d445f7838e07ba23dc64f0c0e17da055c607015611ea34bc66f0d2d11b60e485e30abe14b432784ef0cfe11b4344470b845e0ea230ec51b0a3a18721edc57502d10f561ed83d516d1002e385870d14a90026004800b01dd130e29d84c28af70fd42bd47518cde19ac5ba474f8e9e19443278b468e9f2d2c32a8bae8c5b071c11144e58826139429340b3815e02cc01143b58a7204dc1da45af8a5a16ba2f6c319029e049a020c62d008208aa2ddc2f5099616ea22bc0810bda115a386c3d50e1916d622c84530b6a07423a5c45b0d0e0c0c3d58283074d1d1e26b85708cff137c2ac84488cf319e4283867e8e8b19ac2af865102291276210826b093916be2d7867e8cc30554330473b8fea1fdc011407582a601d40b4473787ae1cda312c3f91a25131626286248e6f19ac2ac864f0229064e0ca81930a3a1cd62a885708e6705741fd81948e6314642b84729899215c428c851d094e154c0c746cd8ab21b32386c3d107ae292a0dbc52b036d13861f8870c8907138424146e18d02073a345c5330dc1145629a868a88b71a1c1eb866b0a2910d625584a9086a116a15cc64f057213ba393c17b031d1c960a8816f03ba07622f6c5910b121a442f641bd8cae06f427947218f5607240164367882210541b346b38a6a15940f542e185c21acc38fc219042232fa35cc4110b32162429c83f303d604f432f46b78a5614c445746b39886337c1008cc88d23136c23244578822104c29f8456892b117c2b686b70d720754139849f09fe125423d425d849e339412e8ce0849f093c12b8cee88cb104420980810a7e114a10bc86f083221e2109c0d708ca129a0ffc21703fe1a4465d8213181d1a460ff8cb68d1715941f9461d83da0fd41ba45418d161504348431d8a661acc18e4405880a122a30cc61d0c32) (q (ReplayFast.packedGroup 6 0x78c20687190e3609dc266850906c1010629e8b790cde067453981510cf22e2c0128625079e2cc433d8bb90a621d743c587950bc609b420681a505ae259c58384dd008230cc5ac82c7179519ee29e819d14e605442b1808502d204a41c986458c8a2f2a33cc66f033a29cc0a885810f42133433d80f10a622ee2322cc3309ba06944b342d185a2103a314c0df0e650256215845f012a346a055c45f0155187630b842b08be09aa2ffc52d074b193c33583a4818714f406145e187f200922efc12d061d0b463a182d10afd0a3e2ae828e8ba314c432785e08b6f1a0c26f864f08ce1e8c2d242cd82a20b32165c5b71952081c16545b78372084416545698ad207a22dacc99191a110460145b38cd6108213ac3df0c2e19ac13a45b18caa0e4a2a2c55b0c9e0a22078c0851a39005e00b801d01e112ee24384ba8a7305440c74537833a239a25dc4bb1479121e2438a7f0cae29e2243c6510caa29ea036c4870d5a01b225dc64f147111360a984ba876f1d3c5d98bad0cae2d2202bc44d00ae0eda28dc1a500e505be327858106f21d6a086c15102de1c9408685d0805f16b4130802e8a1f0544393450b8c2e032c3148500850f0a1c4a740cf87ce132406785e889931a0c38544a18d061c8a1edc44904d2142c2504287850e0674476428792e625c41ed89350346235c29e86a112c225d414383dd0dc21a044a087450f5624a40e486d90782241a1edc973099205743e587c907b6245c1fd82cc87b7158c4b884c9023a250434181750a7a0f4c4ba866b08b604543d587b30ca200cc14181c904da24a41d483d5014208b411786010252241c0c380a507b60b4c206839505f223e21edc34704f90b3629e83db08c1017e02f81f6850f24d44b8838307a21a0c1d189750cb21eac3d687af0f621ecc0ce828303921334134826d11da10340d188d70a7a05440ba856307520f54300825305a625d42b689350d42258414385710aa206440c783ff059a03b431d89690baa117c071850508cd0a1e25684c709ae25a44ac842b08be0c7c2bf8287093513260d188d6896f08b413e44858aca15d4227441b88e610fc20d447b892e12da11cc5f3047108de307848e81a3034424286e48387169c0e140038db61b9c0f48003046d0226044899903462ada044c47b0112285c381847b0a7a1dea23dcacd0aa2155c2b3856515862b2426f847b159e13242b686811552055455b819d142e063c12580df023a07945638a9d155a0f3c22f81750bbe1bf2264c34f159a11ec2b28ac90ace2b0c2ab85511042207c56786810ce22adc0ce81cb039e0f7450b86570f5605440c7824b0446037c55181c903222b1c54e86d907fe056c04680d70f3a2afa044c4c90111141e02986f6811305440c7853d0ae2208440f816f02d6043c02984d70111132629e8821103e05dc392847b88f623ea087c15102de1c940878177031d11ee0d28ab6878714f4162424b899211ea111c15301b2063a0d9c167078630ca0d8c1b10366088a04ec09d0495026604c821a87b7064404dc16f02d6014c01d809a827714e409d83da864f054419344b580d212d4002421f8a72087a037c12900dd133e105802e8617001c18544c58ce20d8225fc75913ed12460a885b708c111ee07087290a9a1544253846d8a46063a135c42104d61282230c15103290b1616281770e49111e2838114884f17fc1234077827a086a005c0770015103e29586cc80eb14fc03a41798bfe05e20adc4af02b50fde2b6869c835f12bc0d743eb8056103a1eac6810d1d0e461c282c880e30bc40384375810a17ac29f864486e3183c248425f871e097a1a8c4cf0c750cbe2f58450861b118425f42f788c21512128c655058e094433c42cb9872330c1008cda82230bc406a8110845308a43d542c38bb20e4433e418d8e7a0632159c5b5008e114a0a7c14f026a05a2147c12d09e50256052809483f707ec1fb85371ab508a614183a8842735040f441b78a7a19820c5c3f30b6207ea071c66b065d035e09a82f6812b044408d80c5095a126a03bc3e107a901be323821a806f067401b806f16e605341198baf0a5a137c0cc89e50dfe13745d08bb70ab20fbc0b98095173201dc20c8ab900fe0bf408c80c5031a1b142f181c1061d02560ce803700de2dcc0cc89e50a7a13741198baf0dfe2e842ac887f1102020404a874f01ae04e43c340d7810205a40a7877880ef19bc0a6856f063e0e1c2ec8789084e09dc214842b05862ea459580e30c3e0872037c037033a08cc0cc89e5031214f43308ab9175e1bfc5d0855902aa21fc44084dd0ae22edc2a6866b0f4e2e6420c85d90bee1d3c34a80a100c201dc0378129026a008c0db80d7095e2ea201bc0370dfe062a0e0c1290cc5062e0c5852d0c9e00dc0cc819d042a0dbc4ed89e70d0219ac0a381c113a20d443c587ab0cee09ec2df85d9138e0f3c1f88370831700dc37f8037033206743c189e0806f06640ce8233006e27745ce818b172214f45d186810cd6084c5b6827b06a21eaa109c52d0c9e156c33080a1156204a42ec86a7051d062e327855b012a1e9c5b640958102136429684df0a7a15bc0a6866f0b660dd42ea879e8083071c0fc4037856614f42af8233033a13742b8854d03161d4401b864f061a084c20c85f70baa17640b983eb00fe0bf41148119023608ac04a82cb088e) (ReplayFast.packedGroup 6 0x54e530814594ba193c52f413f8f06159c1b78404812b134c0c94019828a008c0a9839a80230abc008819d033600dc3e140118022025409f87db03462162008c019023a0044157813f03ca1f7c4248751071211a20f2c13f042e0046157813f03ca147420881eb0a2a1acc1a5801083d70d341d781eb03460d543f5434d872e0e0c3ec41e5803204fc15785c10a5214d40f28d130fbe2204424887911060f3c22741e5855e00642e085350a7614a409f84c10c4a344c1e781e5069a21343ec8857072e0e921a6c3cf075e0e0c1d281eb83461f920f2c56b0fd622cc42988410da6223446084df0296185c215842f0f5a16ca09fc01902a204fc29e8444827f006404a82af02a214f427284c10b32164443486730d42219424d885d10c204fc2b884ad09ba135c3df885b09aa174209fc1e5079e1512010c1eb069a0fca008c4110022008409f86ed07c511e630b83df08410ebe1d78882857f193c2a04019901a1fec00c849b03461f5a00fc66b057e15ca00cc2af0ff602543fc80110042007c00c880108f20e0c1ca838f0e761fbc3f9842d10261fc424fc3df0a8911e640082af06aa204a0c1c57f0e72127c2b0845f0ad61064168867f030611e226ac0a910b912360f18cd4886f20d420c8832855f0abc04a88630a7a10dc4028151088b04742e04437833a21f2157c65d10f902ee1578780812b111404a84370175122e327835c886f122c0d1843689171a44246447d838e089a157c2af0b91115e0d28286888b02ec04a84450fce1a4422b4445834602ea1d7c1a30fd9025605d84c1075e0044010801f0032135404a81a3086e1bfc24d889d11422264245861a886f1f9c3f58563086d025626a81a30ac212bc22f863f09ba05d421583a30ad616dc3f3849b0d6e22bc26f84190cfe11f41e4872d0e72139c17d8095088916de2b0845f0c7e05d42b584370a7a00dc24d85710aa219ec45b85b7118119ee22f856b07ae116c33587ab02b619fc41c88010a73037c29c443788221fb43f583d70cd610dc08a87610fc919760d187e689ab115c246c1a503461ee424d87d50fa60a1c245c3d7086d115e0d287ce875f02ec44483af034a1f121d7c88f07ae1374619888d086e221211bc4d5016e08da197c3d701c5085e24587c28177085c3e1848b042e1f0c43e84c10022166400f85890a7a1a8443780bb1102126c25880a910f219741d7864f09ae31b210bc4c110fa220c197866b0d0e085c246845702a21bfc29e886d10de170421584af08be18a424c86171061123643e821710361f7c1cc88830cd611a626e8c3311020aec43c432f806e1fea10bc32f0f86085c3ef887d0a7a06dc01b87fb02a2170210bc32f0f8621f426084110dae21b410b886f11021e0c43c812d02dd085e26e887d082216642c48469095e22046198879042e19743278cfe891706843ef435d8d1a07241ae432f898203dc2088011082a007c19783af0ace1344245867b09190cbe20884130a76135c19743af90de02a4258888110fa104443685d110f2126c28a86b306960eba33dc60f017118fe34386831181130643884c103461f82097c52f025d1306260853d0cf6212c453849b114614b426f88ab10e2047442f845b0f56178c01986870ada15740ba8449014204a41878187034a11bc31f467b8a7a05441a785c08c7f1f1c10a8890898321c40ce87fc8937159435c41d7815a029c4b34045808a0d1c0eb43118856106422f84c10622126a227c389074910de2df864f0c7d0a4609e8290884b15ac257842b09be156420c842504e610dc24f872b04d2113a33cc53106c515a62ca86208a371ebc134857e86b70fec16640498092089a11dc07304760d6c28d890a86b701cc417882d033a289c37f808d04962c345828b0906b62ba458783d70d0e19ac0ad8ad906531374194435b961e2c3433586ff011a00dc5828a270496143c01283b3161203141e78ad90856117c379826a86670f743a5408d8ad20ccc1ad8073034a01cc0ce808d004a0f3c1bf890b121a135c4848c330c8b1514143408d80e60dbc47085131446289c2fd8a25011a28a41ca83548c1702a40c3435b866615a41ad807306de0694482890109ae24244858c33121a1cdc14344d989ae30ca1adc4d906de0ba4040863706b515a6580807315fa0ccc29e8aff033a28843508af90ad20f3c1eb802515cd15a6335855f0e8a151408a8adf15f61526323807686670ccc4d281a300e51426296864f0dd507f601f81fd02810cce199836f0a7601cc26b8c330ae2155c28481a3033a25fa284c1a3135a269c4d789a90e6e193c0e589a1023a267a199c33300e5113e260809580c202521e1c67107da056a185c19d144904ce099830a875f0084008813f089d0e460a58390835f10640d74047808e0f12191c1a1050d08ee0d189ac81a30ebc1d883228127024c14d849701a208ea036c04d005616ac21f841b020201b21b5c2070b8a11042d5860b0a910cde19b84ed06d5014610185c500a21bd2154c5c50ad101065e88041034627da020c56307862d640208b8b05521e8c17182c70c890f0e0ce8a731142227c0d283c312cd01065e88651071e01040ce8b79023a29ca020c34f0a1201045624509833a29cc284867917151426337858107a21e6c3d087a504ee133413685090ecd19e63378151004a18941e78b3105b6))))) (q (q (q (ReplayFast.packedGroup 6 0xcae1ef832a86d30da45b483d316390da61ec83d116410d861ef83dd122104360f182db02a205ac0868ccc86b3246c49c896d0ce211e2152c35905490d7e4cd82df04750386070850e86570f742708a2a864f017427d4323800e0dca18ec91d065a24ba18bc12901410c1e0d18a0a85d7068c466405f833a23c2003c527000e017a173c1a311b50a4e37e84a70f550a162ae8657088e1a7a140c3df07ba26c2129c6c709e508fe32381ca846306940ce88ee840b250c1e9891883c3069446c4049881601220e2c551031d03ae0d181a511b502be07380eb004500e601c80af03c2150201cc0af0a7e0714057803903c228145018205023a2722102c66b0ac626dc1ef81150ca227042dc87b304da0e0c236840c8107020c34d840b044d079e2688370838b02bc29f80af007207120f0c1a3015d07160d18a030346274c502868702ea26dc1ef845b0f560a0c1d481c90f6219ac2b183d50c0208b44e989b7140a05d411789a90d0e0f7c2b681a5050e137412582fb13f2033c08783db08be056c06282850526119c4f4819317d606fc1b483fe819f0bec05b823706de1392057c9e106ee00e45d689e1015e0c8c5d88bad175e18bc5a3868102f619ac2998b27049604745d284cf16de185c3d587ad07da052c1c481c904120b2407184c5156a17540f082fd019e043c1e186d9172a0234041847c819f0dbc3508b950a3a10ac0c78643018a0caa057c9e117622e043438b2709b605d43358baf0ac6033c31785bf00e61eac3d68283039208241d481e70d1e08b4324864d0c0202bc0ae832304960bec5d281bf172a056c0878237016e13920dfcd2106de1544087818f018a0f6a057cb27170208c45a3807309b62ec443b887307fe2dbc0a5838907220c742628ab50b8a0a0417c81c70d5232d436881be80f302a41434039807207142a081a3038900e60e280390a7d00760f682ef05d615dc2f285e7062e167411f801c807307142a181c5007218a422b403983461f8c3f28a051406274c4e4856d07ba158c34086e102ea0e0c3d587ad0f621ecc0d2828303920824136828707520f5420684dd0496037c17a825313f2046401c8117135202dc057810f0b9a117c0c7846702ee14342828079098a038c1028996838b2eb44f0852509fe2dbc193838902962ec4335856d17020cb427386b50d0e0c743d587ad04120d7c1b083070b8a072414185a3170205d443b887304fe2ebc2b1868f075217cc35486f10dce0684143824b01be0bd45d281c508f613e4173845f17ce112227fc4ff13c101c60e3866300fe01c43c281350aa515e6143862914f1154e05981108a870ecc22b45258a4a29722a0c19d130914fe0d18a008a4b06644f044cb89961d4a0fcc1c703f10f6e2b6845f0c2e1bf43d583db0f5d140e06f809489ff18a4191441b8c02106a0cac15701ca0652273c3e507a22ec2272cd5704f9136e1e983e7176107c61fa80d7062607c226ac3dd07be2c6a267cbaf175a2c9c5d28bb1090b185c31340b5816202d2236c2d7078226a21bbc19914b90c9e1d98322821f2e745e48bcb064e29b444a8893034627c40d2810f050e0ca4597432b8a8609aa193c19d1739087601b8286821f043c0ce8a6c821f115c08786130c2e08745e2410f912a224c0d189f10a7a0cac1698377165e037c087832686ef14f416d8ac1068301fc2cf432b834627c4340846d0a061ecc1a0868108da140c3d581c9050614f444a8893090a0cac5c481a5023a0a1c5bb82c506ee2d4a195c53d112a224c2b8855703ce0694250828706560b145a944858a7a2254449810f08ad11b61e783d7004a2e22222c485132500866ad8020826704cc0038672886f1be432044158b16166c21b43a18a7a111201cc1190072045a167c2cf05fa01e408c421d81c2132c254821d0aa611b2167c4150741007600e82ce8827104c20a84a50021024e2fa80928743104c1d08010803b187c0088618801f007400744a78ad61bba1d0c4cb094d093e26d82e8817302e4127425d8066061a127c24f196508be343822f07ce08a611485e8817309746558253197900be04883a1005d003600d800d0171093e1278ce0898304f40b344b7898212dc4be44c18336231425bc1990342237a242c9950832265a23dc5a90c19026e1be8362802f005c04d4469894a129c30980c5031a13fa232c53d0b3d113e37080fb81f61b62222c15102d10d96335836487170e2c21fc2db081910de359857904350e061c08991131e26621c0c381154a0e2455b43818702263c55444278b4e0844685441b814a12da095c13102562782208c19b1305101652f819b12a10fe60cd895287e7066453043e383b205a21d7c1a3131103a61fc80e8873f16b41cf852487430e8438943a58a2e1552176c10108e60bb2077c0ef17450e6e1ca8383142103be0208bce802b005400d80ee85db0bb421f8d4d0e7e11ea1b3c64f0edd0d0e0088413082a131c252861310861624619883d108220e433586810c4e14b4327855b0f561eb42f181c9099a13bc34486770c0217541618343086d0abe2ad82ae8157157c055434d8a5e177a1a5c53509090bb62d5841a84b7096c267428f8a5e0a3a051c0a3084d0b0e1b380108573119417641f98cc207e2157c52d0571085e29882c283d7020c2f741e580721a62055c4b1015501f629f807d02d1) (ReplayFast.packedGroup 6 0x12c1028151004a1784287813b079e031435084dd09ae131c0c586cf027a04544978923124a249c156890e822b158c0258651022a01044af896f0a62078418d825e840b0694619839d09ba135c26381a311ba234446a88cb11a61a0437083c30f5e231c134820507550b764a382dd164108fe1ef83d71365007e298801e811f023c1df40e587060e3c48e40898096232446e88d1071e19e2025c04700962f74025804708ae0224023804b007214f407288ad115e13742b88551033a29e4194823187fe108a044c04b008e02245af80e50462043c5bd8bdf0dc21a043d581c90db20f0458540898096011c0728b7b01122e341e8830309420a0c3d586e117bd0226025804708ae011c072804b16f608c408780390a7a13745ef8571033a0f7437086810aa229e43d9853901c209b45998bd3071604840448049177508c635180388097039429a8565034a30cc11884dd0d42012c49b896312ee25e410f8561047d0b460a88290846330cc0ce81a50a6a039426e86a109ae131c025893711de24ac4b1897712d625e44ad822107ba1a044a181210bc224620dfc6170a3611e2072c047037e03940d2819d0af103962b281bf046205741fd8629034a012c399815702761f343e780e484830fec0cb801102ba15942308c3302ae0a5c09d84d7082a03920cbc0ed0c3e131c0cb4231846608c2102c0c503c106fe0238205007214f40df86a1178d06fe023820517ba158c01c81551666067453c811d171a05d41e98683034a0a1c1258bd317be06fc0908bba840b0e740d2820504662462102c5650a6a15c40ce81a505a2047411984d7098e258c4a1820512f2256c120896a85a3137447742ad8d0204820efc1df0df209f20f0c45f03c10a960a881dd07c50a161d4841b0d1d09063438120845b0b6c50a41e1895e18420dec129067104be2b181ca8243185c28d86fc81bb2d0c2c08b668097068c0f04047808e06940ce80dd064a012c090853d025e0f8414286a104822ce45c78bcd12ee092c0ba868705262f62097c12100960c2a090c22d009703740d280470242012c152828512ee0374023812100960a941428131064a067412086ff04962f3459c8bd90c2e0b441bf8bc08097048406e8131064a06740d280470aba13ac2f088ef0dfe29bc26e82f50b0e121c53f8681037a0a14346852b08121e8c5338cf105c607d402584f508e633ca090c0dd033a06940d1840b025e281a06ec19d034a068c02380dd1256211c4228a3b13861bfc194824b0a7a04845ad41f982ea1a1c1494121962a185c5aa815102d604a4168837f169d03760fc819d034a011c116853d06260f8419188ef06e629fc5188a5108021bfc26e868114de03bc2b8829309fa02242a68a75144a0b6c09080dd05f607dc66781e3148e0ab40504323808e0c4c1f0822d0a7a06942ae81510d420c8c3e687cf12ee24644a189630d0205d41bb80a1027204d4149896b0723131c05781c5838a15c21bbc53d0d42258c48c83ff0922108c062855107b615c4263896a864714f435081510496137400885710aa2108c0c783ff018a1a541bf82c500c2221c44b88a5062314ac2578310862708b4185c53d033a0694023856d0aba137c18588ef06ee0dcc53f8a510dfe13743408a6f0ae2152c2a684cb14ea117c25384670f561c4419685b9074e291c333830102aa1a54293844d0516174a185c22d0a7a0694023856d0aba137c35082790f9a1f3c4bb894312c60d6c3408175126e1b843d58449094e11744b580ed0d5509e629e853909ba1cd2116c19d034a068c023855d09d623644c389d5140e092c0ba868707ae27ec13c89b90dfa1eac14181c9094e13241d483d513e626ac1168601019d09e60d281a311b21574023819d130e092c4fd89d507ae1a1c0ba8a0709d618a44e586e10f560a0c0e484a707520f544f9822d0c02033c1e441f9833a069413c830b03f225da185c04706160a9429e819d034a1a041c888ef0dfe137453780ef0ae2152c18986d907822892189c6810f3607540e785b9148e199c189815506450e4606b853d02f6047428786a10782011c34081a50722258c49b844f12110e4629e824b0682088c04480590046164c2cb884f1076225c415800f114a0b0631081e3015a185c62f42a5879e00941c84279861606740d281a3008e15b426f88d9130e26e4503824b023a05ec1ef868113f6272c13c86170dfa1eac3d687af0f660724160826d054a0f044d542a5849627ec16b86d9081a27cc10a836f0a3a14a44f5818f08560314152842e861706740d281a3008e102c29e85e1100a200c4778a7f042a1a0453784dd0ae2153c2a881f1148e1b843d581c90db20f04185440b91b20ecc4c3412f808e1a04097828507be26e20f3c56703cd0f861ef83d7163d090651d8a7f07220a120fcc0d714fe22e428781eb81b2008a0d8c663026a0bd403f8785036216ec08c801101a903be0fc807f05fa1e143c985f90231008e0a881dd049600440114047834606940ce8a0912f22a04120824b17b61bfc29e84eb16ca13745f185870cae03bc0a8816b06fe011a024c07f05fa07ac36b85eb0091011e2758bc3008e10642578cfe848314f445d88bd058907c618983f5048207c20ecc56b0d25008e0ec802302720e821c8c3df07c228c21bbc3d707c229421b9c17302ea29421b8c1a511e1)) (q (ReplayFast.packedGroup 6 0xa0408e898080bf0104001804b00be0694143854507be0f5c489405f80be000c025811d034a0a1c24f88e280bf000c02581a5050e0d842a2405d8306016e20385448083067402d8041034a011c29e897b150622fc46082c516cd016e1838041833a0234025805d0c9e06942ae804700be01d402d815502de1bfc0db80dd008205a450d4075817601d413c8a4b011e295203ac0bb0dfe010432783b3024228fc407866f0706022406b82af0726181c20c8129145229ac26e8075057102ee479893b0d9e17841c180bb128d017e046805d0346069446e805f076618a4070408d8096069402e808d022a04cc29e816f01ba056c52a40dd809614f402e80470496004406e87a305c60c5c3ad40dd8096193c2d280dd10ce0b120b7c53d128e056e18b816e8267023402e81a30096193c0d2855d0a5a137c46e805f137a276412581750d06056c1e989ff0f361e8c2b5849303b2112c17184c90082117427789af0ace134c05b8320822b012c327855d0a5a011c070836907fe14f408a866f070604341c980bb05ba04a452a886710d2055c15241159276292c59f88550922055c0f5410d87060432046c05d034a016c02580470a5a193c0d181150aba000c099853d024219bc1c180890eba0e4c3c581290bc61a8402083670c0e023406183c1147d04ce46e89bd139e1b0416b82db07060abc4d7899d082e1b5c11b84be80b70174025864f034a0d3c099853d023a055447986ff00b601040b4c3950b5e0a2c5354133823a017a08ac11502420e0c3ae879504da10341e783d9004a28d2090c93b14962cfc42a850f01ae07aa08ac9bd139e0e0c1ec810d868a1d72047c66f011d038602581a30d82273c4ec808f870602ea02fc1a3131501760238003009600e429e81a5050e00dc45a88b714fa0b145b1405781ae008a023c19d00ae011a02dca1b0cc2292a02bc1a500960e3c19280030cd6008414380390dfe137429e810f0ae215842a7855100ae12ec53d81cb06c61d142b98a450a620f3c1ef83d70f4205545328a2f149e128c040808f02d20c040de40578a7a15c42a886ff021e19ac0a8824b0a72108c0c783cf018a1d145ea8b3508be185c0df826b177a10a419880810565011e0238325078d011e02e804b0006069402b8a7d058e048c3d0874d066a0e3c19d81a90262157402d83250b0e14f454188f31022137435086bf008e0a7c02082510cda19a430386050c06151c5148481030e0bec3658475022a33c202ec04b0006069402b805b064a161c1c78151023a00942f083cf00ba14b42ae81310d760c0402f80e10dfe012c163874d04da0e3c19d81b90a7a000c26e85710a96153c1288021081a175410586670eae0b4c1fe807f009204cc113405f92f61b3c35f405d8a1e03142f0811d0a7a0694025838f00060a1c3518be116fa038426e804117ae15c42a5805d00922efc29881e106361a5a02ecb3716fa22d40a885c115960174086405b8caa19445f040578096000c01c81310caa0e3c19281430e1900862ae81310b61007e271858d0b2e1654339852700b6015c1da400383ba097c001801f034a012c0ce805f071e008414b8c330a6a137435084d7098e239448f8923048224942038927125e1a0c090890e8043012c02f8397072a0e3c0d28c330a6a159426e86a10c6a18e426b88c9118a10dc010805480bf017c0eec003052e007c1e3405f846630cc001801f034a14d42b2804b0d4218d431c84d7098e0bac341805f0042068c46e88d511a623441eb85310242038c46385d903de231205dc55b0175062e2098434805f095c017402b80560bb20c1c3550095056e2ad8780827f00a4213413782120792097c55d069904562d3825a81cb134c09f40898ab61422023c2bf008d021e257818280a3169c028401980c20b2a001cc3309ba000c0d2819d11e2068c156830a8007159429a80870936054409d80030f06144c0ee818b027a04dc20a80188007021c0a881a50096000c14880e48007007c0d28565010e054409d8c33095a14d402586a109ae131c0c58129027a000c49c894512f624b40ba83328007012c0018933127619e448e40038096000c4af8923022a255a001c56300961b3c36e8531011208140ba868307a21ac43dd87bd124e24bc18e842b08be04bc0ad80e30f561eb424c86490c9a17642eb80330506112410486150d52173c00183a8840b251c48f811587ba1d12044c93f0d622492043c1a51866012c0438383072e0c0a043cc3309ba06941738563003e069461984ad0a6a012c35084d7098e1b7417586cf02ea1a0c0d188cb0f6e1ed446988d111aa23741e881cf08be0f0c298842b025e038c3d587ad0932192432685d90bae0a0c0e484490412185435483a9010e000e28680030989017e0d18088803f06940258115023a081414b8233003e0e3c0ce88e4803f045408e81a500be0454102811d034a30cc2b2804b033a09a402584d711d6007c479430b833a230a102c233022a04740d2819d04090c0e26e88ca822b04541818233034a017a181c1a5186614d4025825f004a178428786d3079e031435084dd09ae131c4b2897b1236257430e896c84bf069461984dd05cd045608a825f055b012c0ce81a51866159426e88f30a6e04bc134c6470ca2087c472425f822a06740d28c3309ba08160d188c2822b069461985650a6a) (q (ReplayFast.packedGroup 6 0x2dca010c0570bc2000c51b8a43000617845308a630ce214f452f809b004214c452e8a570aca1d1a02bc00313ca279c4e38671137e278c04d80210a62278400fc4d913b5005e00b83c70006047451b811d000628b45318a5f0006047453085630ca200b43cd87a303aa0b8c24282c714b629742638c32802f007c00b404b8ca201c200bc0030096005c5218a4d14c6088451b401787fe1184211853d0aa215c40a885c109ba131c00b404b800627444df89c70442279a00fc003003e015c52f401f80b6007c03a400f8dfe000c119800e803f00941e781510a1e14f40bd80030d42007c007cbb516e22ecc00783b7009501d602d800313c5016e0bd805b0d4600942878151079e007c00187510e9e017c0388baf169600845b940718ac60a2202fc0030ea22d345ba8bb100430df4010401f89c60ec400f40578006290c5168a6114c6015c51b405d8006254c49089550ac61944025401f8a7a17042b28c3302761554263809f003e0f2a02dc00313ca26fc4da89c713ce015e2b1865107da012e3908658809304d418a858e808f183c1a8404188e60faa008c2fb016e0cfa007c55d0ac2043a005c72708ba03141354003833a012c020866b0006003c008853d009229ec296800b1492055402d86ff036e29c4050828b143204a4534839500ad002e0078049000629ec008800b008215b4025805b0dfe29c40238a5302ea1a1c22d87ab0cfe129c22e84cb14ed011e008805b001e0124023800314f6002c0258041147a035c406880900ba0b4c02f8a1900fe1e1406a84dd0231017e16f83c10475017651e80d707461bfc1ee83830a5a2034404880b100e19ac086840d0c96194c38c871b04ee075426681cf0b6619f434285c30d521b6c37d811f00ba2864383807100fe0bc43c28c870bf2044202ec383081a1c6c26686ff063e29a426e82f507820ba202dc00f06e201260d2804b00060104007800b0022178413c84570d46054429e894512ca05d4343845b0f56129c4b680ed031e154426385708023003c1d7800f0016012c00886290766037c3bb81a30496000c01c804b00821fa44e689fd13ae0f740ba868708b61eac3d984a704da27d420684d3042a0b4c08b851d016e02c40c7835f02ee0b3a008c0eb001f002c02580410006158c007853d002209e40248155036e016c1ca816b142a04a4018405b809206dc0aa853d0d02012c023800303061ffc4008a39142a13742b8828b0a9e154453281f10a6217641978a4e8093158c0258049030600c40e0839a80931bfc29e86810096011c0018a450ffe200451c810f09ba0bd437081b10f561eb450a81c9099a1b6418f8a2314ca02043b28305029e036a008c0410096004402d800308ad00460018010806314b432782528023060c22b400f80960104001805d0071002e023800b006214f4024800f146620fc58b83430589003e01880490dfe14f4005804b008219ac023800309ba15c40078a7b147a29c429680ef14320e54008815501420a2c0948a6900af17643c6840e8023002c01880490a7a13742b8800f0dfe011c51e80ef1432012c1ca854b0082100c1938a48801f154402083df0dfe14f4023800302a2092c2118223031e0044062800f023a015c34a837f058a0184445889b11520c44458405796c22d045ae81f916ad003e062824b0dfe14f402080470006012c1ff80570682035c02c83c1004608ec2c98597113622a44288823001e0b0202bc3df0dfe19ac59e8b6116ba2d5c1c1852d0c2e09d422f81bf0baa09ac5a8842901021b7a024c00b00ae00c4005804906e214f4020856d0006012c08e86a1034a0a1c4b289450a5a157405081750d0e116c09487ab0066178c33f86af030d0126018800b06e214f402580410cd6011c00181510922170435080c5034a24b43e8893912ca0e0c02484c70ae2017c2a880af0846035c1ff405f9272054409c8785074201f402c88fd086617f42f681e318b6061464f404992720f7c4b683590c2e117c0df87ad04d62574104851101e20b2447e4031801600c40d189ba806300c4005804900820f7c26e80030072157426f804b0cd615b40d18989023a092c4eb89fd02ea1a1c22d822f05261eac11d89f50892159c30780b70f1d012602083df0062012c00180390a5a002c3358047034627144c489cd04960e0c4fe827508f217543d9826d009210344cd82d305ae08ec0e3808313da06fc4fa860f016e033c1e0817903cd015e0d2891a806303ac005c04100be01d429e85630096011c00184dd0ae2154400581b70062092c2118011079e15142df87b304da015c0248837058a2c4a02bc223036e2a8440e8159004501261ca843e8063012c01881830a8a0e541ef8a0e806328bc50a83df072a0b6c01885be8017137429e85710aa21bfc02483ff0846002c2a285bf145e291451c87b3070603bc1368056809301242a283cf004a0caa024c4dd0dfe14f434084d50b7e1eac3d981c904da0f543008049145e291451c838301de015e116840c8093137429e85710aa2152c37f824b0a1e088c024883700ae2c4a024c4d5011e103416981510b820b6c0448049049e07d440e8aa101ae02ca044c08f02a21354044808c811f0e541c18341154d023620682d305b618ec2ea80e30a620d0455e4089877a149c2e585690ce501d6001804b0072068c2a283df047e) (ReplayFast.packedGroup 6 0x18dc31c8027005e01b447b80c1020e31da060c6330c6e18e4013802f05fe01b404bc0ff11ed01b60398211043201b463b8c7b020e0142036c21904220bfc039806d198a03fc028c95112a625542ec86070cd625244a58455083e105c15782868097014404b80c101d6040447b820d0376012a075cc4f04c2325a060cd0304c2319a025c101092e25444a989551242253418684c3129602444a480e10abe14c409e804a812f31e46618c57198e125c0808475129a0c344a5405184fe170c06088f7012e047c15380eb0b4e014407c8c9104c2313207cc443020a1774624876b009e084a028c8f7157201b407c8c6918ba181c0288ab108721a8c02b40eb81d631dc0828c4681d701b407c8c54812f025c12a825718a201b463440c18422081c04b80c100da31cc1538c70818332b41538018812f025c0368c4704b231ea04bcc5504b23312036c101092e110c4a684c3129100be01386390c6e18cc315802f1a8601146a4821b08aa04c408480971a1232646528d0102c201b204bc219088633e45ca8b970c9e2e62017c02f05ea009c31c86370c6618ac0908c3302620b8409980eb0027025c0518013036a0394060413380e61c7c6848257199104c655c8ab715762ad412286270ab61c82090c02f022318e4089402f804e18e431b862b005e350c0228d490436115404881090202327463785b5191a13b45ca41099a0a341c67b82190489024647b895112a6255414389490cd61a042958352805f009c17f80730c7218dc319862b005e02440838c92812318ac31986370c7201cc17f80ff005f23dc4a8895312aa0b84313866b054e1eb4266802f1a12332412b8cec805f086410885d90b92332c4a482870c0e115420f894a804f18e431b86330c560bbc17d827104ca09bc0018027005e04844a8895312aa189c3d581c9012103ae6768211196102464a989550d02158c11a806398660a1a017cc991926314c63e8105042223da013c24d004e047c47b895112a624544aa800f021219ac34083c1026224f415181750451009e013829b1536245408080f918aa08446334027804e245414a8130804f009c6478105189d009e2fa81ad0b8603ac6488c4d18ee16840138091042200bc09f811110322ae455d82e505321b2c33586810b7e018c6a8817109021eac11c83090c92120a075c443020a311c10880ea826323dc4a8891512aa185c4a684c30956252428c85230a42147c2ec80071901048608080f918d5047e08f8c610202312a08fc0f9020a320a084c207040232ba05ec1090a0d006e3e0894d03160bdc00d80bc8027160c2c2801303ed045e0018914822b254c0348b9881ff03fc08180008223169c10885db027d04364f3838916e9004e009824680af015c4c840eb8b4e03ac09f40f18356170c2f885c705521b54274847f0c921822077c2670af903ae36884890e1103362958424819704f41a540c781961c3c06380cd1299032e4748a5b019628b2071c55f07a9038602b88ce81bb0fa44e840ad814e02b44b240db86920d1c0fd40d58cd61a0424540cf800615842b18ba081772ecc01b8a6081671c5c52c40af94be02cc5098387148501d643f8881004a143c0a885e1079e02bc5958075175102de2df865914be04745b840b38d0229741b28a5e816315743ad874d02460cd43d081870a8e08d204ec1750ac60cb41f287ab00660a0c0e48285030d007e17d823706de183c05b81e7003e355c13e846301be027204fc9e10c9e278a033c00300ce290a04dc0030822233a04cc5150a6a15940d9408f8332297a044c1e318b1020e1bc836680bf000c05380ad1295005e00180a7015a255437f8ba2801f003c12683cc801f005c0cc800e80971a0410d80990c8e08943d0401f85f602dc3bf400f802e003c0018b49006e066c490400f800601cc007805f003e012c5d9807f806e0fe2025c3c70d02158c001807302e615bc0cd804b076e15cc3cd87a309ee0b8c351806b09be04c416384f50896061c2378b9e80d708745d6404b800608cc4a8866b009619441e783f10ae624543cd87a105de075426686270c2608f40f688f7042e13644a4401f800627944f185630d0219ac02586510d1a051c1e783f10f361e8c3d089d1136a075417184cd05de189c163861313c208f40f689910e62007a032cb71006e24c2007c00300be01945b889e307de066c007895080cb000c01b806500960fbc033c19b1261019600183f880bf000c5da805d806e1c5202bc05711ee01ac4a4405780ce01945574017802e015c0018a3714c2298c3178a5e80af015c08e83c680b708cc046405782be000c02b803902860edc2c3812d051e328c091838d0f42017c2b981f280af000c03f805d00ae016c119808880b7000c317805a80bb000c02e83b30112017403f83b30006020c046c1a112a1020e001862f0105017603f800304660174044c1a112410176001805d16e218bc5b9405d81120fb402e408980062ca43178b2a80bb0684001805d12a1020e0d0895280ff000c03ec1a1186613744aa40758c2e12c4065849c804307644ee4017802e000c0394017802e0f1c01083f50006047451b8a6114c6297c340866b0ca215cc3cd87a30f42075417184cd0a020b1c3098a5d05de08f40f68a13042e136452b402180420f1a02bc003170a015c5a5405b970608845b840578442)))) (q (q (ReplayFast.packedGroup 6 0xbf417a82fb04962adc5948027079204745b88059070a1232003c003000218e431b86330c56001c2328c33002a0be417d8271001a0024009401588ca30cc01c83c9023a1d4400a801b05fa042c00489e7021a0aea00dc11d0ea230cc01c801b0027004c4aa401b8ab6193c29684df0ada035401682530f361e8c3d081d505c613342df84ef0b920f3c20b81631a2611544ed8149087609ca00ac9e5176e2dcc1c4800d05fa0bd4125805915722cac5d481e30051002601c855b0c9e14b401680d50f460b8c277841708aa123c00c828d0889001e00180010c7218dc319862b1866001c17e80bb006e298c509815314ba19ac34085630a5a0d74018801b025204b41b68982800f30cc02080f30012005426184bd007e14f4003403f878a0504022807305f209c41378091096e006401f8c41180e310c6078c1b0be204ac1cf40458072012c5db89e703ae0112025c68b0072003438086810c9e156c12487a305c613bc0cd80b2801b00344a9404198660ac415a82ab05e60bbc1e483cd00e6010429e85710a9e154409283be808300e401a87010082279c0538045825a02c2020c55b0c9e14b4335868101aa09243d187a105c6133427785c9082e11542bd8019070100d61f989e4805f19144a9402b93ce27942a289e08053185c66a4005800a0642003c5710a9a1df425240058a3a15c2000c00105fa0be400183c9000a2544003850f0336297a003c02912a1001600082f90c720bf41798003079a0f24002850f000e00ac382853d1866059c2b881290aae00c40cd8a5c8057066c5304007822e254c4aa88e907e201c4323864f00ee0a1a002c00105f218e417e82f300060f2400280071866064c01c83cf001a193c03880138342279a006c1a113c9001e0d0809a800b045c4a98955119e1c0415b893107120fb42ff80628003000c31c800115762ae42b18ab718662ad40188129025a059c4c840018c5618cc31b8639001a00140038001002630040158c3302060242015c0011886300424b8d1902062532009c00705de003431c80010c5618cc31b8005005630cc048802f002601140b38019172e12d45cf402f861a1a8429e8019172e12cc5d340198bb200641cc89da8027004c039402b800e0bbc0068639000218ac3198637000a11546a4807306de004e05f805f17de2fd45f6820f02060142003c62b0c6618dc31c800d000a0bfc1388265000e310c61c8c0117e6307c07e829b022d001e31586330c6e18e4006800505fe09bc1328007186602440098b2917f6003c1e0840107fe05740e2853d005306844f140138bb22c8c5cd8b9900322fec33a83cf00e1001e68c853b08b2148c290851f000e004c0e280c680272fe41018bf6800b0bd417d80131a8601146a48005043611541e483cd067a00bc0018073005600a4098402f9882301c61b8c451856309c2d5803508e60cda00dc5d9006e295a009c2fb05ea000c1e480730026006c0148c330261004e0398c41181e3004130825717e6307c1d68013186630c460b829d009d006e00d802b822630cc0158bb3005e092c15b850f004e2dc44f18385185900be5d68b97176a2ca452f83f10332278c37f853d0d2a19945cf84030d8500ae2ec80370032295c15b876c8037346429d86df0a46148428f800705c2009c39380370035009e1218b288037296c53186171459003600180270c7218dc319802f001a350c0228d490436115400d8091005600fc55c8ab715762ad455785310ab6035201fc11500d22e545cd804d172d00ae0158245155e110c2208cfe805701a410c80188037352422a80451a86086c07b82f50052006c027802b191e0a6c1508ce904c6336a015cd491a8600ac64b8c9b191616a4020402b9a920a6c15082a30056098c0ed83ad19ad00ae675802b19cd006e6a482190032110c2208cf480332e545cd8b9706aa2e62006c02f004e01cc31c86370c6618ac00682f5003630cc0148019009e012c14d82a3007e33a467e83ad0e39012e63c8c970402095c6408013190900fe17a804f0052012c14d82a1041a00fc671404f96522cb45958b27009b156c29680d4807f004c01f8cdd00563362025ccc70056330401f8caf05362ca45968b2b164e19ac2ad864f0bed00fe02180ef0146161407281d080532adc54d8abb006e185c509824b156500661088219197208641088c75088603dc24b84b90e821b2410c8c33079200640c4824b023a069c5d48ba7174a1d4415d40198792125c2218219042230cc07b80bb003215342548763174e0d545d2401b8222003200cc4430746013424b809300320a8c5918d191649006665580a3075a0eec1dc8be90aa90036017802700e618e431b86330c560bfc025802900322ae400d8c8f1a0600343038ab0803718ac31986370c72009c01780290032041c47b401980e60bfc025803f0036340c661801904ae0a9c674403f98f2325c100825719020a9c642401b8202125c00d894d008600fc2618515012100a631586330c6e18e40138073005e0bfc13f85c300da206440a8ab911ee030401485a7012e015c64885f104ae181c64182a718fe013c0f4836b01e21b546448c9509e211fc2de81c30c7a0c9432f405788862abc68c8ab309620dbc558400d91ee205c209830d1566032450986a300ae115429d84590086148c21883c9001a05fc07440c18c66) (q (ReplayFast.packedGroup 6 0x15d426b86390c6a00c200bc75f001e158c01c84df0a5a09243cd87a303aa0b8c14689e70fbe1f744e8802b0cd6035400c862702ea17a41e785d50c2626d4314801d032e0bbc04589df008e0082009c00f03121a8c1688013004a0f041e78073002e2ec408786810069005e3278071002e009c05840138d4614f400785630ebe004c5d88875170221e4087866b02ea006c02480a106b61c940948b27050e17a4054825d0f55006e007875f00262e040ba86a3021e21e443a8bb10a7a158c5b7832d0f5600cc0618129026a061c39280788027010c12440118ac600240008061001e2ed4340801113c606844a8824b04662e9c0098039173e137c297812d006e05d40c08b8300360f0408e83b3172e01cc5b88b290bf6181c0a5867107da2adc24a838502c900de09684df0d02158c0ec86bd0e861e6c0c3812f08ee0f52008cbb50d02003c004818900020b443518bad173e004401283c1079e01cc01ac0fb016d00463518b9f02a214f45da868110fa21ec0078563170605d4008804901420d6c166803b16520f3c1498391174d00465c184df173e2ed4340856d16e20f9419687ab0392129c22483d5174e11c423584c70496039c0e286e901da0ffc6324009801e0114004815f006a298c01f80390a6a159402640098022011400080351306298c04086ff0082002201ac011006e0112008c045000200440af819914c600fc01c85350aca15d461986a109ae18e431a80db006301540454011802200d44c18297006a298c00889830a7a0114018803c806b1c5400880450136066c29e829700d600c60508129000d004602280010ea200444c18a630a7a00c42b2821f027a196c350809880631a042b68a430ac6051401e80af00e21a3426f852d06aa0354042879b0f460d5c01880348023011404d819b12aa0044017854900e10116007808f00021014022856313c6297c5da853d02aa020437f80410ade05cc340816b172e2e7c5d681290a56106426f830f0e861d34091844b066a1e840c3847101c5011604784dd13c6297c5b88bb50a7a020437f804102e60fbc0a6827b0ce21a045cb8b9f0ae22eb43d5852b0a9a137c25383f7174e10a423440438f460b8c013875a80831bfc04080ca807b000c52e40358006295a018c27305c61b8a014c2150a3a134c2b3824b0a0602540698191017a00f407a40278252030a00cc9d1065a271a008c8e912aa0fbc49840018002000c0088bb3176a006429e846514be05cc0cd869512a2019426e811907de09ec0a680c5031900665d9800f0032009c02d89e2804f2e7c4f18563176a1a045d6812d0332297c0d0895109ba046c08c824b018a037c5d38b29004e021c5cb802917060f0408e807303fa17ec5b88ab7070a0b54650402982ea012a00cc9e309a230cc009c567176a2ecc3408bad09be14bc0cc8a5f002602345da824b023a0ecc6908ba716e2009c3528b9680270f240d0801f12a1004600180010026004400c8ba308ca279c014807d007100a65db804509ae00c45cd40198026119401480010006004401a80190aca003c06d82331866135c31a81a1129208ac07088f70732176461540298002000c00880350032159400780db002608cc340866b13ba233c61984ad098e18c431a89df08be142c4da8041078201cc01486d880831f7c3ee85650a6a0f244e88043138e05741fd862d0e660654020899080871a041f2809d00de01c200cc68100720064003824909ae04b43d189dd13b60b8c1b3404183be0af40ff40358026000c23280350022000c067800f174219ac009800113ca01045c283c1001a047426e811b0232092c1d98b730bf203145d48b2b0296010c22f83ed0c2e03341358b99085214ec2294041801a13741258ba902ea1a1c0208b73023218a40628b2b00970f9c1ed404182ea1a1c196800d0f56092c2538ba88023000c00084d10d4600445db89e70082011609680b10342029408d89548023012c00986a309a2000c00080111866006634080390a5a193c2ad8007049203543d185d505c613bc20b8455003204b44ed843d132100463518011001d00d601c801584660032008c01516e6003408e8011079100564f2887f09a20e2400686a10236046406c80110a2e147405a8073079205f40ab8319024e03441d683470171004e0018015002601745314013802600d4260800e806b00b429e803514b2054c52e85630ae6001c3d1812905c605b43b480af082e0dd405940358a7a00dc34a819b00ce0fbc017402d80fe2982009c01314c600b44f34013806a004c29a8565008a260c026c1a10ef61c02022c199006e026a009c6810072137c01f855b0492260c4ee879b001e05cc0ec8013098e277a00ac0030d460054022802d14c50116022801480971344161862308250116268803f008330cc01c403f87e604b4003401589a2260c0078c330027279c4f286810ac600e4015809f002a004c29680d504920fbc2ea87a3138e0b8c21684ef1322105c22a80188063193c1b385e302461e2c3d0841d04922dd408e875e805b067c01b8954801300dc05d8a5714ba2964340800880530dec055401b8ab206ba00ac9b507e200aa009c0dd005500260418248800f14b4327855b04a500063158001018a000c0038bb3176a1a04004853d08ca297c0b9869516e20fbc0e6814d031900264f1808f011a) (ReplayFast.packedGroup 3 0xb6403d8ab905fe016404440098d462e840678baf0a7a2edc335800f10fe22045c28175001201241ad80a1059a2cac09483cf0bd21ec427b87250c1600ba004cbb7170a1a1c0a8853d16e60cb43d584a71752131c2b881c50aa203b41184007800a00b45d94005801200440078013002e00141198019001200440098017073a00162b180390a5a193c00d800701aa01c42b9812d0baa0f3c3d182e3000a13bc4ee84170832276c26b853b08a2148c689401b8c9e279c14685e3023a1e2c20e8b74800b13442b380390c9e05ec03883cf0009005e00480110026003c00083c9002e08cc1ce80199866159406d85350002))) (q (ReplayFast.packedGroup 2 0x2e0028bb30012001c5db866b10fe22040008567001e05ec008824b1a4200a41d986a117522e641e783b1165614741d2842b0c2e002a008c00500120032007c3c9003e0032004c00517662edc335800f10fe000400382d10d462e8400485e10a1e04741e080d71656014c09b8b7300e6008c056895300ea) (q (ReplayFast.packedGroup 1 0x4b40058ba1001e2e14006824b023a0ecc5d48b731656185c1c4814b07da05940e98420801f05d4343800d04962ea425387ab065a17a45b986291655) (ReplayFast.packedGroup 0 0x18005001200540038005176600244f28533176e19ac00080610072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21116 : (runProg 6 (evenMask 217) (s21116,get4 s21116 0) p21116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
  have good : Claims4 f s21116 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R Z5044 u124 124),Z992,Z992⟩,⟨(R (R Z1622 u96 96) u127 127),Z6743,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,Z2734⟩,⟨⟨Z185,(R (R Z4584 u96 96) u126 126),Z185,Z185⟩,⟨Z1149,(R (R Z5311 u124 124) u127 127),Z1149,Z1149⟩,⟨Z1979,Z7090,Z1979,Z1979⟩,(R u45 Z3108 45)⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨Z1254,(R Z5480 u127 127),Z1254,Z1254⟩,⟨Z2205,Z7824,Z2205,Z2205⟩,Z3570⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4923,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1419,(R Z5711 u96 96),Z1419,Z1419⟩,(R u49 Z2505 49),Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4304 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z5213,Z1028,Z1028⟩,⟨Z1779,Z6815,Z1779,Z1779⟩,(R Z2839 u127 127)⟩,⟨⟨(R u65 Z237 65),(R Z4648 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5346,Z1167,Z1167⟩,⟨Z2022,(R Z7228 u92 92),Z2022,Z2022⟩,Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4828 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,(R Z5541 u127 127),Z1305,Z1305⟩,(R u107 Z2238 107),Z3632⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4955,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1439,(R (R Z5766 u96 96) u126 126),Z1439,Z1439⟩,(R u49 Z2523 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z1853,Z6874,Z1853,Z1853⟩,Z2916⟩,⟨⟨(R Z298 u78 78),(R (R Z4732 u126 126) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1188,Z5391,Z1188,Z1188⟩,⟨(R u112 Z2080 112),Z7469,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3456⟩,⟨⟨(R Z507 u78 78),Z4853,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1340 94),(R Z5606 u126 126),(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u45 Z2300 45),Z3692⟩,⟨⟨Z906,Z4985,Z906,Z906⟩,⟨(R u94 Z1550 94),(R (R Z5814 u124 124) u126 126),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2558 113),(R Z4010 u96 96)⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z1114,(R (R Z5275 u96 96) u126 126),Z1114,Z1114⟩,⟨(R u109 Z1918 109),Z6965,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z335,Z4769,Z335,Z335⟩,⟨Z1222,Z5435,Z1222,Z1222⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7568 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3521⟩,⟨⟨(R u16 Z576 16),Z4877,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1385,(R Z5641 u126 126),Z1385,Z1385⟩,(R u45 (R u14 Z2338 14) 45),Z3756⟩,⟨⟨Z936,(R Z5015 u96 96),Z936,Z936⟩,⟨Z1582,(R (R Z5862 u126 126) u127 127),Z1582,Z1582⟩,(R Z2653 u56 56),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4246 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R (R Z5055 u124 124) u127 127),Z1000,Z1000⟩,⟨(R u16 Z1633 16),Z6779,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R Z2755 u56 56)⟩,⟨⟨Z190,(R Z4612 u124 124),Z190,Z190⟩,⟨Z1154,Z5315,Z1154,Z1154⟩,⟨Z1989,Z7152,Z1989,Z1989⟩,(R Z3179 u64 64)⟩,⟨⟨Z380,(R Z4810 u124 124),Z380,Z380⟩,⟨Z1273,(R Z5492 u126 126),Z1273,Z1273⟩,⟨(R u43 Z2214 43),Z7843,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3582⟩,⟨⟨Z724,(R Z4935 u126 126),Z724,Z724⟩,⟨Z1423,Z5726,Z1423,Z1423⟩,(R u113 Z2509 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4338,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u92 92),(R Z5221 u127 127),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1784,(R Z6842 u92 92),Z1784,Z1784⟩,(R u120 Z2873 120)⟩,⟨⟨(R u14 Z262 14),(R Z4666 u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1176,(R Z5360 u124 124),Z1176,Z1176⟩,⟨(R Z2046 u111 111),Z7405,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3328⟩,⟨⟨Z459,Z4832,Z459,Z459⟩,⟨Z1310,(R (R Z5548 u96 96) u124 124),Z1310,Z1310⟩,Z2242,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1490 u30 30),(R (R Z5772 u96 96) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2527 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4476 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R Z5256 u126 126),Z1093,Z1093⟩,⟨Z1862,Z6887,Z1862,Z1862⟩,Z2947⟩,⟨⟨Z309,Z4738,Z309,Z309⟩,⟨Z1192,(R Z5405 u124 124),Z1192,Z1192⟩,⟨(R u112 Z2084 112),Z7480,(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3472⟩,⟨⟨Z512,(R Z4859 u96 96),Z512,Z512⟩,⟨(R u94 Z1351 94),(R (R Z5614 u96 96) u124 124),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u45 Z2312 45),Z3712⟩,⟨⟨Z921,Z4996,Z921,Z921⟩,⟨(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R Z5826 u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2605 113),Z4026⟩⟩,⟨⟨⟨Z160,(R Z4552 u127 127),Z160,Z160⟩,⟨(R u94 Z1126 94),(R Z5283 u126 126),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1943,Z7023,Z1943,Z1943⟩,(R u43 Z3002 43)⟩,⟨⟨Z343,(R Z4774 u96 96),Z343,Z343⟩,⟨(R Z1227 u56 56),(R Z5462 u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7618,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3540⟩,⟨⟨(R Z613 u80 80),Z4883,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,(R Z5662 u127 127),Z1403,Z1403⟩,(R u109 Z2360 109),Z3774⟩,⟨⟨Z959,Z5023,Z959,Z959⟩,⟨Z1588,Z6318,Z1588,Z1588⟩,Z2670,(R Z4114 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4251 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z5196,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6790,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z200 1),Z4624,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1159,Z5320,Z1159,Z1159⟩,⟨Z1993,Z7159,Z1993,Z1993⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4814,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1279,(R Z5511 u96 96),Z1279,Z1279⟩,(R u43 Z2223 43),Z3595⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4942 u96 96),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1428,(R Z5753 u96 96),Z1428,Z1428⟩,(R u113 Z2513 113),Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4384 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1057,(R Z5232 u124 124),Z1057,Z1057⟩,⟨(R u107 Z1819 107),Z6858,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z277,(R Z4686 u126 126),Z277,Z277⟩,⟨Z1180,(R Z5374 u96 96),Z1180,Z1180⟩,⟨Z2053,Z7420,Z2053,Z2053⟩,Z3388⟩,⟨⟨(R u14 Z478 14),(R Z4839 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1317,(R Z5565 u127 127),Z1317,Z1317⟩,(R u43 Z2250 43),Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1496 94),(R (R Z5778 u96 96) u127 127),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u49 Z2531 49),Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4506 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,(R Z5265 u124 124),Z1098,Z1098⟩,⟨Z1884,Z6897,Z1884,Z1884⟩,Z2959⟩,⟨⟨Z323,Z4742,Z323,Z323⟩,⟨Z1199,Z5418,Z1199,Z1199⟩,⟨(R u120 (R u112 Z2089 112) 120),(R Z7523 u92 92),(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩,Z3496⟩,⟨⟨(R u107 Z545 107),(R (R Z4865 u96 96) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1361,(R Z5623 u126 126),Z1361,Z1361⟩,(R u109 Z2317 109),Z3718⟩,⟨⟨Z927,(R Z5002 u96 96),Z927,Z927⟩,⟨Z1573,(R (R Z5837 u126 126) u127 127),Z1573,Z1573⟩,(R u113 Z2616 113),(R Z4042 u126 126)⟩⟩,⟨⟨⟨Z173,(R Z4564 u96 96),Z173,Z173⟩,⟨(R u94 Z1135 94),(R Z5290 u126 126),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1953,Z7068,Z1953,Z1953⟩,(R u43 Z3018 43)⟩,⟨⟨Z349,(R Z4782 u126 126),Z349,Z349⟩,⟨Z1233,(R Z5467 u96 96),Z1233,Z1233⟩,⟨Z2177,Z7676,Z2177,Z2177⟩,Z3551⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4891 u124 124),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5669 u96 96) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3797⟩,⟨⟨Z979,Z5030,Z979,Z979⟩,⟨Z1592,Z6725,Z1592,Z1592⟩,(R u49 Z2682 49),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4275 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R Z5206 u126 126),Z1009,Z1009⟩,⟨Z1742,Z6803,Z1742,Z1742⟩,(R u120 Z2817 120)⟩,⟨⟨(R u65 Z227 65),(R Z4640 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1163,(R Z5326 u127 127),Z1163,Z1163⟩,⟨Z2017,Z7164,Z2017,Z2017⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z404 u80 80),(R Z4823 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1286,(R Z5522 u96 96),Z1286,Z1286⟩,(R u107 Z2228 107),Z3614⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4949 u124 124),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1433,(R (R Z5759 u96 96) u126 126),Z1433,Z1433⟩,(R u113 Z2518 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z5241,Z1067,Z1067⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z4722 u124 124) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1184,(R (R Z5380 u96 96) u126 126),Z1184,Z1184⟩,⟨(R (R Z2074 u48 48) u56 56),(R Z7447 u92 92),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,Z3433⟩,⟨⟨Z499,(R Z4847 u126 126),Z499,Z499⟩,⟨(R Z1330 u30 30),(R (R Z5584 u124 124) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u107 Z2272 107),Z3682⟩,⟨⟨Z883,(R Z4976 u124 124),Z883,Z883⟩,⟨(R u94 Z1500 94),(R Z5795 u127 127),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u113 Z2553 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,(R Z5269 u96 96),Z1105,Z1105⟩,⟨Z1888,Z6947,Z1888,Z1888⟩,Z2970⟩,⟨⟨Z331,(R Z4748 u124 124),Z331,Z331⟩,⟨Z1204,(R Z5429 u126 126),Z1204,Z1204⟩,⟨(R u112 Z2093 112),Z7547,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3503⟩,⟨⟨(R u107 Z554 107),Z4870,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1368,(R Z5631 u127 127),Z1368,Z1368⟩,(R u45 Z2334 45),Z3733⟩,⟨⟨Z931,(R Z5011 u127 127),Z931,Z931⟩,⟨Z1577,(R (R Z5850 u124 124) u126 126),Z1577,Z1577⟩,Z2648,Z4076⟩⟩,⟨⟨⟨Z179,(R Z4568 u96 96),Z179,Z179⟩,⟨Z1140,(R Z5300 u124 124),Z1140,Z1140⟩,⟨Z1965,Z7077,Z1965,Z1965⟩,(R Z3074 u64 64)⟩,⟨⟨Z354,Z4793,Z354,Z354⟩,⟨(R u120 Z1240 120),Z5473,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2201,(R Z7766 u92 92),Z2201,Z2201⟩,Z3559⟩,⟨⟨(R u109 Z659 109),(R (R Z4902 u124 124) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R Z5686 u127 127),Z1415,Z1415⟩,(R u49 Z2493 49),Z3813⟩,⟨⟨Z988,Z5036,Z988,Z988⟩,⟨Z1612,Z6734,Z1612,Z1612⟩,(R u113 Z2714 113),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4242 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,(R Z5045 u126 126),Z993,Z993⟩,⟨(R (R Z1623 u96 96) u127 127),Z6745,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,Z2742⟩,⟨⟨Z186,(R (R Z4588 u96 96) u127 127),Z186,Z186⟩,⟨Z1150,(R (R Z5312 u126 126) u127 127),Z1150,Z1150⟩,⟨Z1986,Z7101,Z1986,Z1986⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z362 16),(R Z4803 u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1255,(R Z5485 u124 124),Z1255,Z1255⟩,⟨Z2206,Z7833,Z2206,Z2206⟩,Z3572⟩,⟨⟨(R u14 Z676 14),(R Z4927 u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1420,(R (R Z5714 u96 96) u124 124),Z1420,Z1420⟩,(R u113 Z2506 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1036 u92 92),Z5216,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1780,Z6823,Z1780,Z1780⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R Z5349 u124 124),Z1168,Z1168⟩,⟨Z2041,(R Z7255 u92 92),Z2041,Z2041⟩,Z3320⟩,⟨⟨(R u65 Z440 65),Z4829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R Z5542 u96 96),Z1306,Z1306⟩,(R u107 Z2239 107),Z3633⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4956 u96 96),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1466,(R (R Z5767 u96 96) u127 127),Z1466,Z1466⟩,(R u49 Z2524 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4420 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1089,(R Z5248 u96 96),Z1089,Z1089⟩,⟨Z1856,Z6875,Z1856,Z1856⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z299 u78 78),Z4734,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1189,(R Z5394 u124 124),Z1189,Z1189⟩,⟨(R u120 Z2081 120),Z7474,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3458⟩,⟨⟨(R Z508 u78 78),(R Z4856 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,(R Z5607 u127 127),Z1342,Z1342⟩,(R u45 Z2306 45),Z3707⟩,⟨⟨Z907,(R Z4988 u124 124),Z907,Z907⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R Z5815 u124 124) u127 127),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R u49 Z2576 49),(R Z4012 u96 96)⟩⟩,⟨⟨⟨Z148,(R Z4544 u124 124),Z148,Z148⟩,⟨Z1122,(R (R Z5276 u96 96) u127 127),Z1122,Z1122⟩,⟨(R u109 Z1924 109),(R Z6996 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z336,Z4770,Z336,Z336⟩,⟨(R Z1223 u56 56),(R Z5444 u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7592 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3522⟩,⟨⟨(R u16 Z577 16),(R Z4880 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1397,(R Z5642 u127 127),Z1397,Z1397⟩,(R u45 (R u14 Z2339 14) 45),Z3763⟩,⟨⟨Z941,(R (R Z5018 u96 96) u124 124),Z941,Z941⟩,⟨Z1583,(R (R (R Z5872 u124 124) u126 126) u127 127),Z1583,Z1583⟩,(R Z2654 u56 56),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4247 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R (R Z5056 u126 126) u127 127),Z1002,Z1002⟩,⟨(R u16 Z1642 16),Z6781,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R Z2757 u56 56)⟩,⟨⟨Z192,(R Z4614 u126 126),Z192,Z192⟩,⟨Z1155,Z5316,Z1155,Z1155⟩,⟨Z1990,Z7153,Z1990,Z1990⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z382,(R Z4811 u126 126),Z382,Z382⟩,⟨Z1275,(R Z5496 u124 124),Z1275,Z1275⟩,(R u43 Z2216 43),Z3585⟩,⟨⟨(R u16 Z732 16),(R Z4936 u127 127),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1424,(R Z5731 u127 127),Z1424,Z1424⟩,(R u113 Z2510 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4358 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u92 92),Z5223,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z1789 43),(R Z6843 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z263,(R Z4672 u127 127),Z263,Z263⟩,⟨Z1177,(R Z5362 u127 127),Z1177,Z1177⟩,⟨(R Z2047 u111 111),(R Z7413 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3339⟩,⟨⟨(R u14 Z471 14),(R Z4835 u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1311,(R (R Z5549 u96 96) u126 126),Z1311,Z1311⟩,(R u43 Z2244 43),Z3652⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4963 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1493 94),(R (R Z5773 u96 96) u127 127),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u49 Z2528 49),Z3882⟩⟩,⟨⟨⟨Z88,Z4488,Z88,Z88⟩,⟨Z1094,(R Z5257 u127 127),Z1094,Z1094⟩,⟨Z1863,Z6888,Z1863,Z1863⟩,Z2949⟩,⟨⟨Z310,Z4739,Z310,Z310⟩,⟨Z1193,(R Z5407 u127 127),Z1193,Z1193⟩,⟨(R u120 Z2085 120),Z7483,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3488⟩,⟨⟨(R u43 Z522 43),(R Z4860 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1352 94),(R (R Z5615 u96 96) u126 126),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u109 Z2314 109),Z3713⟩,⟨⟨Z922,(R Z4999 u124 124),Z922,Z922⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R Z5827 u127 127),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,(R u113 Z2612 113),Z4028⟩⟩,⟨⟨⟨Z161,(R Z4554 u96 96),Z161,Z161⟩,⟨(R u94 Z1129 94),(R Z5284 u127 127),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1946,Z7024,Z1946,Z1946⟩,(R u43 Z3005 43)⟩,⟨⟨Z344,Z4775,Z344,Z344⟩,⟨Z1228,(R Z5464 u96 96),Z1228,Z1228⟩,⟨Z2155,Z7623,Z2155,Z2155⟩,Z3545⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4886 u124 124),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1404,(R Z5663 u96 96),Z1404,Z1404⟩,(R u45 (R u43 Z2393 43) 45),Z3793⟩,⟨⟨Z962,(R Z5026 u124 124),Z962,Z962⟩,⟨Z1589,Z6353,Z1589,Z1589⟩,(R u120 Z2673 120),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4252 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5198 u96 96),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6794,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2787⟩,⟨⟨(R u1 Z206 1),Z4626,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1160,Z5321,Z1160,Z1160⟩,⟨Z1995,Z7160,Z1995,Z1995⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z401 u80 80),Z4815,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1281,Z5515,Z1281,Z1281⟩,(R u43 Z2224 43),Z3596⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4943,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1429,(R Z5754 u96 96),Z1429,Z1429⟩,(R u113 Z2514 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4388,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5233 u126 126),Z1063,Z1063⟩,⟨(R u107 Z1827 107),Z6860,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z285,(R Z4688 u126 126),Z285,Z285⟩,⟨Z1181,(R Z5375 u96 96),Z1181,Z1181⟩,⟨Z2056,(R Z7424 u92 92),Z2056,Z2056⟩,Z3412⟩,⟨⟨Z483,Z4840,Z483,Z483⟩,⟨Z1321,(R Z5574 u124 124),Z1321,Z1321⟩,(R u43 Z2252 43),Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 Z1497 94),(R (R (R Z5786 u96 96) u124 124) u126 126),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u49 Z2532 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4508 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z5266 u126 126),Z1099,Z1099⟩,⟨Z1885,Z6898,Z1885,Z1885⟩,Z2960⟩,⟨⟨Z328,Z4743,Z328,Z328⟩,⟨Z1201,Z5419,Z1201,Z1201⟩,⟨(R u112 Z2090 112),(R Z7526 u92 92),(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3498⟩,⟨⟨(R u107 Z547 107),(R (R Z4866 u96 96) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1362,Z5626,Z1362,Z1362⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨Z928,Z5006,Z928,Z928⟩,⟨Z1574,(R Z5840 u124 124),Z1574,Z1574⟩,(R u113 Z2617 113),(R Z4044 u126 126)⟩⟩,⟨⟨⟨Z175,(R Z4565 u96 96),Z175,Z175⟩,⟨(R u94 Z1136 94),(R Z5291 u127 127),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1955,Z7069,Z1955,Z1955⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z350,(R Z4783 u127 127),Z350,Z350⟩,⟨(R u120 Z1234 120),(R (R Z5470 u96 96) u124 124),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2178,Z7683,Z2178,Z2178⟩,Z3553⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4892 u126 126),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1410 u92 92),(R (R Z5670 u96 96) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2490 49),Z3800⟩,⟨⟨Z983,(R Z5033 u124 124),Z983,Z983⟩,⟨Z1593,Z6726,Z1593,Z1593⟩,(R u49 Z2688 49),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R Z5207 u127 127),Z1016,Z1016⟩,⟨Z1754,Z6810,Z1754,Z1754⟩,(R u120 Z2819 120)⟩,⟨⟨(R u65 Z231 65),(R Z4642 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,(R Z5330 u96 96),Z1164,Z1164⟩,⟨Z2018,Z7165,Z2018,Z2018⟩,Z3237⟩,⟨⟨(R Z405 u80 80),(R Z4824 u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1301,Z5526,Z1301,Z1301⟩,(R u107 Z2229 107),Z3616⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4950 u126 126),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1434,(R (R Z5760 u96 96) u127 127),Z1434,Z1434⟩,(R u113 Z2519 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4410 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1068,(R Z5244 u124 124),Z1068,Z1068⟩,⟨Z1840,Z6870,Z1840,Z1840⟩,(R u120 Z2889 120)⟩,⟨⟨(R Z295 u78 78),(R (R Z4726 u124 124) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1185,(R (R Z5381 u96 96) u127 127),Z1185,Z1185⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z7448 u92 92),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,Z3439⟩,⟨⟨Z500,(R Z4848 u127 127),Z500,Z500⟩,⟨(R Z1333 u30 30),(R Z5595 u124 124),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u112 (R u107 Z2273 107) 112),Z3684⟩,⟨⟨Z894,(R Z4977 u126 126),Z894,Z894⟩,⟨(R u94 Z1501 94),(R Z5804 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2555 113),Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4520,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5270 u96 96),Z1107,Z1107⟩,⟨Z1889,Z6952,Z1889,Z1889⟩,Z2992⟩,⟨⟨Z332,(R Z4749 u126 126),Z332,Z332⟩,⟨Z1206,Z5431,Z1206,Z1206⟩,⟨(R u120 Z2094 120),Z7552,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3506⟩,⟨⟨(R u107 Z556 107),(R Z4873 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,(R Z5635 u124 124),Z1371,Z1371⟩,(R u45 Z2335 45),Z3735⟩,⟨⟨Z932,(R Z5012 u96 96),Z932,Z932⟩,⟨Z1578,(R (R Z5851 u124 124) u127 127),Z1578,Z1578⟩,(R Z2650 u56 56),Z4080⟩⟩,⟨⟨⟨Z181,(R (R Z4578 u96 96) u124 124),Z181,Z181⟩,⟨(R u94 Z1141 94),(R Z5301 u126 126),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1967,Z7078,Z1967,Z1967⟩,(R Z3075 u64 64)⟩,⟨⟨Z356,(R Z4796 u124 124),Z356,Z356⟩,⟨(R u120 Z1243 120),Z5475,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2202,Z7799,Z2202,Z2202⟩,Z3561⟩,⟨⟨(R u109 Z660 109),(R (R Z4903 u126 126) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R Z5695 u124 124),Z1416,Z1416⟩,(R u49 Z2495 49),Z3823⟩,⟨⟨Z989,(R Z5039 u124 124),Z989,Z989⟩,⟨Z1615,Z6735,Z1615,Z1615⟩,(R u113 Z2720 113),(R Z4216 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4244 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z996,(R Z5046 u127 127),Z996,Z996⟩,⟨Z1630,Z6758,Z1630,Z1630⟩,Z2751⟩,⟨⟨Z187,Z4600,Z187,Z187⟩,⟨Z1151,Z5313,Z1151,Z1151⟩,⟨Z1987,Z7102,Z1987,Z1987⟩,(R u45 Z3119 45)⟩,⟨⟨Z366,Z4805,Z366,Z366⟩,⟨Z1260,(R Z5486 u126 126),Z1260,Z1260⟩,⟨(R u43 Z2210 43),Z7834,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3575⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4931,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1421,(R (R Z5715 u96 96) u126 126),Z1421,Z1421⟩,(R u113 Z2507 113),Z3847⟩⟩,⟨⟨⟨Z35,(R Z4330 u96 96),Z35,Z35⟩,⟨(R Z1037 u92 92),(R Z5219 u124 124),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1781,Z6833,Z1781,Z1781⟩,(R u120 Z2870 120)⟩,⟨⟨Z247,(R Z4662 u124 124),Z247,Z247⟩,⟨Z1173,(R Z5353 u96 96),Z1173,Z1173⟩,⟨(R Z2043 u111 111),Z7284,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3322⟩,⟨⟨(R u65 Z449 65),Z4830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,(R Z5544 u96 96),Z1307,Z1307⟩,(R u107 Z2240 107),Z3635⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4957,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1477,(R Z5768 u96 96),Z1477,Z1477⟩,(R u49 Z2525 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4458 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1090,Z5252,Z1090,Z1090⟩,⟨Z1859,Z6876,Z1859,Z1859⟩,Z2942⟩,⟨⟨Z300,Z4735,Z300,Z300⟩,⟨Z1190,(R Z5396 u127 127),Z1190,Z1190⟩,⟨Z2082,Z7475,Z2082,Z2082⟩,Z3462⟩,⟨⟨(R Z510 u78 78),(R Z4857 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,(R Z5608 u96 96),Z1343,Z1343⟩,(R u45 Z2309 45),Z3708⟩,⟨⟨Z908,(R Z4989 u126 126),Z908,Z908⟩,⟨(R (R (R u94 Z1567 94) u96 96) u126 126),Z5817,(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (R u94 Z1567 94) u96 96) u126 126)⟩,(R u49 Z2579 49),Z4016⟩⟩,⟨⟨⟨Z158,(R Z4548 u126 126),Z158,Z158⟩,⟨(R u94 Z1123 94),Z5279,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u109 Z1931 109),Z7010,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z340,Z4771,Z340,Z340⟩,⟨(R Z1224 u56 56),(R Z5454 u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7593 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3524⟩,⟨⟨Z589,(R Z4881 u126 126),Z589,Z589⟩,⟨Z1398,(R (R Z5651 u124 124) u127 127),Z1398,Z1398⟩,(R u112 (R u109 Z2356 109) 112),Z3765⟩,⟨⟨Z957,(R (R Z5019 u96 96) u126 126),Z957,Z957⟩,⟨Z1585,Z6006,Z1585,Z1585⟩,(R u120 Z2661 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z5193,Z1003,Z1003⟩,⟨(R (R Z1647 u30 30) u64 64),Z6787,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u120 Z2764 120)⟩,⟨⟨Z193,(R Z4616 u126 126),Z193,Z193⟩,⟨Z1156,(R Z5317 u96 96),Z1156,Z1156⟩,⟨Z1991,Z7155,Z1991,Z1991⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z385,(R Z4812 u127 127),Z385,Z385⟩,⟨Z1276,(R (R Z5506 u124 124) u126 126),Z1276,Z1276⟩,(R u43 Z2218 43),Z3589⟩,⟨⟨Z750,Z4937,Z750,Z750⟩,⟨Z1425,(R Z5740 u124 124),Z1425,Z1425⟩,(R u113 Z2511 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4362 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z5225 u96 96),Z1042,Z1042⟩,⟨(R u107 Z1815 107),(R Z6845 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u14 Z267 14),(R Z4682 u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1178,(R Z5370 u124 124),Z1178,Z1178⟩,⟨Z2049,Z7417,Z2049,Z2049⟩,Z3359⟩,⟨⟨(R u14 Z472 14),(R Z4836 u126 126),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1315,(R (R Z5550 u96 96) u127 127),Z1315,Z1315⟩,(R u43 Z2245 43),Z3653⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4964 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 Z1494 94),(R (R Z5776 u96 96) u124 124),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2529 49),Z3883⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4492,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5258 u96 96),Z1095,Z1095⟩,⟨Z1870,Z6895,Z1870,Z1870⟩,Z2957⟩,⟨⟨Z320,Z4740,Z320,Z320⟩,⟨Z1194,(R (R Z5415 u124 124) u126 126),Z1194,Z1194⟩,⟨(R u112 Z2086 112),(R Z7502 u92 92),(R u112 Z2086 112),(R u112 Z2086 112)⟩,Z3489⟩,⟨⟨(R u43 Z531 43),(R Z4861 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1353,(R (R Z5616 u96 96) u127 127),Z1353,Z1353⟩,(R u109 Z2315 109),Z3715⟩,⟨⟨Z924,(R Z5000 u126 126),Z924,Z924⟩,⟨(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R Z5835 u124 124) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126)⟩,(R u113 Z2613 113),(R Z4038 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4556 u96 96),Z163,Z163⟩,⟨Z1131,Z5286,Z1131,Z1131⟩,⟨Z1949,Z7025,Z1949,Z1949⟩,(R u43 Z3007 43)⟩,⟨⟨Z346,Z4778,Z346,Z346⟩,⟨Z1230,(R Z5465 u96 96),Z1230,Z1230⟩,⟨Z2175,Z7624,Z2175,Z2175⟩,Z3546⟩,⟨⟨(R Z615 u92 92),(R Z4887 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),(R Z5664 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3794⟩,⟨⟨Z967,(R Z5027 u126 126),Z967,Z967⟩,⟨Z1590,Z6713,Z1590,Z1590⟩,(R Z2678 u124 124),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4273 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,Z5202,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6800,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2801⟩,⟨⟨(R u65 Z221 65),Z4628,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R Z5324 u124 124),Z1161,Z1161⟩,⟨Z2002,Z7161,Z2002,Z2002⟩,(R Z3234 u64 64)⟩,⟨⟨Z402,(R Z4816 u96 96),Z402,Z402⟩,⟨Z1283,(R Z5518 u124 124),Z1283,Z1283⟩,(R u43 Z2225 43),Z3606⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4944,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1431,(R Z5755 u96 96),Z1431,Z1431⟩,(R u113 Z2515 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4392,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R Z5234 u127 127),Z1064,Z1064⟩,⟨(R u107 Z1828 107),Z6863,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z286,(R Z4690 u127 127),Z286,Z286⟩,⟨Z1182,(R Z5376 u96 96),Z1182,Z1182⟩,⟨Z2062,Z7426,Z2062,Z2062⟩,Z3417⟩,⟨⟨Z488,Z4843,Z488,Z488⟩,⟨Z1322,(R Z5575 u126 126),Z1322,Z1322⟩,(R u112 (R u107 Z2269 107) 112),Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1498 94),(R (R (R Z5787 u96 96) u124 124) u127 127),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u113 Z2551 113),Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4510 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z5267 u127 127),Z1101,Z1101⟩,⟨Z1886,Z6940,Z1886,Z1886⟩,Z2962⟩,⟨⟨Z329,Z4744,Z329,Z329⟩,⟨Z1202,(R Z5421 u96 96),Z1202,Z1202⟩,⟨(R u120 Z2091 120),(R Z7528 u92 92),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3500⟩,⟨⟨(R u107 Z548 107),(R (R Z4867 u96 96) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1365,(R Z5629 u124 124),Z1365,Z1365⟩,(R (R u109 Z2328 109) u111 111),Z3721⟩,⟨⟨Z929,(R Z5009 u124 124),Z929,Z929⟩,⟨Z1575,(R Z5841 u126 126),Z1575,Z1575⟩,Z2628,(R Z4048 u127 127)⟩⟩,⟨⟨⟨Z176,(R Z4566 u96 96),Z176,Z176⟩,⟨(R u94 Z1138 94),(R Z5295 u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1959,(R Z7072 u92 92),Z1959,Z1959⟩,Z3067⟩,⟨⟨Z351,Z4784,Z351,Z351⟩,⟨(R u120 Z1237 120),(R (R Z5471 u96 96) u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2180,(R Z7748 u92 92),Z2180,Z2180⟩,Z3555⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4893 u127 127),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1411 u92 92),(R (R Z5671 u96 96) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2491 49),Z3810⟩,⟨⟨Z984,(R Z5034 u126 126),Z984,Z984⟩,⟨Z1609,Z6727,Z1609,Z1609⟩,(R u49 Z2694 49),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4290,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,Z5208,Z1019,Z1019⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z232 65),(R Z4644 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1165,(R Z5337 u124 124),Z1165,Z1165⟩,⟨Z2020,Z7170,Z2020,Z2020⟩,Z3317⟩,⟨⟨(R u1 Z414 1),Z4826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5531 u127 127),Z1302,Z1302⟩,(R u107 Z2230 107),Z3619⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4951 u127 127),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1435,(R Z5762 u96 96),Z1435,Z1435⟩,(R u113 Z2521 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4412 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5245 u126 126),Z1070,Z1070⟩,⟨Z1849,Z6871,Z1849,Z1849⟩,Z2893⟩,⟨⟨Z296,(R (R Z4728 u124 124) u127 127),Z296,Z296⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨(R u112 Z2077 112),(R Z7449 u92 92),(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3451⟩,⟨⟨Z501,(R Z4849 u96 96),Z501,Z501⟩,⟨(R u94 Z1338 94),(R Z5596 u126 126),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u112 (R u107 Z2275 107) 112),Z3690⟩,⟨⟨Z904,(R Z4978 u127 127),Z904,Z904⟩,⟨Z1503,(R Z5805 u126 126),Z1503,Z1503⟩,(R u113 Z2556 113),Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4524,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R Z5271 u96 96),Z1108,Z1108⟩,⟨Z1890,Z6953,Z1890,Z1890⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z333,(R Z4750 u127 127),Z333,Z333⟩,⟨Z1209,(R Z5433 u96 96),Z1209,Z1209⟩,⟨(R u120 (R u112 Z2095 112) 120),Z7557,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,Z3517⟩,⟨⟨(R u107 Z557 107),(R Z4874 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1382,(R Z5636 u126 126),Z1382,Z1382⟩,(R u45 (R u14 Z2336 14) 45),Z3738⟩,⟨⟨Z933,(R Z5013 u96 96),Z933,Z933⟩,⟨Z1579,(R (R Z5860 u124 124) u126 126),Z1579,Z1579⟩,(R Z2651 u56 56),(R Z4082 u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z4580 u96 96) u124 124),Z182,Z182⟩,⟨Z1144,(R Z5302 u127 127),Z1144,Z1144⟩,⟨Z1975,Z7079,Z1975,Z1975⟩,(R Z3077 u64 64)⟩,⟨⟨Z357,(R Z4797 u126 126),Z357,Z357⟩,⟨(R u120 Z1246 120),(R Z5478 u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2203,Z7803,Z2203,Z2203⟩,Z3566⟩,⟨⟨(R u109 Z663 109),Z4921,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1417,(R Z5697 u127 127),Z1417,Z1417⟩,(R u49 Z2496 49),Z3830⟩,⟨⟨Z990,(R Z5040 u126 126),Z990,Z990⟩,⟨(R Z1619 u96 96),Z6740,(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u113 Z2725 113),Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4245 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5054 u124 124) u126 126),Z999,Z999⟩,⟨(R u16 Z1631 16),Z6759,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z2754⟩,⟨⟨Z189,(R Z4610 u124 124),Z189,Z189⟩,⟨Z1152,Z5314,Z1152,Z1152⟩,⟨Z1988,(R Z7108 u92 92),Z1988,Z1988⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z371 16),Z4807,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1267,(R Z5487 u127 127),Z1267,Z1267⟩,⟨(R u43 Z2213 43),Z7840,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3581⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4934 u124 124),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1422,(R (R Z5716 u96 96) u127 127),Z1422,Z1422⟩,(R u113 Z2508 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4332 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5220 u126 126),Z1038,Z1038⟩,⟨Z1782,Z6834,Z1782,Z1782⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u14 Z261 14),(R Z4664 u124 124),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1175,Z5357,Z1175,Z1175⟩,⟨(R Z2044 u111 111),Z7399,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3324⟩,⟨⟨Z455,Z4831,Z455,Z455⟩,⟨Z1309,(R Z5545 u96 96),Z1309,Z1309⟩,(R (R u107 Z2241 107) u111 111),Z3637⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4958,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R Z1489 u30 30),(R (R Z5771 u96 96) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2526 49),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4460 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z5255 u124 124),Z1091,Z1091⟩,⟨Z1861,Z6886,Z1861,Z1861⟩,Z2946⟩,⟨⟨Z308,Z4737,Z308,Z308⟩,⟨Z1191,(R Z5400 u124 124),Z1191,Z1191⟩,⟨(R u120 (R u112 Z2083 112) 120),Z7479,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,Z3465⟩,⟨⟨(R Z511 u78 78),(R Z4858 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1350 94),(R Z5611 u96 96),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u45 Z2311 45),Z3710⟩,⟨⟨Z920,(R Z4992 u96 96),Z920,Z920⟩,⟨(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R Z5825 u124 124),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126)⟩,(R u49 Z2588 49),Z4024⟩⟩,⟨⟨⟨Z159,(R Z4550 u127 127),Z159,Z159⟩,⟨Z1124,(R Z5282 u124 124),Z1124,Z1124⟩,⟨Z1939,Z7022,Z1939,Z1939⟩,Z2999⟩,⟨⟨Z341,Z4772,Z341,Z341⟩,⟨(R Z1225 u56 56),Z5455,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7613,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3525⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4882 u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1400,(R (R Z5652 u126 126) u127 127),Z1400,Z1400⟩,(R u112 (R u109 Z2357 109) 112),Z3767⟩,⟨⟨Z958,(R (R Z5020 u96 96) u127 127),Z958,Z958⟩,⟨Z1587,Z6121,Z1587,Z1587⟩,(R u120 Z2667 120),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4250 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5194,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6788,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u1 Z195 1),(R Z4620 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1157,Z5318,Z1157,Z1157⟩,⟨Z1992,Z7158,Z1992,Z1992⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z386,Z4813,Z386,Z386⟩,⟨Z1278,(R (R Z5508 u126 126) u127 127),Z1278,Z1278⟩,(R u43 Z2222 43),Z3591⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4940,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1426,(R (R Z5750 u124 124) u126 126),Z1426,Z1426⟩,(R u113 Z2512 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4364 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z5229,Z1044,Z1044⟩,⟨(R u107 Z1818 107),Z6857,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2879 120)⟩,⟨⟨Z276,(R Z4684 u124 124),Z276,Z276⟩,⟨Z1179,(R Z5373 u96 96),Z1179,Z1179⟩,⟨Z2050,Z7418,Z2050,Z2050⟩,Z3385⟩,⟨⟨Z475,(R Z4837 u127 127),Z475,Z475⟩,⟨Z1316,Z5560,Z1316,Z1316⟩,(R u43 Z2246 43),Z3656⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4965 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 Z1495 94),(R (R Z5777 u96 96) u126 126),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u49 Z2530 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4502 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5262,Z1096,Z1096⟩,⟨Z1876,Z6896,Z1876,Z1876⟩,Z2958⟩,⟨⟨Z321,(R Z4741 u96 96),Z321,Z321⟩,⟨Z1196,(R (R Z5416 u124 124) u127 127),Z1196,Z1196⟩,⟨(R u120 Z2087 120),Z7504,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),(R Z4862 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,(R Z5622 u124 124),Z1360,Z1360⟩,(R u109 Z2316 109),Z3716⟩,⟨⟨Z926,(R Z5001 u127 127),Z926,Z926⟩,⟨Z1572,(R (R Z5836 u124 124) u127 127),Z1572,Z1572⟩,(R u113 Z2614 113),(R Z4040 u124 124)⟩⟩,⟨⟨⟨Z172,(R Z4560 u96 96),Z172,Z172⟩,⟨(R u94 Z1132 94),(R Z5289 u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1950,Z7050,Z1950,Z1950⟩,(R u43 Z3009 43)⟩,⟨⟨Z347,(R Z4781 u124 124),Z347,Z347⟩,⟨(R u120 Z1231 120),(R Z5466 u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2176,(R Z7648 u92 92),Z2176,Z2176⟩,Z3547⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4888 u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R Z5666 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3795⟩,⟨⟨Z968,(R Z5028 u127 127),Z968,Z968⟩,⟨Z1591,Z6716,Z1591,Z1591⟩,Z2681,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4274 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,(R Z5205 u124 124),Z1008,Z1008⟩,⟨Z1731,Z6801,Z1731,Z1731⟩,Z2807⟩,⟨⟨(R u65 Z226 65),(R Z4638 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1162,(R Z5325 u126 126),Z1162,Z1162⟩,⟨Z2006,Z7163,Z2006,Z2006⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z403 u80 80),Z4820,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1284,(R Z5519 u126 126),Z1284,Z1284⟩,(R u107 Z2226 107),Z3613⟩,⟨⟨(R Z776 u111 111),Z4946,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1432,(R (R Z5758 u96 96) u124 124),Z1432,Z1432⟩,(R u113 Z2517 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4398,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,(R Z5237 u96 96),Z1065,Z1065⟩,⟨Z1833,Z6864,Z1833,Z1833⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z289,(R Z4692 u127 127),Z289,Z289⟩,⟨Z1183,(R (R Z5379 u96 96) u124 124),Z1183,Z1183⟩,⟨(R Z2072 u56 56),Z7429,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3432⟩,⟨⟨Z489,(R Z4846 u124 124),Z489,Z489⟩,⟨Z1323,(R Z5576 u127 127),Z1323,Z1323⟩,(R u107 Z2270 107),Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4973,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1499 94),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u113 Z2552 113),Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4512 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z5268 u96 96),Z1102,Z1102⟩,⟨Z1887,Z6941,Z1887,Z1887⟩,Z2965⟩,⟨⟨Z330,Z4745,Z330,Z330⟩,⟨Z1203,(R Z5428 u124 124),Z1203,Z1203⟩,⟨(R u120 (R u112 Z2092 112) 120),Z7541,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,Z3501⟩,⟨⟨(R u107 Z551 107),Z4868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1366,(R Z5630 u126 126),Z1366,Z1366⟩,Z2329,Z3722⟩,⟨⟨Z930,(R Z5010 u126 126),Z930,Z930⟩,⟨Z1576,(R Z5842 u127 127),Z1576,Z1576⟩,Z2636,Z4056⟩⟩,⟨⟨⟨Z178,(R Z4567 u96 96),Z178,Z178⟩,⟨(R u94 Z1139 94),(R Z5296 u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1962,Z7076,Z1962,Z1962⟩,(R Z3073 u64 64)⟩,⟨⟨Z353,(R Z4789 u96 96),Z353,Z353⟩,⟨Z1239,(R (R Z5472 u96 96) u127 127),Z1239,Z1239⟩,⟨Z2197,(R Z7756 u92 92),Z2197,Z2197⟩,Z3557⟩,⟨⟨(R u109 Z657 109),(R (R Z4901 u124 124) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,Z5681,Z1414,Z1414⟩,(R u49 Z2492 49),Z3811⟩,⟨⟨Z985,(R Z5035 u127 127),Z985,Z985⟩,⟨Z1610,Z6733,Z1610,Z1610⟩,(R u113 Z2708 113),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4302 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,(R Z5212 u96 96),Z1022,Z1022⟩,⟨Z1768,Z6813,Z1768,Z1768⟩,(R u120 Z2823 120)⟩,⟨⟨(R u65 Z233 65),(R Z4646 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1166,(R Z5342 u96 96),Z1166,Z1166⟩,⟨Z2021,Z7208,Z2021,Z2021⟩,Z3318⟩,⟨⟨(R u1 Z420 1),Z4827,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1304,(R Z5539 u124 124),Z1304,Z1304⟩,(R u107 Z2232 107),Z3620⟩,⟨⟨(R u16 Z782 16),Z4954,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1437,(R (R Z5765 u96 96) u124 124),Z1437,Z1437⟩,Z2522,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4414 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5246 u127 127),Z1072,Z1072⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z297 u78 78),(R (R Z4730 u126 126) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1187,(R Z5387 u124 124),Z1187,Z1187⟩,⟨(R u120 Z2078 120),(R Z7450 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3452⟩,⟨⟨(R Z506 u78 78),Z4851,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1339 94),(R Z5597 u127 127),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u107 Z2277 107),Z3691⟩,⟨⟨Z905,(R Z4981 u96 96),Z905,Z905⟩,⟨Z1518,(R Z5806 u127 127),Z1518,Z1518⟩,(R u113 Z2557 113),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,(R (R Z5274 u96 96) u124 124),Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z6956,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z334,Z4768,Z334,Z334⟩,⟨Z1212,Z5434,Z1212,Z1212⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7558,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3519⟩,⟨⟨Z565,(R Z4875 u127 127),Z565,Z565⟩,⟨Z1383,(R Z5640 u124 124),Z1383,Z1383⟩,(R u45 Z2337 45),Z3739⟩,⟨⟨Z934,(R Z5014 u96 96),Z934,Z934⟩,⟨Z1581,(R (R Z5861 u124 124) u127 127),Z1581,Z1581⟩,Z2652,(R Z4084 u96 96)⟩⟩,⟨⟨⟨Z184,(R (R Z4582 u96 96) u126 126),Z184,Z184⟩,⟨Z1148,(R (R Z5310 u124 124) u126 126),Z1148,Z1148⟩,⟨Z1976,Z7089,Z1976,Z1976⟩,(R Z3078 u64 64)⟩,⟨⟨(R u16 Z358 16),Z4800,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1248 u96 96),(R Z5479 u126 126),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2204,Z7821,Z2204,Z2204⟩,Z3569⟩,⟨⟨(R u109 Z664 109),Z4922,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1418,(R (R Z5707 u126 126) u127 127),Z1418,Z1418⟩,(R u49 Z2499 49),Z3835⟩,⟨⟨Z991,(R Z5041 u127 127),Z991,Z991⟩,⟨(R (R Z1620 u96 96) u127 127),Z6742,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,(R u113 Z2726 113),Z4230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21116 ok21116)

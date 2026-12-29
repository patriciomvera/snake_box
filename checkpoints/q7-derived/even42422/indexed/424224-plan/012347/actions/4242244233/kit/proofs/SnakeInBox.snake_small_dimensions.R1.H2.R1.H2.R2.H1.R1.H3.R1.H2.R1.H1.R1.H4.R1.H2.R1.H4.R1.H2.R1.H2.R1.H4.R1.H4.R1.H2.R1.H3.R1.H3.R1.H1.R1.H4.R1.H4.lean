import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30335 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199973) (lf 8176267260102706) (lf 3589)) (node (lf 10492233063875594) (lf 8738114216421400) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31325523593) (lf 15346490689544) (lf 31325523593) (lf 31325523593)) (node (lf 33481412297) (lf 8174063136557068) (lf 33481412297) (lf 33481412297))) (node (node (lf 40178311) (lf 211297) (lf 9023442586228798) (lf 40178311)) (node (lf 7664323093) (lf 14592710305820) (lf 7664323093) (lf 7664323093)) (node (lf 7825252091006094) (lf 14525085546532) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956660217206864) (lf 12938336301070) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 7400970914441363) (lf 26212352024) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16524273195) (lf 8738252460682270) (lf 16524273195) (lf 16524273195)) (node (lf 111193) (lf 31733897272) (lf 111193) (lf 111193)) (node (lf 6777925769845846072) (lf 6626366291203108) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 81439) (lf 26894712904) (lf 81439) (lf 81439)) (node (lf 50163359) (lf 12806007059508) (lf 50163359) (lf 50163359)) (node (lf 54887) (lf 11425701448712) (lf 54887) (lf 54887)) (node (lf 9024756338244798) (lf 15965226037286) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 83595) (lf 212269) (lf 17617452562488) (lf 83595)) (node (lf 10562741395018788) (lf 14588959565848) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 54368971) (lf 17622152314888) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 9018900389843980) (lf 65920747) (lf 65920747))) (node (node (lf 40705675) (lf 203117) (lf 40705675) (lf 40705675)) (node (lf 32932981397) (lf 14181197181980) (lf 32932981397) (lf 32932981397)) (node (lf 11829658509417548) (lf 17620549042212) (lf 11829658509417548) (lf 11829658509417548)) (node (lf 16271059509) (lf 8174064210298900) (lf 16271059509) (lf 16271059509))) (node (node (lf 12389946041476) (lf 26886311964) (lf 12389946041476) (lf 12389946041476)) (node (lf 6697975103968410) (lf 8740314044999710) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 17071611154584) (lf 17622165946428) (lf 17071611154584) (lf 17071611154584)) (node (lf 66451187) (lf 8597240898675748) (lf 66451187) (lf 66451187))) (node (node (lf 25442841) (lf 17345813477460) (lf 25442841) (lf 25442841)) (node (lf 101059) (lf 17479207796790) (lf 101059) (lf 101059)) (node (lf 124611) (lf 13074970472456) (lf 124611) (lf 124611)) (node (lf 33880673) (lf 9023439365003302) (lf 33880673) (lf 33880673)))) (node (node (node (lf 37032581) (lf 213313) (lf 16799258171448) (lf 37032581)) (node (lf 7933291059) (lf 21231582236) (lf 7933291059) (lf 7933291059)) (node (lf 5984586550283113484) (lf 15971275296780) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6561189211801688108) (lf 8386818638116876) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 27417449604) (lf 200053) (lf 27417449604) (lf 27417449604)) (node (lf 5588619561984085014) (lf 14595931543580) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128138514200037396) (lf 14525355555882) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021427925) (lf 14313536385044) (lf 34021427925) (lf 34021427925))) (node (node (lf 41758343) (lf 33874049052) (lf 41758343) (lf 41758343)) (node (lf 16017949) (lf 26868748328) (lf 16017949) (lf 16017949)) (node (lf 108235) (lf 17624990548084) (lf 108235) (lf 108235)) (node (lf 34560407277) (lf 8386821859342372) (lf 34560407277) (lf 34560407277))) (node (node (lf 5263726380768838660) (lf 10878086297624) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036632798268098) (lf 14183080959048) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 8175849306094600) (lf 64344805) (lf 64344805)) (node (lf 205711) (lf 8597928898754602) (lf 205711) (lf 205711)))) (node (node (node (lf 39654023) (lf 210255) (lf 8599305704218684) (lf 39654023)) (node (lf 8527424074368146) (lf 34124353564) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 7754883078391948) (lf 15349983509524) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 12886153764588622) (lf 8601223407130636) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 54345359) (lf 215421) (lf 54345359) (lf 54345359)) (node (lf 14970393) (lf 33317511196) (lf 14970393) (lf 14970393)) (node (lf 6165082517612825622) (lf 14526162962482) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66974455) (lf 8600949602963476) (lf 66974455) (lf 66974455))) (node (node (lf 29031213192) (lf 26219692084) (lf 29031213192) (lf 29031213192)) (node (lf 97855) (lf 24457014316) (lf 97855) (lf 97855)) (node (lf 24418845) (lf 8313700577454088) (lf 24418845) (lf 24418845)) (node (lf 9024618900871356) (lf 8319476771639332) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 15829951136902) (lf 7469964983286808) (lf 15829951136902) (lf 15829951136902)) (node (lf 8106588688450694) (lf 17070915895380) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 8313288797461516) (lf 61197991) (lf 61197991)) (node (lf 208141) (lf 9023577340828714) (lf 208141) (lf 208141))))) (node (node (node (node (lf 9739) (lf 208165) (lf 8600953629495346) (lf 9739)) (node (lf 61699755) (lf 8738251655375896) (lf 61699755) (lf 61699755)) (node (lf 31325522569) (lf 28355620872) (lf 31325522569) (lf 31325522569)) (node (lf 31333140680) (lf 9018488072980492) (lf 31333140680) (lf 31333140680))) (node (node (lf 52761221) (lf 218465) (lf 9023993147353156) (lf 52761221)) (node (lf 15719492133) (lf 17478939338780) (lf 15719492133) (lf 15719492133)) (node (lf 107089) (lf 15349987703844) (lf 107089) (lf 107089)) (node (lf 32303731) (lf 8316450161850382) (lf 32303731) (lf 32303731))) (node (node (lf 11422415381) (lf 21918923804) (lf 11422415381) (lf 11422415381)) (node (lf 25685227163) (lf 8738527338591262) (lf 25685227163) (lf 25685227163)) (node (lf 25473609) (lf 34418262072) (lf 25473609) (lf 25473609)) (node (lf 34559349465) (lf 8315216164049956) (lf 34559349465) (lf 34559349465))) (node (node (lf 15277104901262) (lf 17481641819208) (lf 15277104901262) (lf 15277104901262)) (node (lf 17480431529118) (lf 17478939361332) (lf 17480431529118) (lf 17480431529118)) (node (lf 118501) (lf 8314937528044552) (lf 118501) (lf 118501)) (node (lf 17347443321) (lf 6909078489036838) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 6836920372497540) (lf 211253) (lf 17617720998968) (lf 6836920372497540)) (node (lf 87695) (lf 17337741787160) (lf 87695) (lf 87695)) (node (lf 54367883) (lf 14522126453772) (lf 54367883) (lf 54367883)) (node (lf 61707947) (lf 9019450145661964) (lf 61707947) (lf 61707947))) (node (node (lf 53302923) (lf 201071) (lf 53302923) (lf 53302923)) (node (lf 16792832795796) (lf 17067426214940) (lf 16792832795796) (lf 16792832795796)) (node (lf 54894281) (lf 14525086070822) (lf 54894281) (lf 54894281)) (node (lf 6705727369733253172) (lf 8174201649253396) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 14592727393412) (lf 27700010012) (lf 14592727393412) (lf 14592727393412)) (node (lf 8809037429298330) (lf 17338547093534) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 63051) (lf 15971289976900) (lf 63051) (lf 63051)) (node (lf 66975467) (lf 13491047002148) (lf 66975467) (lf 66975467))) (node (node (lf 20003) (lf 33328787552) (lf 20003) (lf 20003)) (node (lf 11428729413) (lf 14181201910842) (lf 11428729413) (lf 11428729413)) (node (lf 117349) (lf 16785836371976) (lf 117349) (lf 117349)) (node (lf 33874529) (lf 9019454172193834) (lf 33874529) (lf 33874529)))) (node (node (node (lf 39131781) (lf 220481) (lf 8175856285416508) (lf 39131781)) (node (lf 5516420680164066322) (lf 17475986537500) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105348749) (lf 16795909023756) (lf 28105348749) (lf 28105348749)) (node (lf 17349179197644) (lf 9020274779388940) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 18564735573514) (lf 211321) (lf 18564735573514) (lf 18564735573514)) (node (lf 24608853655) (lf 14596199980060) (lf 24608853655) (lf 24608853655)) (node (lf 32939281045) (lf 15352405205034) (lf 32939281045) (lf 32939281045)) (node (lf 8883537143515348) (lf 6697969839011860) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 78361) (lf 26213924894) (lf 78361) (lf 78361)) (node (lf 32799261) (lf 28479367208) (lf 32799261) (lf 32799261)) (node (lf 104091) (lf 6624300948789256) (lf 104091) (lf 104091)) (node (lf 34023004861) (lf 8175853064191012) (lf 34023004861) (lf 34023004861))) (node (node (lf 30644978820) (lf 12527360030744) (lf 30644978820) (lf 30644978820)) (node (lf 8036632797480068) (lf 17481623715912) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 8388192490790920) (lf 62245573) (lf 62245573)) (node (lf 215971) (lf 8176266186360874) (lf 215971) (lf 215971)))) (node (node (node (lf 52240007) (lf 203089) (lf 8600954971672636) (lf 52240007)) (node (lf 7664330277) (lf 26862442524) (lf 7664330277) (lf 7664330277)) (node (lf 8318658068973708) (lf 16383594257428) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 66969295) (lf 6624851509913614) (lf 66969295) (lf 66969295))) (node (node (lf 107151) (lf 210303) (lf 107151) (lf 107151)) (node (lf 14969385) (lf 17488066179100) (lf 14969385) (lf 14969385)) (node (lf 126681) (lf 16795918985266) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 5992772710976548) (lf 64874167) (lf 64874167))) (node (node (lf 15482395) (lf 14044993460278) (lf 15482395) (lf 15482395)) (node (lf 16543263) (lf 26868748332) (lf 16543263) (lf 16543263)) (node (lf 66435789) (lf 5992631513925640) (lf 66435789) (lf 66435789)) (node (lf 9024618093459644) (lf 8390120394250276) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 7661178377) (lf 8947708622027800) (lf 7661178377) (lf 7661178377)) (node (lf 14114132549) (lf 34124390496) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 6624851241478156) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 206095) (lf 13492926050354) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75397) (lf 207143) (lf 9023990731434034) (lf 75397)) (node (lf 14641550885) (lf 7191376222523416) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701663940) (lf 15349980363784) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 120427) (lf 11701116228620) (lf 120427) (lf 120427))) (node (node (lf 71179) (lf 202083) (lf 9023994757965904) (lf 71179)) (node (lf 25414690469) (lf 14592978742300) (lf 25414690469) (lf 25414690469)) (node (lf 13040393801) (lf 15971281588260) (lf 13040393801) (lf 13040393801)) (node (lf 64874163) (lf 8600948797657102) (lf 64874163) (lf 64874163))) (node (node (lf 4974933053049678340) (lf 42752028) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 25416259227) (lf 13765131145246) (lf 25416259227) (lf 25416259227)) (node (lf 23368217) (lf 14527776202812) (lf 23368217) (lf 23368217)) (node (lf 17144231350488) (lf 12254093272100) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7824008685366414) (lf 27431583820) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33848889) (lf 7191380249055286) (lf 33848889) (lf 33848889)) (node (lf 117411) (lf 7330049980126216) (lf 117411) (lf 117411)) (node (lf 33881721) (lf 8386822127777830) (lf 33881721) (lf 33881721)))) (node (node (node (lf 9703941) (lf 213303) (lf 17618526308408) (lf 9703941)) (node (lf 122535) (lf 21217950748) (lf 122535) (lf 122535)) (node (lf 14651005509) (lf 28356669452) (lf 14651005509) (lf 14651005509)) (node (lf 15195231789) (lf 16236615331852) (lf 15195231789) (lf 15195231789))) (node (node (lf 10346576397) (lf 209263) (lf 10346576397) (lf 10346576397)) (node (lf 93751) (lf 14183076237340) (lf 93751) (lf 93751)) (node (lf 42515) (lf 16246160021542) (lf 42515) (lf 42515)) (node (lf 34021435093) (lf 12251945788436) (lf 34021435093) (lf 34021435093))) (node (node (lf 14429715) (lf 42778652) (lf 14429715) (lf 14429715)) (node (lf 16021037) (lf 8883525435584542) (lf 16021037) (lf 16021037)) (node (lf 113363) (lf 16246171031632) (lf 113363) (lf 113363)) (node (lf 129661) (lf 16377276035108) (lf 129661) (lf 129661))) (node (node (lf 85667) (lf 34134096992) (lf 85667) (lf 85667)) (node (lf 28642218693) (lf 17067426234426) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 7331286930716680) (lf 27576869) (lf 27576869)) (node (lf 67501304) (lf 16790399774762) (lf 67501304) (lf 67501304)))) (node (node (node (lf 51718789) (lf 202053) (lf 7331843665856572) (lf 51718789)) (node (lf 32664021683) (lf 24979722268) (lf 32664021683) (lf 32664021683)) (node (lf 31864494789) (lf 15346492262414) (lf 31864494789) (lf 31864494789)) (node (lf 33885112524) (lf 8317824282959884) (lf 33885112524) (lf 33885112524))) (node (node (lf 54337163) (lf 217465) (lf 54337163) (lf 54337163)) (node (lf 16930540709014) (lf 28483561500) (lf 16930540709014) (lf 16930540709014)) (node (lf 8599858840176788) (lf 16383600024618) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 8883330578753716) (lf 8316450967156756) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14955017) (lf 42778664) (lf 14955017) (lf 14955017)) (node (lf 5696916990821685276) (lf 33855422504) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 25475669) (lf 9016838268655624) (lf 25475669) (lf 25475669)) (node (lf 34560400093) (lf 8176265381054500) (lf 34560400093) (lf 34560400093))) (node (node (lf 10347921624810502) (lf 14176633763864) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 27041351) (lf 27409825868) (lf 27041351) (lf 27041351)) (node (lf 60132005) (lf 8389841758244872) (lf 60132005) (lf 60132005)) (node (lf 200969) (lf 9021515756511274) (lf 200969) (lf 200969)))) (node (node (node (lf 70153) (lf 218453) (lf 9023442317793340) (lf 70153)) (node (lf 8201201173) (lf 33317476380) (lf 8201201173) (lf 8201201173)) (node (lf 6020121941324106766) (lf 15346766466084) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195757137) (lf 6625951021549582) (lf 15195757137) (lf 15195757137))) (node (node (lf 27954583688) (lf 217471) (lf 27954583688) (lf 27954583688)) (node (lf 14963225) (lf 21235781662) (lf 14963225) (lf 14963225)) (node (lf 108183) (lf 28369254456) (lf 108183) (lf 108183)) (node (lf 8953906156129462) (lf 6696460157996068) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 49100435) (lf 17343528368182) (lf 49100435) (lf 49100435)) (node (lf 17062196791) (lf 33317503020) (lf 17062196791) (lf 17062196791)) (node (lf 48671) (lf 6696318960945160) (lf 48671) (lf 48671)) (node (lf 6886012574028577854) (lf 9023576535522340) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 14107824677) (lf 14039194292248) (lf 14107824677) (lf 14107824677)) (node (lf 14112033289) (lf 17350626701424) (lf 14112033289) (lf 14112033289)) (node (lf 16270021161) (lf 5851894561392652) (lf 16270021161) (lf 16270021161)) (node (lf 199957) (lf 6697973865543730) (lf 199957) (lf 199957))))) (node (node (node (node (lf 75399) (lf 197931) (lf 15968178829368) (lf 75399)) (node (lf 8199096845) (lf 8880500973279256) (lf 8199096845) (lf 8199096845)) (node (lf 8177645701663880) (lf 14311929716744) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 8174475453420556) (lf 62773995) (lf 62773995))) (node (node (lf 37558923) (lf 207209) (lf 9023998516062316) (lf 37558923)) (node (lf 32930883237) (lf 17341768297500) (lf 32930883237) (lf 32930883237)) (node (lf 15187876425) (lf 16383598451748) (lf 15187876425) (lf 15187876425)) (node (lf 16808995443) (lf 11289873106964) (lf 16808995443) (lf 16808995443))) (node (node (lf 24333593221) (lf 24470383644) (lf 24333593221) (lf 24333593221)) (node (lf 25684694683) (lf 8880501778585630) (lf 25684694683) (lf 25684694683)) (node (lf 56994457) (lf 16247776401468) (lf 56994457) (lf 56994457)) (node (lf 33356411) (lf 7330603494040612) (lf 33356411) (lf 33356411))) (node (node (lf 15897) (lf 28496937044) (lf 15897) (lf 15897)) (node (lf 66109) (lf 14592981903414) (lf 66109) (lf 66109)) (node (lf 118435) (lf 6626912288924680) (lf 118435) (lf 118435)) (node (lf 17346916961) (lf 8317827772620838) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 18094597) (lf 215355) (lf 17620136927288) (lf 18094597)) (node (lf 62750379) (lf 13765120637980) (lf 62750379) (lf 62750379)) (node (lf 12502469133) (lf 14525347691532) (lf 12502469133) (lf 12502469133)) (node (lf 16806894125) (lf 6909074999375884) (lf 16806894125) (lf 16806894125))) (node (node (lf 4830535840238408708) (lf 216433) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 7664848407) (lf 17069305270300) (lf 7664848407) (lf 7664848407)) (node (lf 108179) (lf 28364533802) (lf 108179) (lf 108179)) (node (lf 34022484661) (lf 8597238751192084) (lf 34022484661) (lf 34022484661))) (node (node (lf 40185479) (lf 51175452) (lf 40185479) (lf 40185479)) (node (lf 16793237045) (lf 17066620905512) (lf 16793237045) (lf 16793237045)) (node (lf 114387) (lf 16798746208360) (lf 114387) (lf 114387)) (node (lf 6849983639570135100) (lf 6909078220601380) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 7125357093) (lf 33874049136) (lf 7125357093) (lf 7125357093)) (node (lf 28641168005) (lf 7262026287585352) (lf 28641168005) (lf 28641168005)) (node (lf 30722629) (lf 8597924335351816) (lf 30722629) (lf 30722629)) (node (lf 199939) (lf 7331291494119466) (lf 199939) (lf 199939)))) (node (node (node (lf 10228231) (lf 213321) (lf 9020693538703420) (lf 10228231)) (node (lf 32664020627) (lf 25186332) (lf 32664020627) (lf 32664020627)) (node (lf 29715958413) (lf 14522128550932) (lf 29715958413) (lf 29715958413)) (node (lf 12886153900119142) (lf 8389842295115788) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 81551) (lf 201607) (lf 81551) (lf 81551)) (node (lf 14970421) (lf 29409308) (lf 14970421) (lf 14970421)) (node (lf 45591) (lf 17622161227818) (lf 45591) (lf 45591)) (node (lf 31780407) (lf 8176263233570836) (lf 31780407) (lf 31780407))) (node (node (lf 14863981684872) (lf 51167276) (lf 14863981684872) (lf 14863981684872)) (node (lf 33872508084) (lf 24184383532) (lf 33872508084) (lf 33872508084)) (node (lf 24422989) (lf 5780425768183816) (lf 24422989) (lf 24422989)) (node (lf 34021431997) (lf 8317827504185380) (lf 34021431997) (lf 34021431997))) (node (node (lf 10351222038742022) (lf 17062862796824) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 52792967) (lf 14596203128910) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 5780013988191244) (lf 29150759) (lf 29150759)) (node (lf 198925) (lf 9023165023965226) (lf 198925) (lf 198925)))) (node (node (node (lf 9293627404848132) (lf 218455) (lf 8176268870715454) (lf 9293627404848132)) (node (lf 15717393941) (lf 12805997094940) (lf 15717393941) (lf 15717393941)) (node (lf 32132931275) (lf 15348377084964) (lf 32132931275) (lf 32132931275)) (node (lf 17343765097) (lf 6626088460504078) (lf 17343765097) (lf 17343765097))) (node (node (lf 40708755) (lf 26212317208) (lf 40708755) (lf 40708755)) (node (lf 8471737907) (lf 17063668111390) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 28374507576) (lf 126663) (lf 126663)) (node (lf 6777925770117435480) (lf 8596416264948772) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 16005653) (lf 17342315427898) (lf 16005653) (lf 16005653)) (node (lf 34275686071) (lf 33855430700) (lf 34275686071) (lf 34275686071)) (node (lf 33866321) (lf 8314800089090056) (lf 33866321) (lf 33866321)) (node (lf 34560931519) (lf 8175028698899494) (lf 34560931519) (lf 34560931519))) (node (node (lf 10421728490834952) (lf 20426283032) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 5912387943877872648) (lf 14518635730952) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489131342348980264) (lf 6625950753114124) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208149) (lf 8175854943239218) (lf 208149) (lf 208149)))))) (node (node (node (node (node (lf 34309) (lf 202021) (lf 8598479728314418) (lf 34309)) (node (lf 5372024290913567754) (lf 7049401782529048) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621829) (lf 15346759126024) (lf 31327621829) (lf 31327621829)) (node (lf 33481411273) (lf 8314800625960972) (lf 33481411273) (lf 33481411273))) (node (node (lf 52761223) (lf 213345) (lf 8177094309748804) (lf 52761223)) (node (lf 15718443557) (lf 24184383516) (lf 15718443557) (lf 15718443557)) (node (lf 8389164252632206) (lf 12941298268196) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12956660217204816) (lf 6909075267811342) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 76309) (lf 26212360216) (lf 76309) (lf 76309)) (node (lf 5660817894048293914) (lf 8949358694788126) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25473621) (lf 32804497464) (lf 25473621) (lf 25473621)) (node (lf 34559356649) (lf 6696735035905060) (lf 34559356649) (lf 34559356649))) (node (node (lf 16530959) (lf 26894721096) (lf 16530959) (lf 16530959)) (node (lf 66944695) (lf 13768079740980) (lf 66944695) (lf 66944695)) (node (lf 58983) (lf 6626087655197704) (lf 58983) (lf 58983)) (node (lf 9024755801373886) (lf 16240104992806) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 99979) (lf 197939) (lf 15968447265848) (lf 99979)) (node (lf 10562741395018764) (lf 8951419473799192) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 61709003) (lf 14519710525452) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 12250872046604) (lf 62772939) (lf 62772939))) (node (node (lf 44899979) (lf 207213) (lf 44899979) (lf 44899979)) (node (lf 32930876053) (lf 14593515615260) (lf 32930876053) (lf 32930876053)) (node (lf 11829658509417544) (lf 17622159654948) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 16807930421) (lf 8314801699702804) (lf 16807930421) (lf 16807930421))) (node (node (lf 14588969297028) (lf 26894700572) (lf 14588969297028) (lf 14588969297028)) (node (lf 8809175004832938) (lf 8881051534403614) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 47691) (lf 16247776925758) (lf 47691) (lf 47691)) (node (lf 66451179) (lf 9019453366887460) (lf 66451179) (lf 66451179))) (node (node (lf 49693) (lf 17483252431956) (lf 49693) (lf 49693)) (node (lf 102083) (lf 8883528656810038) (lf 102083) (lf 102083)) (node (lf 124579) (lf 14311925772296) (lf 124579) (lf 124579)) (node (lf 17345864289) (lf 12254898578474) (lf 17345864289) (lf 17345864289)))) (node (node (node (lf 39129733) (lf 215361) (lf 17623895038008) (lf 39129733)) (node (lf 15449482771) (lf 21235776540) (lf 15449482771) (lf 15449482771)) (node (lf 5984586550283110412) (lf 16246153205772) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6561611424266754092) (lf 8597924872222732) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 73231) (lf 205173) (lf 73231) (lf 73231)) (node (lf 25683650215) (lf 27405621276) (lf 25683650215) (lf 25683650215)) (node (lf 6128983214411523092) (lf 15349989276714) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34021427893) (lf 16237689073684) (lf 34021427893) (lf 34021427893))) (node (node (lf 48053911) (lf 34134096924) (lf 48053911) (lf 48053911)) (node (lf 32799285) (lf 26872942632) (lf 32799285) (lf 32799285)) (node (lf 128723) (lf 17624993693812) (lf 128723) (lf 128723)) (node (lf 34560407229) (lf 8597928093448228) (lf 34560407229) (lf 34560407229))) (node (node (lf 30783392389) (lf 20411594776) (lf 30783392389) (lf 30783392389)) (node (lf 7473132551373956) (lf 14183085153352) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 7331836686534664) (lf 61196997) (lf 61196997)) (node (lf 206083) (lf 9020141366966314) (lf 206083) (lf 206083)))) (node (node (node (lf 43848327) (lf 215375) (lf 9021518172430396) (lf 43848327)) (node (lf 8527424342803602) (lf 24172845084) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8317833031813260) (lf 14526155098132) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 66969323) (lf 9023435875342348) (lf 66969323) (lf 66969323))) (node (node (lf 73357) (lf 217469) (lf 73357) (lf 73357)) (node (lf 31748663) (lf 33855430684) (lf 31748663) (lf 31748663)) (node (lf 111315) (lf 15971285258290) (lf 111315) (lf 111315)) (node (lf 65400551) (lf 8601224480872468) (lf 65400551) (lf 65400551))) (node (node (lf 79387) (lf 26219700276) (lf 79387) (lf 79387)) (node (lf 16545335) (lf 17066889341996) (lf 16545335) (lf 16545335)) (node (lf 32815645) (lf 8595175556261896) (lf 32815645) (lf 32815645)) (node (lf 9024618900863164) (lf 8389845516341284) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 7661178405) (lf 10878103600152) (lf 7661178405) (lf 7661178405)) (node (lf 102985) (lf 17483234328660) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 5780426305054732) (lf 62770887) (lf 62770887)) (node (lf 197903) (lf 9023989657692202) (lf 197903) (lf 197903))))) (node (node (node (node (lf 4650039322884967428) (lf 197927) (lf 8601228507404338) (lf 4650039322884967428)) (node (lf 16105366963338) (lf 7049676660438040) (lf 16105366963338) (lf 16105366963338)) (node (lf 31329723081) (lf 29966233608) (lf 31329723081) (lf 31329723081)) (node (lf 17073763371208) (lf 6626088192068620) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27017941637) (lf 220075) (lf 8319482677219408) (lf 27017941637)) (node (lf 15719492117) (lf 12806265531420) (lf 15719492117) (lf 15719492117)) (node (lf 10892384841) (lf 14526159292452) (lf 10892384841) (lf 10892384841)) (node (lf 30729779) (lf 8597925140658190) (lf 30729779) (lf 30729779))) (node (node (lf 4973805503337735172) (lf 26213891100) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 33738816187) (lf 8949633572697118) (lf 33738816187) (lf 33738816187)) (node (lf 31769177) (lf 13081955302460) (lf 31769177) (lf 31769177)) (node (lf 9024343486091480) (lf 8385584908751908) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 15281266963606) (lf 14183643782220) (lf 15281266963606) (lf 15281266963606)) (node (lf 16546361) (lf 12806275494966) (lf 16546361) (lf 16546361)) (node (lf 120549) (lf 8385306272746504) (lf 120549) (lf 120549)) (node (lf 17347443297) (lf 7331290957248550) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 68101) (lf 212277) (lf 14319978842168) (lf 68101)) (node (lf 122539) (lf 17475181264920) (lf 122539) (lf 122539)) (node (lf 8247326714725514) (lf 14522663326732) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8812479994762410) (lf 12938067865612) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7118946179815563) (lf 203119) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16791892478100) (lf 17342305170460) (lf 16791892478100) (lf 16791892478100)) (node (lf 54893257) (lf 15349719791654) (lf 54893257) (lf 54893257)) (node (lf 34022484723) (lf 6626364143719444) (lf 34022484723) (lf 34022484723))) (node (node (lf 14592728181380) (lf 28496930844) (lf 14592728181380) (lf 14592728181380)) (node (lf 8809174868251802) (lf 17475986571294) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 63003) (lf 16246167885892) (lf 63003) (lf 63003)) (node (lf 66975419) (lf 14315683868708) (lf 66975419) (lf 66975419))) (node (node (lf 22051) (lf 33337176160) (lf 22051) (lf 22051)) (node (lf 5840188786643076100) (lf 14593518774330) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 17610473238536) (lf 28627557) (lf 28627557)) (node (lf 34560932601) (lf 12942094397482) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 43326085) (lf 222127) (lf 8316593774820412) (lf 43326085)) (node (lf 25146780339) (lf 11554844) (lf 25146780339) (lf 25146780339)) (node (lf 31863445189) (lf 17620542750732) (lf 31863445189) (lf 31863445189)) (node (lf 33885115620) (lf 7331837223405580) (lf 33885115620) (lf 33885115620))) (node (node (lf 18564735573510) (lf 213369) (lf 18564735573510) (lf 18564735573510)) (node (lf 33199842983) (lf 27674057756) (lf 33199842983) (lf 33199842983)) (node (lf 8600134121530564) (lf 15971283161130) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8883537143515316) (lf 6909076073117716) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 6564361) (lf 21918965790) (lf 6564361) (lf 6564361)) (node (lf 8201198109) (lf 17070915889192) (lf 8201198109) (lf 8201198109)) (node (lf 128667) (lf 6905775927597064) (lf 128667) (lf 128667)) (node (lf 34560404205) (lf 8316590553594916) (lf 34560404205) (lf 34560404205))) (node (node (lf 15692243223684) (lf 12802238986264) (lf 15692243223684) (lf 15692243223684)) (node (lf 101959) (lf 14183617829964) (lf 101959) (lf 101959)) (node (lf 62245541) (lf 8599298724896776) (lf 62245541) (lf 62245541)) (node (lf 220075) (lf 9020691122784298) (lf 220075) (lf 220075)))) (node (node (node (lf 43855495) (lf 209233) (lf 9023167439884348) (lf 43855495)) (node (lf 7664330261) (lf 27400362012) (lf 7664330261) (lf 7664330261)) (node (lf 106063) (lf 16795911120916) (lf 106063) (lf 106063)) (node (lf 17486886587598) (lf 5992632319232014) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 72329) (lf 211867) (lf 72329) (lf 72329)) (node (lf 14969369) (lf 17488603052060) (lf 14969369) (lf 14969369)) (node (lf 111255) (lf 16797529598002) (lf 111255) (lf 111255)) (node (lf 66973415) (lf 6274247689784356) (lf 66973415) (lf 66973415))) (node (node (lf 41760403) (lf 14594749278262) (lf 41760403) (lf 41760403)) (node (lf 33324599) (lf 27405621292) (lf 33324599) (lf 33324599)) (node (lf 49759) (lf 6274106492733448) (lf 49759) (lf 49759)) (node (lf 130687) (lf 8601226628356132) (lf 130687) (lf 130687))) (node (node (lf 14107824679) (lf 12389920559128) (lf 14107824679) (lf 14107824679)) (node (lf 10890807817) (lf 17350626701408) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 6906326220285964) (lf 119401) (lf 119401)) (node (lf 208143) (lf 16241715605554) (lf 208143) (lf 208143))))) (node (node (node (node (lf 83589) (lf 208167) (lf 13081949796408) (lf 83589)) (node (lf 8199099917) (lf 13764321644568) (lf 8199099917) (lf 8199099917)) (node (lf 7614145052117128) (lf 14526151952392) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29153899) (lf 6626363069977612) (lf 29153899) (lf 29153899))) (node (node (lf 3938827) (lf 209251) (lf 9023448223373416) (lf 3938827)) (node (lf 25414690453) (lf 24452819996) (lf 25414690453) (lf 25414690453)) (node (lf 15187877449) (lf 15972892200996) (lf 15187877449) (lf 15187877449)) (node (lf 65922739) (lf 5851895635134484) (lf 65922739) (lf 65922739))) (node (node (lf 24333593235) (lf 51140636) (lf 24333593235) (lf 24333593235)) (node (lf 33738290859) (lf 8739489411272734) (lf 33738290859) (lf 33738290859)) (node (lf 31765017) (lf 15352409923644) (lf 31765017) (lf 31765017)) (node (lf 17625670865112) (lf 6626916047021092) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 8141337) (lf 27431592012) (lf 8141337) (lf 8141337)) (node (lf 66111) (lf 8880230121902134) (lf 66111) (lf 66111)) (node (lf 120551) (lf 8174474916549640) (lf 120551) (lf 120551)) (node (lf 17347437153) (lf 8597928361883686) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 18092549) (lf 214327) (lf 15970863194168) (lf 18092549)) (node (lf 97935) (lf 12390725860380) (lf 97935) (lf 97935)) (node (lf 10891856397) (lf 29967282188) (lf 10891856397) (lf 10891856397)) (node (lf 15195228749) (lf 16786373242892) (lf 15195228749) (lf 15195228749))) (node (node (lf 9432439138292740) (lf 211313) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 8470687283) (lf 14595394670620) (lf 8470687283) (lf 8470687283)) (node (lf 109267) (lf 16383598976038) (lf 109267) (lf 109267)) (node (lf 34021435061) (lf 6626913899537428) (lf 34021435061) (lf 34021435061))) (node (node (lf 14433815) (lf 25200156) (lf 14433815) (lf 14433815)) (node (lf 16021021) (lf 27400362024) (lf 16021021) (lf 16021021)) (node (lf 113355) (lf 16383609986128) (lf 113355) (lf 113355)) (node (lf 16807942717) (lf 16789594468388) (lf 16807942717) (lf 16807942717))) (node (node (lf 87715) (lf 34142485600) (lf 87715) (lf 87715)) (node (lf 30789702341) (lf 17342305189946) (lf 30789702341) (lf 30789702341)) (node (lf 30726757) (lf 8175711867140104) (lf 30726757) (lf 30726757)) (node (lf 67500280) (lf 17615036641322) (lf 67500280) (lf 67500280)))) (node (node (node (lf 51726981) (lf 204101) (lf 8176268602279996) (lf 51726981)) (node (lf 25146779283) (lf 26862440476) (lf 25146779283) (lf 25146779283)) (node (lf 28105345677) (lf 14522663851022) (lf 28105345677) (lf 28105345677)) (node (lf 122479) (lf 8388193027661836) (lf 122479) (lf 122479))) (node (node (lf 41754247) (lf 219513) (lf 41754247) (lf 41754247)) (node (lf 16929599868054) (lf 17070915889180) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600133718083732) (lf 16795916888106) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8883537139837108) (lf 8597925945964564) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 20574972553) (lf 51167272) (lf 20574972553) (lf 20574972553)) (node (lf 34006726325) (lf 34124382248) (lf 34006726325) (lf 34006726325)) (node (lf 25475661) (lf 6624438387743752) (lf 25475661) (lf 25475661)) (node (lf 34560400061) (lf 8317002870458404) (lf 34560400061) (lf 34560400061))) (node (node (lf 10351222039006754) (lf 14588952197144) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 20745735) (lf 17344721109068) (lf 20745735) (lf 20745735)) (node (lf 118375) (lf 9023160460562440) (lf 118375) (lf 118375)) (node (lf 201993) (lf 8319477576945706) (lf 201993) (lf 201993)))) (node (node (node (lf 9808654857) (lf 210263) (lf 9023579756747836) (lf 9808654857)) (node (lf 15719492147) (lf 33855395868) (lf 15719492147) (lf 15719492147)) (node (lf 6020685853485732878) (lf 14522669618212) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17343766121) (lf 8174063404992526) (lf 17343766121) (lf 17343766121))) (node (node (lf 13380115) (lf 219519) (lf 13380115) (lf 13380115)) (node (lf 31748649) (lf 17063668109342) (lf 31748649) (lf 31748649)) (node (lf 114375) (lf 29979867192) (lf 114375) (lf 114375)) (node (lf 127609) (lf 7329778860313636) (lf 127609) (lf 127609))) (node (node (lf 49100427) (lf 17480967322678) (lf 49100427) (lf 49100427)) (node (lf 17062194719) (lf 33855422508) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 6907425195051016) (lf 114383) (lf 114383)) (node (lf 6886012574026480702) (lf 9023988852385828) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14103628297) (lf 14588952203288) (lf 14103628297) (lf 14103628297)) (node (lf 14114132489) (lf 17488066179184) (lf 14114132489) (lf 14114132489)) (node (lf 15194165801) (lf 5992632050796556) (lf 15194165801) (lf 15194165801)) (node (lf 202005) (lf 8316454993688626) (lf 202005) (lf 202005))))) (node (node (node (node (lf 83591) (lf 199979) (lf 16243057784888) (lf 83591)) (node (lf 14645746213) (lf 7473263518194712) (lf 14645746213) (lf 14645746213)) (node (lf 8177645701662856) (lf 15972884860936) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 8315212942824460) (lf 65919723) (lf 65919723))) (node (node (lf 40704651) (lf 209257) (lf 40704651) (lf 40704651)) (node (lf 32930883221) (lf 17479207775260) (lf 32930883221) (lf 32930883221)) (node (lf 15192072781) (lf 16385209064484) (lf 15192072781) (lf 15192072781)) (node (lf 16271074901) (lf 6625951826855956) (lf 16271074901) (lf 16271074901))) (node (node (lf 28628560517) (lf 26220194844) (lf 28628560517) (lf 28628560517)) (node (lf 33738815147) (lf 14177443814430) (lf 33738815147) (lf 33738815147)) (node (lf 65385161) (lf 16385215355964) (lf 65385161) (lf 65385161)) (node (lf 32831035) (lf 8175028430464036) (lf 32831035) (lf 32831035))) (node (node (lf 25443865) (lf 28505325652) (lf 25443865) (lf 25443865)) (node (lf 66105) (lf 24457035830) (lf 66105) (lf 66105)) (node (lf 124651) (lf 7330599735944200) (lf 124651) (lf 124651)) (node (lf 33880697) (lf 8319477040074790) (lf 33880697) (lf 33880697)))) (node (node (node (lf 9710085) (lf 198973) (lf 16248963387448) (lf 9710085)) (node (lf 62738063) (lf 14039999593500) (lf 62738063) (lf 62738063)) (node (lf 14649952781) (lf 15349981412364) (lf 14649952781) (lf 14649952781)) (node (lf 15195216429) (lf 7331287467587596) (lf 15195216429) (lf 15195216429))) (node (node (lf 9434640312965636) (lf 218023) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 15986880039) (lf 17344184225820) (lf 15986880039) (lf 15986880039)) (node (lf 109141) (lf 29975146538) (lf 109141) (lf 109141)) (node (lf 33484557013) (lf 9019451219403796) (lf 33484557013) (lf 33484557013))) (node (node (lf 48050839) (lf 33328787484) (lf 48050839) (lf 48050839)) (node (lf 16793237037) (lf 24452820008) (lf 16793237037) (lf 16793237037)) (node (lf 114379) (lf 16799283079276) (lf 114379) (lf 114379)) (node (lf 6849983639568037948) (lf 7331290688813092) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 5262036981152760836) (lf 34142485616) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 30791801541) (lf 14045642004552) (lf 30791801541) (lf 30791801541)) (node (lf 30722597) (lf 9020136803563528) (lf 30722597) (lf 30722597)) (node (lf 201607) (lf 8175716430542890) (lf 201607) (lf 201607)))) (node (node (node (lf 10231303) (lf 214345) (lf 8177093236006972) (lf 10231303)) (node (lf 6556824359486610) (lf 29380636) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 31863442061) (lf 14522665423892) (lf 31863442061) (lf 31863442061)) (node (lf 12885191691914318) (lf 8600948529221644) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 54345359) (lf 211325) (lf 54345359) (lf 54345359)) (node (lf 7664855577) (lf 33317503004) (lf 7664855577) (lf 7664855577)) (node (lf 60999) (lf 28366630962) (lf 60999) (lf 60999)) (node (lf 31254071) (lf 8599300335509524) (lf 31254071) (lf 31254071))) (node (node (lf 29031214228) (lf 33328787500) (lf 29031214228) (lf 29031214228)) (node (lf 66157242) (lf 24188577836) (lf 66157242) (lf 66157242)) (node (lf 32815701) (lf 6273006981097480) (lf 32815701) (lf 32815701)) (node (lf 34021423805) (lf 8388196248887332) (lf 34021423805) (lf 34021423805))) (node (node (lf 48057991) (lf 17337741752344) (lf 48057991) (lf 48057991)) (node (lf 60661447) (lf 27678261326) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 5991120222297100) (lf 62771943) (lf 62771943)) (node (lf 199949) (lf 8390121199556650) (lf 199949) (lf 199949)))) (node (node (node (lf 4758337233296296964) (lf 212315) (lf 8177093504442430) (lf 4758337233296296964)) (node (lf 8202250789) (lf 13768073439260) (lf 8202250789) (lf 8202250789)) (node (lf 32132404935) (lf 28362960932) (lf 32132404935) (lf 32132404935)) (node (lf 15195230801) (lf 6626363338413070) (lf 15195230801) (lf 15195230801))) (node (node (lf 47000211) (lf 12528862129176) (lf 47000211) (lf 47000211)) (node (lf 8471737899) (lf 12390737405982) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 31193878584) (lf 102039) (lf 102039)) (node (lf 6777925770117435448) (lf 9018628733160484) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 16005645) (lf 14045667956808) (lf 16005645) (lf 16005645)) (node (lf 50165407) (lf 7190143030029364) (lf 50165407) (lf 50165407)) (node (lf 6345578553394901072) (lf 8385168833792008) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34560925375) (lf 12941557526566) (lf 34560925375) (lf 34560925375))) (node (node (lf 10421728490833928) (lf 20430477336) (lf 10421728490833928) (lf 10421728490833928)) (node (lf 5912387943877871624) (lf 15343269451784) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489412817325690920) (lf 6696319497816076) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 212253) (lf 8316592432643122) (lf 212253) (lf 212253)))))) (node (node (node (node (node (lf 5639) (lf 204069) (lf 8599304362041394) (lf 5639)) (node (lf 10492234942923786) (lf 7190139271932952) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 28104297097) (lf 14522662278152) (lf 28104297097) (lf 28104297097)) (node (lf 17073763371208) (lf 8385169370662924) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27017941639) (lf 215393) (lf 9021519246172228) (lf 27017941639)) (node (lf 15718443541) (lf 24188577820) (lf 15718443541) (lf 15718443541)) (node (lf 8389164252630158) (lf 15349719267364) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12956660216680528) (lf 7331287736023054) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 11416119827) (lf 17343520503832) (lf 11416119827) (lf 11416119827)) (node (lf 25685227187) (lf 7471889933956126) (lf 25685227187) (lf 25685227187)) (node (lf 23374409) (lf 32807643192) (lf 23374409) (lf 23374409)) (node (lf 34559355625) (lf 7330053738222628) (lf 34559355625) (lf 34559355625))) (node (node (lf 5155429569463331854) (lf 17069324955720) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34275683999) (lf 24188600372) (lf 34275683999) (lf 34275683999)) (node (lf 58987) (lf 7329775102217224) (lf 58987) (lf 58987)) (node (lf 8989227831901374) (lf 16789862903846) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 83603) (lf 202035) (lf 16243326221368) (lf 83603)) (node (lf 87719) (lf 20430503960) (lf 87719) (lf 87719)) (node (lf 53843595) (lf 14521858017292) (lf 53843595) (lf 53843595)) (node (lf 62772907) (lf 8315762698642444) (lf 62772907) (lf 62772907))) (node (node (lf 53288587) (lf 209261) (lf 53288587) (lf 53288587)) (node (lf 12943601780884) (lf 24989692956) (lf 12943601780884) (lf 12943601780884)) (node (lf 28105874121) (lf 14522670142502) (lf 28105874121) (lf 28105874121)) (node (lf 6705727369736931380) (lf 8596276678510612) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14592728181394) (lf 27431573532) (lf 14592728181394) (lf 14592728181394)) (node (lf 8809175004832922) (lf 21235810334) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63069) (lf 17622166470718) (lf 63069) (lf 63069)) (node (lf 66451131) (lf 12941289091108) (lf 66451131) (lf 66451131))) (node (node (lf 49689) (lf 42786912) (lf 49689) (lf 49689)) (node (lf 104131) (lf 8880230658773050) (lf 104131) (lf 104131)) (node (lf 100003) (lf 15961199505416) (lf 100003) (lf 100003)) (node (lf 33878641) (lf 8315766725174314) (lf 33878641) (lf 33878641)))) (node (node (node (lf 43324037) (lf 217409) (lf 17624968783928) (lf 43324037)) (node (lf 5514450355327091730) (lf 17063668104220) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105348805) (lf 16247763818508) (lf 28105348805) (lf 28105348805)) (node (lf 34019333837) (lf 9020137340434444) (lf 34019333837) (lf 34019333837))) (node (node (lf 18558289187846) (lf 207221) (lf 18558289187846) (lf 18558289187846)) (node (lf 25683650199) (lf 27409815580) (lf 25683650199) (lf 25683650199)) (node (lf 29181184661) (lf 14526160865322) (lf 29181184661) (lf 29181184661)) (node (lf 34021419701) (lf 16787446984724) (lf 34021419701) (lf 34021419701))) (node (node (lf 48049799) (lf 34142485532) (lf 48049799) (lf 48049799)) (node (lf 16013853) (lf 17069305270312) (lf 16013853) (lf 16013853)) (node (lf 108187) (lf 5779876012365832) (lf 108187) (lf 108187)) (node (lf 34023009005) (lf 9020140561659940) (lf 34023009005) (lf 34023009005))) (node (node (lf 24202527876) (lf 20412643352) (lf 24202527876) (lf 24202527876)) (node (lf 8036082504795268) (lf 14595397822536) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 8177086256685064) (lf 61196965) (lf 61196965)) (node (lf 207763) (lf 8316591358901290) (lf 207763) (lf 207763)))) (node (node (node (lf 39657095) (lf 216399) (lf 8319479992864828) (lf 39657095)) (node (lf 92725) (lf 24441804828) (lf 92725) (lf 92725)) (node (lf 8318658068976780) (lf 15971277393940) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 66969319) (lf 9023573314296844) (lf 66969319) (lf 66969319))) (node (node (lf 54861453) (lf 219517) (lf 54861453) (lf 54861453)) (node (lf 16255315497) (lf 34124390428) (lf 16255315497) (lf 16255315497)) (node (lf 114393) (lf 16246163167282) (lf 114393) (lf 114393)) (node (lf 65400503) (lf 9023436949084180) (lf 65400503) (lf 65400503))) (node (node (lf 7616019) (lf 17480966798388) (lf 7616019) (lf 7616019)) (node (lf 16545311) (lf 24989692972) (lf 16545311) (lf 16545311)) (node (lf 58043085) (lf 9017388024473608) (lf 58043085) (lf 58043085)) (node (lf 9024618898766012) (lf 8600951750447140) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 5513169417) (lf 8736602387921944) (lf 5513169417) (lf 5513169417)) (node (lf 14112034373) (lf 33317511264) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 6273007517968396) (lf 64868007) (lf 64868007)) (node (lf 200975) (lf 12943168139314) (lf 200975) (lf 200975))))) (node (node (node (node (lf 69253) (lf 200999) (lf 9023440975616050) (lf 69253)) (node (lf 8199099941) (lf 12802248963096) (lf 8199099941) (lf 8199099941)) (node (lf 31327621769) (lf 14525078206472) (lf 31327621769) (lf 31327621769)) (node (lf 33347194056) (lf 7329775639088140) (lf 33347194056) (lf 33347194056))) (node (node (lf 52769417) (lf 197987) (lf 9023170124238928) (lf 52769417)) (node (lf 15717386773) (lf 13768341875740) (lf 15717386773) (lf 15717386773)) (node (lf 13040393805) (lf 14527769911332) (lf 13040393805) (lf 13040393805)) (node (lf 64875251) (lf 9020137608869902) (lf 64875251) (lf 64875251))) (node (node (lf 4974933052512019460) (lf 42749980) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25416263339) (lf 7261745772531742) (lf 25416263339) (lf 25416263339)) (node (lf 25473561) (lf 15349993995324) (lf 25473561) (lf 25473561)) (node (lf 17625670871272) (lf 8596691142857764) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 15281266963598) (lf 14595952257100) (lf 15281266963598) (lf 15281266963598)) (node (lf 32317) (lf 8738530559816758) (lf 32317) (lf 32317)) (node (lf 124645) (lf 9018624975064072) (lf 124645) (lf 124645)) (node (lf 33881725) (lf 8175715893671974) (lf 33881725) (lf 33881725)))) (node (node (node (lf 3412485) (lf 219445) (lf 15969252575288) (lf 3412485)) (node (lf 97959) (lf 17337741795352) (lf 97959) (lf 97959)) (node (lf 105037) (lf 15347297047564) (lf 105037) (lf 105037)) (node (lf 121453) (lf 14312462643212) (lf 121453) (lf 121453))) (node (node (lf 72205) (lf 205711) (lf 72205) (lf 72205)) (node (lf 8597930391455892) (lf 17479744648220) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 28105611464) (lf 14527770435622) (lf 28105611464) (lf 28105611464)) (node (lf 33484564181) (lf 8174476527162388) (lf 33484564181) (lf 33484564181))) (node (node (lf 77335) (lf 28505319452) (lf 77335) (lf 77335)) (node (lf 96829) (lf 17063668146206) (lf 96829) (lf 96829)) (node (lf 6237280849675981850) (lf 16795923703876) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 65922747) (lf 15964957601828) (lf 65922747) (lf 65922747))) (node (node (lf 26147) (lf 33865660512) (lf 26147) (lf 26147)) (node (lf 5840189336398889988) (lf 8881055292500026) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 6697968228399112) (lf 30724709) (lf 30724709)) (node (lf 34560669944) (lf 15965762908202) (lf 34560669944) (lf 34560669944)))) (node (node (node (lf 51714693) (lf 198981) (lf 8598068753628220) (lf 51714693)) (node (lf 32662973107) (lf 24172843036) (lf 32662973107) (lf 32662973107)) (node (lf 27567950477) (lf 17622153363468) (lf 27567950477) (lf 27567950477)) (node (lf 31871060172) (lf 9020687096252428) (lf 31871060172) (lf 31871060172))) (node (node (lf 41754251) (lf 214393) (lf 41754251) (lf 41754251)) (node (lf 13081309170838) (lf 27678252060) (lf 13081309170838) (lf 13081309170838)) (node (lf 7755433910044820) (lf 16246161070122) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8883537143507124) (lf 7331288541329428) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 14955029) (lf 26894700584) (lf 14955029) (lf 14955029)) (node (lf 16793233949) (lf 29409320) (lf 16793233949) (lf 16793233949)) (node (lf 8811378329097370) (lf 7327988395808776) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560404189) (lf 8598065532402724) (lf 34560404189) (lf 34560404189))) (node (node (lf 15692243223684) (lf 13764315330584) (lf 15692243223684) (lf 15692243223684)) (node (lf 20746823) (lf 14183622024268) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 9021511193108488) (lf 64342725) (lf 64342725)) (node (lf 211867) (lf 8177090820087850) (lf 211867) (lf 211867)))) (node (node (node (lf 52252295) (lf 212309) (lf 8390123615475772) (lf 52252295)) (node (lf 15718443571) (lf 25188380) (lf 15718443571) (lf 15718443571)) (node (lf 14919441935) (lf 17620544847892) (lf 14919441935) (lf 14919441935)) (node (lf 15195757161) (lf 6274107298039822) (lf 15195757161) (lf 15195757161))) (node (node (lf 107149) (lf 213375) (lf 107149) (lf 107149)) (node (lf 31748661) (lf 13765120643102) (lf 31748661) (lf 31748661)) (node (lf 108231) (lf 17620552712242) (lf 108231) (lf 108231)) (node (lf 66973367) (lf 11429459545124) (lf 66973367) (lf 66973367))) (node (node (lf 41760395) (lf 24470405174) (lf 41760395) (lf 41760395)) (node (lf 33324575) (lf 28479367212) (lf 33324575) (lf 33324575)) (node (lf 48719) (lf 11288262494216) (lf 48719) (lf 48719)) (node (lf 17347436095) (lf 9023439096567844) (lf 17347436095) (lf 17347436095))) (node (node (lf 14103629321) (lf 12527360036888) (lf 14103629321) (lf 14103629321)) (node (lf 14116229701) (lf 17488066179168) (lf 14116229701) (lf 14116229701)) (node (lf 16270021221) (lf 8595176093132812) (lf 16270021221) (lf 16270021221)) (node (lf 212243) (lf 16791473516594) (lf 212243) (lf 212243))))) (node (node (node (node (lf 99973) (lf 214313) (lf 13494268229688) (lf 99973)) (node (lf 14645746219) (lf 14039199553560) (lf 14645746219) (lf 14645746219)) (node (lf 8177095005538440) (lf 14311926571016) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28628523) (lf 6696731814679564) (lf 28628523) (lf 28628523))) (node (node (lf 11278859) (lf 199017) (lf 9023585662327912) (lf 11278859)) (node (lf 32932981427) (lf 24457014300) (lf 32932981427) (lf 32932981427)) (node (lf 15192072783) (lf 16246159497252) (lf 15192072783) (lf 15192072783)) (node (lf 8813030826419378) (lf 5992633124538388) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28628560531) (lf 24201947164) (lf 28628560531) (lf 28628560531)) (node (lf 25684698795) (lf 14040004859934) (lf 25684698795) (lf 25684698795)) (node (lf 56994505) (lf 15971287879740) (lf 56994505) (lf 56994505)) (node (lf 17625670340824) (lf 6697284791723044) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 15901) (lf 17482178690124) (lf 15901) (lf 15901)) (node (lf 31289) (lf 8880504999811126) (lf 31289) (lf 31289)) (node (lf 124647) (lf 8315212405953544) (lf 124647) (lf 124647)) (node (lf 33881713) (lf 9020140830095398) (lf 33881713) (lf 33881713)))) (node (node (node (lf 5511685) (lf 210235) (lf 16245742149688) (lf 5511685)) (node (lf 122559) (lf 12528165338140) (lf 122559) (lf 122559)) (node (lf 14651005453) (lf 14525079255052) (lf 14651005453) (lf 14651005453)) (node (lf 15195228717) (lf 17611010109452) (lf 15195228717) (lf 15195228717))) (node (node (lf 9434638161548292) (lf 213361) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 7664854567) (lf 26868748316) (lf 7664854567) (lf 7664854567)) (node (lf 108227) (lf 17622160179238) (lf 108227) (lf 108227)) (node (lf 34022484709) (lf 8175026282980372) (lf 34022484709) (lf 34022484709))) (node (node (lf 40185491) (lf 51167260) (lf 40185491) (lf 40185491)) (node (lf 32799291) (lf 25188392) (lf 32799291) (lf 32799291)) (node (lf 128733) (lf 16248990390376) (lf 128733) (lf 128733)) (node (lf 6849983639570143324) (lf 17614231334948) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 91811) (lf 33337176176) (lf 91811) (lf 91811)) (node (lf 27567426181) (lf 17479744667706) (lf 27567426181) (lf 27567426181)) (node (lf 28625477) (lf 8316449356544008) (lf 28625477) (lf 28625477)) (node (lf 197891) (lf 6697972791801898) (lf 197891) (lf 197891)))) (node (node (node (lf 6907426824589445) (lf 206149) (lf 8317006091683900) (lf 6907426824589445)) (node (lf 32664022707) (lf 27400359964) (lf 32664022707) (lf 32664022707)) (node (lf 31864494733) (lf 15349713500174) (lf 31864494733) (lf 31864494733)) (node (lf 15195756111) (lf 9021511729979404) (lf 15195756111) (lf 15195756111))) (node (node (lf 73351) (lf 221561) (lf 73351) (lf 73351)) (node (lf 16930540702870) (lf 17345794844700) (lf 16930540702870) (lf 16930540702870)) (node (lf 45639) (lf 16797527500842) (lf 45639) (lf 45639)) (node (lf 126583) (lf 9020138414176276) (lf 126583) (lf 126583))) (node (node (lf 29165431433) (lf 33874049064) (lf 29165431433) (lf 29165431433)) (node (lf 49640628) (lf 33855430696) (lf 49640628) (lf 49640628)) (node (lf 32817757) (lf 7328125834763272) (lf 32817757) (lf 32817757)) (node (lf 34560391869) (lf 9020690317477924) (lf 34560391869) (lf 34560391869))) (node (node (lf 10351220159693830) (lf 20426274840) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 54366919) (lf 17344721117260) (lf 54366919) (lf 54366919)) (node (lf 29151847) (lf 9023435338471432) (lf 29151847) (lf 29151847)) (node (lf 206089) (lf 8389846321647658) (lf 206089) (lf 206089)))) (node (node (node (lf 9291426234108932) (lf 213335) (lf 9023992073611324) (lf 9291426234108932)) (node (lf 7126927893) (lf 34124355612) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485730830) (lf 15347303339044) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195755089) (lf 8314800894396430) (lf 15195755089) (lf 15195755089))) (node (node (lf 4938833749578622995) (lf 221567) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 31748633) (lf 21231589406) (lf 31748633) (lf 31748633)) (node (lf 126687) (lf 29980392504) (lf 126687) (lf 126687)) (node (lf 17345866297) (lf 8174203796737060) (lf 17345866297) (lf 17345866297))) (node (node (lf 12803069781130) (lf 25007276090) (lf 12803069781130) (lf 12803069781130)) (node (lf 50165431) (lf 34124382252) (lf 50165431) (lf 50165431)) (node (lf 130783) (lf 7329637663262728) (lf 130783) (lf 130783)) (node (lf 6886012573489609790) (lf 6626366559638566) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14107824649) (lf 20426280984) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877872708) (lf 17488603052144) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16267907625) (lf 6274107029604364) (lf 16267907625) (lf 16267907625)) (node (lf 205077) (lf 8597929972496434) (lf 205077) (lf 205077))))) (node (node (node (node (lf 99975) (lf 203051) (lf 16380497262648) (lf 99975)) (node (lf 14641547789) (lf 14176638508056) (lf 14641547789) (lf 14641547789)) (node (lf 104011) (lf 16246152157192) (lf 104011) (lf 104011)) (node (lf 62248651) (lf 8385581687526412) (lf 62248651) (lf 62248651))) (node (node (lf 44898955) (lf 199021) (lf 44898955) (lf 44898955)) (node (lf 25414683285) (lf 13768878748700) (lf 25414683285) (lf 25414683285)) (node (lf 15192072777) (lf 16795915315236) (lf 15192072777) (lf 15192072777)) (node (lf 16808995413) (lf 6907426805663764) (lf 16808995413) (lf 16808995413))) (node (node (lf 28635902613) (lf 25007256604) (lf 28635902613) (lf 28635902613)) (node (lf 25145726619) (lf 14177448008734) (lf 25145726619) (lf 25145726619)) (node (lf 56988313) (lf 16795921606716) (lf 56988313) (lf 56988313)) (node (lf 33355323) (lf 8315765919867940) (lf 33355323) (lf 33355323))) (node (node (lf 49695) (lf 28496945236) (lf 49695) (lf 49695)) (node (lf 22007428708408) (lf 17066889363510) (lf 22007428708408) (lf 22007428708408)) (node (lf 120515) (lf 8597237140579336) (lf 120515) (lf 120515)) (node (lf 17346912865) (lf 8389845784776742) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 18098693) (lf 209815) (lf 16798721298488) (lf 18098693)) (node (lf 16380781481102) (lf 14177439071260) (lf 16380781481102) (lf 16380781481102)) (node (lf 5984586550283113540) (lf 14526153000972) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16805829165) (lf 8175712404011020) (lf 16805829165) (lf 16805829165))) (node (node (lf 53811851) (lf 219505) (lf 53811851) (lf 53811851)) (node (lf 8470160935) (lf 17481623703580) (lf 8470160935) (lf 8470160935)) (node (lf 15725791765) (lf 14525087119402) (lf 15725791765) (lf 15725791765)) (node (lf 33484556981) (lf 12939141607444) (lf 33484556981) (lf 33484556981))) (node (node (lf 41758355) (lf 33337176092) (lf 41758355) (lf 41758355)) (node (lf 16793237021) (lf 17066889341992) (lf 16793237021) (lf 16793237021)) (node (lf 128735) (lf 16799286225004) (lf 128735) (lf 128735)) (node (lf 6849983638762731580) (lf 8175715625236516) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 5263726381306497570) (lf 17350645315704) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 28642216581) (lf 14045646198856) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 6909211901459464) (lf 26511909) (lf 26511909)) (node (lf 201987) (lf 8316453919946794) (lf 201987) (lf 201987)))) (node (node (node (lf 18632199) (lf 211277) (lf 8317830725410876) (lf 18632199)) (node (lf 8527424343074466) (lf 33317474332) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 31867640461) (lf 28358766612) (lf 31867640461) (lf 31867640461)) (node (lf 12886153900119118) (lf 9023160997433356) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 106127) (lf 212349) (lf 106127) (lf 106127)) (node (lf 16255315509) (lf 33855422492) (lf 16255315509) (lf 16255315509)) (node (lf 36375) (lf 29977243698) (lf 36375) (lf 36375)) (node (lf 33353271) (lf 9021512803721236) (lf 33353271) (lf 33353271))) (node (node (lf 14863981684872) (lf 33337176108) (lf 14863981684872) (lf 14863981684872)) (node (lf 33872508084) (lf 17066620905516) (lf 33872508084) (lf 33872508084)) (node (lf 24422941) (lf 6624850704607240) (lf 24422941) (lf 24422941)) (node (lf 34019326653) (lf 8599302482993188) (lf 34019326653) (lf 34019326653))) (node (node (lf 60649127) (lf 17475181230104) (lf 60649127) (lf 60649127)) (node (lf 54365831) (lf 17482429030478) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 6624438924614668) (lf 64869095) (lf 64869095)) (node (lf 203021) (lf 8601227433662506) (lf 203021) (lf 203021)))) (node (node (node (lf 9293627408781830) (lf 218459) (lf 8600955240108094) (lf 9293627408781830)) (node (lf 8202250773) (lf 14042952394780) (lf 8202250773) (lf 8202250773)) (node (lf 32132402831) (lf 29973573668) (lf 32132402831) (lf 32132402831)) (node (lf 17343765073) (lf 8315213211259918) (lf 17343765073) (lf 17343765073))) (node (node (lf 47001235) (lf 14594741413912) (lf 47001235) (lf 47001235)) (node (lf 8202774059) (lf 6556821374921758) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 31197024312) (lf 126615) (lf 126615)) (node (lf 6777925770117427256) (lf 6274522567693348) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8194894349) (lf 14183106911304) (lf 8194894349) (lf 8194894349)) (node (lf 66944699) (lf 12531129150516) (lf 66944699) (lf 66944699)) (node (lf 52837) (lf 8596275067897864) (lf 52837) (lf 52837)) (node (lf 9024756340350174) (lf 13078997004326) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 87595) (lf 6415945641256984) (lf 87595) (lf 87595)) (node (lf 31325523653) (lf 14519709476872) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298765205544) (lf 6907425731921932) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 210207) (lf 8598067411450930) (lf 210207) (lf 210207)))))) (node (node (node (node (node (lf 9735) (lf 207141) (lf 8389847395389490) (lf 9735)) (node (lf 49108619) (lf 12527371054104) (lf 49108619) (lf 49108619)) (node (lf 31329718981) (lf 14523736024072) (lf 31329718981) (lf 31329718981)) (node (lf 33347194084) (lf 8596275604768780) (lf 33347194084) (lf 33347194084))) (node (node (lf 40178309) (lf 217441) (lf 8319481066606660) (lf 40178309)) (node (lf 8201194005) (lf 17066620905500) (lf 8201194005) (lf 8201194005)) (node (lf 8389164117101710) (lf 14525353983012) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 124531) (lf 8175712672446478) (lf 124531) (lf 124531))) (node (node (lf 11422413333) (lf 17480959458328) (lf 11422413333) (lf 11422413333)) (node (lf 25685227179) (lf 12803054269470) (lf 25685227179) (lf 25685227179)) (node (lf 31765077) (lf 34415116344) (lf 31765077) (lf 31765077)) (node (lf 34559355609) (lf 8174478674646052) (lf 34559355609) (lf 34559355609))) (node (node (lf 25677346455) (lf 17344202864712) (lf 25677346455) (lf 25677346455)) (node (lf 66944671) (lf 17341499883572) (lf 66944671) (lf 66944671)) (node (lf 6381115388755739682) (lf 8174200038640648) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 131713) (lf 17614499770406) (lf 131713) (lf 131713)))) (node (node (node (lf 99987) (lf 207155) (lf 16793084132408) (lf 99987)) (node (lf 97963) (lf 17062862831640) (lf 97963) (lf 97963)) (node (lf 61710027) (lf 15346491738124) (lf 61710027) (lf 61710027)) (node (lf 65918635) (lf 8597237677450252) (lf 65918635) (lf 65918635))) (node (node (lf 44906123) (lf 197999) (lf 44906123) (lf 44906123)) (node (lf 16792832795812) (lf 24993887260) (lf 16792832795812) (lf 16792832795812)) (node (lf 54894285) (lf 29974097958) (lf 54894285) (lf 54894285)) (node (lf 6705586425683814452) (lf 9018489146722324) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 7471476828873860) (lf 27691621404) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8809175004828826) (lf 17063668138014) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 47643) (lf 14527778299972) (lf 47643) (lf 47643)) (node (lf 66975475) (lf 13078728568868) (lf 66975475) (lf 66975475))) (node (node (lf 18979) (lf 51175520) (lf 18979) (lf 18979)) (node (lf 100933) (lf 8880505536682042) (lf 100933) (lf 100933)) (node (lf 8530729332999330) (lf 16236078460936) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 33878625) (lf 8597241703982122) (lf 33878625) (lf 33878625)))) (node (node (node (lf 51712645) (lf 219457) (lf 7331431348993084) (lf 51712645)) (node (lf 5516420955310679586) (lf 17338547059740) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 31864494795) (lf 16383592160268) (lf 31864494795) (lf 31864494795)) (node (lf 34019330765) (lf 8316587332369420) (lf 34019330765) (lf 34019330765))) (node (node (lf 18564731638790) (lf 203659) (lf 18564731638790) (lf 18564731638790)) (node (lf 33201942195) (lf 17344721098780) (lf 33201942195) (lf 33201942195)) (node (lf 29718055573) (lf 14527771484202) (lf 29718055573) (lf 29718055573)) (node (lf 32943483573) (lf 17612083851284) (lf 32943483573) (lf 32943483573))) (node (node (lf 6414433838244998) (lf 21918957598) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32799277) (lf 17069842143272) (lf 32799277) (lf 32799277)) (node (lf 128715) (lf 5990982246471688) (lf 128715) (lf 128715)) (node (lf 34023008957) (lf 7331428127767588) (lf 34023008957) (lf 34023008957))) (node (node (lf 30648912546) (lf 12389920552984) (lf 30648912546) (lf 30648912546)) (node (lf 8036632260609156) (lf 26872954952) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 8317823746088968) (lf 64346853) (lf 64346853)) (node (lf 209815) (lf 7331841249937450) (lf 209815) (lf 209815)))) (node (node (node (lf 43851399) (lf 218447) (lf 8389848737566780) (lf 43851399)) (node (lf 8202250803) (lf 24979724316) (lf 8202250803) (lf 8202250803)) (node (lf 8318657665534092) (lf 16246155302932) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62770895) (lf 9023985631160332) (lf 62770895) (lf 62770895))) (node (node (lf 73353) (lf 221565) (lf 73353) (lf 73353)) (node (lf 16255315481) (lf 17350626701340) (lf 16255315481) (lf 16255315481)) (node (lf 111303) (lf 16247773780018) (lf 111303) (lf 111303)) (node (lf 66973427) (lf 9023986704902164) (lf 66973427) (lf 66973427))) (node (node (lf 15481371) (lf 13768365740086) (lf 15481371) (lf 15481371)) (node (lf 33324603) (lf 24993887276) (lf 33324603) (lf 33324603)) (node (lf 66435797) (lf 5851894024521736) (lf 66435797) (lf 66435797)) (node (lf 8918858818762940) (lf 9023164218658852) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 14103629349) (lf 8877339877325848) (lf 14103629349) (lf 14103629349)) (node (lf 9816541705) (lf 33855430752) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 10189287729164) (lf 60657319) (lf 60657319)) (node (lf 203023) (lf 13080607617074) (lf 203023) (lf 203023))))) (node (node (node (node (lf 71301) (lf 202023) (lf 8601365946358834) (lf 71301)) (node (lf 6051088909) (lf 8738526533284888) (lf 6051088909) (lf 6051088909)) (node (lf 31329718921) (lf 15349711927304) (lf 31329718921) (lf 31329718921)) (node (lf 33347193032) (lf 6274519346467852) (lf 33347193032) (lf 33347193032))) (node (node (lf 13764332424324) (lf 200035) (lf 9023582441102416) (lf 13764332424324)) (node (lf 5552520258781471764) (lf 14043220831260) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 15187877453) (lf 15352403632164) (lf 15187877453) (lf 15187877453)) (node (lf 64349875) (lf 8319473818849294) (lf 64349875) (lf 64349875))) (node (node (lf 4974933053048890372) (lf 51138588) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25416263323) (lf 13765126950942) (lf 25416263323) (lf 25416263323)) (node (lf 31765065) (lf 14526165583932) (lf 31765065) (lf 31765065)) (node (lf 17625670871256) (lf 9018903611069476) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 15281266961550) (lf 14595960645708) (lf 15281266961550) (lf 15281266961550)) (node (lf 32313) (lf 8949636793922614) (lf 32313) (lf 32313)) (node (lf 117443) (lf 6626362533106696) (lf 117443) (lf 117443)) (node (lf 17347441265) (lf 8316453383075878) (lf 17347441265) (lf 17347441265)))) (node (node (node (lf 5509637) (lf 210231) (lf 16793889441848) (lf 5509637)) (node (lf 85647) (lf 21216902172) (lf 85647) (lf 85647)) (node (lf 14649955909) (lf 14523737072652) (lf 14649955909) (lf 14649955909)) (node (lf 15195231821) (lf 15961736376332) (lf 15195231821) (lf 15195231821))) (node (node (lf 10346568203) (lf 207215) (lf 10346568203) (lf 10346568203)) (node (lf 16792832788628) (lf 14045636759580) (lf 16792832788628) (lf 16792832788628)) (node (lf 43603) (lf 15972892725286) (lf 43603) (lf 43603)) (node (lf 33484564149) (lf 9018901463585812) (lf 33484564149) (lf 33484564149))) (node (node (lf 14430743) (lf 25183772) (lf 14430743) (lf 14430743)) (node (lf 16021045) (lf 17338547101726) (lf 16021045) (lf 16021045)) (node (lf 114397) (lf 15971293122640) (lf 114397) (lf 114397)) (node (lf 65918651) (lf 16239836557348) (lf 65918651) (lf 65918651))) (node (node (lf 84643) (lf 33874049120) (lf 84643) (lf 84643)) (node (lf 5840189336935760900) (lf 24993906746) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 6909074462504968) (lf 27576901) (lf 27576901)) (node (lf 67501308) (lf 16240641863722) (lf 67501308) (lf 67501308)))) (node (node (node (lf 43330181) (lf 200005) (lf 9020281221839932) (lf 43330181)) (node (lf 25146254995) (lf 24441802780) (lf 25146254995) (lf 25146254995)) (node (lf 31863445133) (lf 14521858541582) (lf 31863445133) (lf 31863445133)) (node (lf 33885115596) (lf 8177086793555980) (lf 33885115596) (lf 33885115596))) (node (node (lf 73355) (lf 215971) (lf 73355) (lf 73355)) (node (lf 16930540709030) (lf 28479367196) (lf 16930540709030) (lf 16930540709030)) (node (lf 8600134121530516) (lf 16247771682858) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 8742593090398388) (lf 8175713477752852) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 7656974857) (lf 27431573544) (lf 7656974857) (lf 7656974857)) (node (lf 16793229853) (lf 33317503016) (lf 16793229853) (lf 16793229853)) (node (lf 113245) (lf 8313150821636104) (lf 113245) (lf 113245)) (node (lf 34560404157) (lf 9020278000614436) (lf 34560404157) (lf 34560404157))) (node (node (lf 85543) (lf 14039194286104) (lf 85543) (lf 85543)) (node (lf 27038279) (lf 14595934693452) (lf 27038279) (lf 27038279)) (node (lf 64342693) (lf 8319473013542920) (lf 64342693) (lf 64342693)) (node (lf 198921) (lf 8317828309491754) (lf 198921) (lf 198921)))) (node (node (node (lf 6977933276680327) (lf 214357) (lf 8601229849581628) (lf 6977933276680327)) (node (lf 8201201189) (lf 29382684) (lf 8201201189) (lf 8201201189)) (node (lf 6020685853485732934) (lf 17622155460628) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17343766125) (lf 11289067800590) (lf 17343766125) (lf 17343766125))) (node (node (lf 107145) (lf 215423) (lf 107145) (lf 107145)) (node (lf 16255314473) (lf 21231587358) (lf 16255314473) (lf 16255314473)) (node (lf 126675) (lf 17622163324978) (lf 126675) (lf 126675)) (node (lf 64868023) (lf 6626091413294116) (lf 64868023) (lf 64868023))) (node (node (lf 49102491) (lf 26220216374) (lf 49102491) (lf 49102491)) (node (lf 8471211551) (lf 29409324) (lf 8471211551) (lf 8471211551)) (node (lf 65119) (lf 6625950216243208) (lf 65119) (lf 65119)) (node (lf 6886012574028586078) (lf 8601364067310628) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7661177353) (lf 13764315336728) (lf 7661177353) (lf 7661177353)) (node (lf 11964549641) (lf 17488603052128) (lf 11964549641) (lf 11964549641)) (node (lf 16270021193) (lf 9017388561344524) (lf 16270021193) (lf 16270021193)) (node (lf 198933) (lf 17616110383154) (lf 198933) (lf 198933))))) (node (node (node (node (lf 71303) (lf 216361) (lf 14318905096248) (lf 71303)) (node (lf 14641550861) (lf 14039203747864) (lf 14641550861) (lf 14641550861)) (node (lf 8177644761352328) (lf 14527762571272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152811) (lf 7330050516997132) (lf 29152811) (lf 29152811))) (node (node (lf 11279883) (lf 201065) (lf 9023997979191400) (lf 11279883)) (node (lf 24340417173) (lf 17066889341980) (lf 24340417173) (lf 24340417173)) (node (lf 13040392777) (lf 16247770109988) (lf 13040392777) (lf 13040392777)) (node (lf 125557) (lf 6274108103346196) (lf 125557) (lf 125557))) (node (node (lf 28635900563) (lf 26219669532) (lf 28635900563) (lf 28635900563)) (node (lf 25684698779) (lf 14040009054238) (lf 25684698779) (lf 25684698779)) (node (lf 65385173) (lf 16246165788732) (lf 65385173) (lf 65385173)) (node (lf 128635) (lf 6908391025828900) (lf 128635) (lf 128635))) (node (node (lf 25443869) (lf 27700019278) (lf 25443869) (lf 25443869)) (node (lf 33847865) (lf 14180665039926) (lf 33847865) (lf 33847865)) (node (lf 118467) (lf 9018899852973064) (lf 118467) (lf 118467)) (node (lf 33881697) (lf 8177090283216934) (lf 33881697) (lf 33881697)))) (node (node (node (lf 9705989) (lf 212283) (lf 16795500060728) (lf 9705989)) (node (lf 122511) (lf 12803044293660) (lf 122511) (lf 122511)) (node (lf 14654151237) (lf 15349712975884) (lf 14654151237) (lf 14654151237)) (node (lf 16806894157) (lf 6697968765270028) (lf 16806894157) (lf 16806894157))) (node (node (lf 9434640309031940) (lf 215409) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8470687271) (lf 26872942620) (lf 8470687271) (lf 8470687271)) (node (lf 124627) (lf 14523744937002) (lf 124627) (lf 124627)) (node (lf 34022484693) (lf 8315763772384276) (lf 34022484693) (lf 34022484693))) (node (node (lf 41759383) (lf 42786844) (lf 41759383) (lf 41759383)) (node (lf 8202775069) (lf 24184383528) (lf 8202775069) (lf 8202775069)) (node (lf 113307) (lf 16248993536104) (lf 113307) (lf 113307)) (node (lf 6849983639570143292) (lf 6697971986495524) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 84517) (lf 33865660528) (lf 84517) (lf 84517)) (node (lf 30791799493) (lf 8883529193680954) (lf 30791799493) (lf 30791799493)) (node (lf 28625445) (lf 8386818101245960) (lf 28625445) (lf 28625445)) (node (lf 199555) (lf 6909079025907754) (lf 199555) (lf 199555)))) (node (node (node (lf 3936775) (lf 209221) (lf 8387374836385852) (lf 3936775)) (node (lf 32662972051) (lf 28476198940) (lf 32662972051) (lf 32662972051)) (node (lf 31867640517) (lf 14521860114452) (lf 31867640517) (lf 31867640517)) (node (lf 17075330639) (lf 8319473550413836) (lf 17075330639) (lf 17075330639))) (node (node (lf 54337159) (lf 199555) (lf 54337159) (lf 54337159)) (node (lf 8668436843023510) (lf 17483234322460) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 61017) (lf 17620550615082) (lf 61017) (lf 61017)) (node (lf 33354359) (lf 8175850916707348) (lf 33354359) (lf 33354359))) (node (node (lf 20574709896) (lf 42778668) (lf 20574709896) (lf 20574709896)) (node (lf 33872508084) (lf 14042952394796) (lf 33872508084) (lf 33872508084)) (node (lf 25475613) (lf 8172550771186696) (lf 25475613) (lf 25475613)) (node (lf 34021432029) (lf 8177090014781476) (lf 34021432029) (lf 34021432029))) (node (node (lf 5299825683971458054) (lf 20430469144) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 60658375) (lf 17482160595020) (lf 60658375) (lf 60658375)) (node (lf 27577895) (lf 9023985094289416) (lf 27577895) (lf 27577895)) (node (lf 208137) (lf 8600952555753514) (lf 208137) (lf 208137)))) (node (node (node (lf 9293625257364484) (lf 214359) (lf 7331843934292030) (lf 9293625257364484)) (node (lf 15717393957) (lf 12531118139420) (lf 15717393957) (lf 15717393957)) (node (lf 28105873095) (lf 14523743364132) (lf 28105873095) (lf 28105873095)) (node (lf 17343766097) (lf 9018488341415950) (lf 17343766097) (lf 17343766097))) (node (node (lf 39660179) (lf 21917349912) (lf 39660179) (lf 39660179)) (node (lf 95803) (lf 21235783710) (lf 95803) (lf 95803)) (node (lf 114327) (lf 28371355704) (lf 114327) (lf 114327)) (node (lf 16271069753) (lf 8314941286140964) (lf 16271069753) (lf 16271069753))) (node (node (lf 7612941) (lf 26221264954) (lf 7612941) (lf 7612941)) (node (lf 25684700831) (lf 33317511212) (lf 25684700831) (lf 25684700831)) (node (lf 114335) (lf 8174062599686152) (lf 114335) (lf 114335)) (node (lf 34560931575) (lf 12254361707558) (lf 34560931575) (lf 34560931575))) (node (node (lf 10421728490834980) (lf 17062862802968) (lf 10421728490834980) (lf 10421728490834980)) (node (lf 5912387942937561096) (lf 8954181137791096) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 6489413298765219880) (lf 11288799365132) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 206101) (lf 9020142440708146) (lf 206101) (lf 206101))))) (node (node (node (node (lf 75403) (lf 207147) (lf 16792815695928) (lf 75403)) (node (lf 14645746189) (lf 14588955371544) (lf 14645746189) (lf 14645746189)) (node (lf 20748875) (lf 16383591111688) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 8596687921632268) (lf 62248619) (lf 62248619))) (node (node (lf 53287563) (lf 200045) (lf 53287563) (lf 53287563)) (node (lf 32932981413) (lf 14043757704220) (lf 32932981413) (lf 32932981413)) (node (lf 11829656495364168) (lf 16797525927972) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 16808995381) (lf 7329639273875476) (lf 16808995381) (lf 16808995381))) (node (node (lf 28635900549) (lf 26221245468) (lf 28635900549) (lf 28635900549)) (node (lf 33737762475) (lf 14589760677918) (lf 33737762475) (lf 33737762475)) (node (lf 65385113) (lf 17620555333692) (lf 65385113) (lf 65385113)) (node (lf 66976507) (lf 8386134664569892) (lf 66976507) (lf 66976507))) (node (node (lf 14873) (lf 28505333844) (lf 14873) (lf 14873)) (node (lf 35395) (lf 17341768319030) (lf 35395) (lf 35395)) (node (lf 120483) (lf 12937530994696) (lf 120483) (lf 120483)) (node (lf 33880689) (lf 8600952018882598) (lf 33880689) (lf 33880689)))) (node (node (node (lf 18106885) (lf 211265) (lf 17623358165048) (lf 18106885)) (node (lf 91699) (lf 14589757504540) (lf 91699) (lf 91699)) (node (lf 5984585725245949964) (lf 14527763619852) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 6561611630829422668) (lf 8316449893414924) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 53811845) (lf 199029) (lf 53811845) (lf 53811845)) (node (lf 5588619561984091158) (lf 14183613110300) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128983214411523140) (lf 15349720840234) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484548789) (lf 13488899518484) (lf 33484548789) (lf 33484548789))) (node (node (lf 48049811) (lf 33865660444) (lf 48049811) (lf 48049811)) (node (lf 16017965) (lf 24989692968) (lf 16017965) (lf 16017965)) (node (lf 114331) (lf 17623919951980) (lf 114331) (lf 114331)) (node (lf 34560407285) (lf 8316453114640420) (lf 34560407285) (lf 34560407285))) (node (node (lf 5263725831013024772) (lf 17488621141116) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791797381) (lf 8739769926326344) (lf 30791797381) (lf 30791797381)) (node (lf 62247653) (lf 7331424369671176) (lf 62247653) (lf 62247653)) (node (lf 203659) (lf 8386822664648746) (lf 203659) (lf 203659)))) (node (node (node (lf 37556871) (lf 212301) (lf 8388199470112828) (lf 37556871)) (node (lf 8527149196461202) (lf 33855393820) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8318658068976836) (lf 14525081352212) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12886153900117070) (lf 8390117173024780) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 27824823947) (lf 213919) (lf 27824823947) (lf 27824823947)) (node (lf 14970409) (lf 34124382236) (lf 14970409) (lf 14970409)) (node (lf 60951) (lf 14525089216562) (lf 60951) (lf 60951)) (node (lf 65400563) (lf 8389843368857620) (lf 65400563) (lf 65400563))) (node (node (lf 29031214216) (lf 13424772803636) (lf 29031214216) (lf 29031214216)) (node (lf 66157236) (lf 24452820012) (lf 66157236) (lf 66157236)) (node (lf 32815693) (lf 7328538151626760) (lf 32815693) (lf 32815693)) (node (lf 9024618900871388) (lf 9021514951204900) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 31052353159) (lf 6555171302161432) (lf 31052353159) (lf 31052353159)) (node (lf 60657287) (lf 28483567700) (lf 60657287) (lf 60657287)) (node (lf 61198023) (lf 8172551308057612) (lf 61198023) (lf 61198023)) (node (lf 206093) (lf 9023439901874218) (lf 206093) (lf 206093)))) (node (node (node (lf 9293627408781828) (lf 207763) (lf 9023167708319806) (lf 9293627408781828)) (node (lf 15719494197) (lf 14180391872540) (lf 15719494197) (lf 15719494197)) (node (lf 8389164252632262) (lf 12941295122468) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17343763025) (lf 8597237945885710) (lf 17343763025) (lf 17343763025))) (node (node (lf 47003283) (lf 21917384728) (lf 47003283) (lf 47003283)) (node (lf 8471209515) (lf 12528176360478) (lf 8471209515) (lf 8471209515)) (node (lf 8670640303869078) (lf 31730751544) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770114281528) (lf 11704337454116) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 5119330265992800268) (lf 14595423774792) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 34275686047) (lf 8738255413472308) (lf 34275686047) (lf 34275686047)) (node (lf 54885) (lf 9018487536109576) (lf 54885) (lf 54885)) (node (lf 9024756340341950) (lf 14315952304166) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 10492234943190562) (lf 12389932099608) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31327621831) (lf 14521856968712) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298764681256) (lf 7329638200133644) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 198949) (lf 9020279879662642) (lf 198949) (lf 198949)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a85fa122904a3df903a85b84052d6db8e2e7835e14f839a02580a66a69b8623188765ab842e869457715c9b9615d9b6214f88e33ac86bd15dc5726e58b9e0d785761139b221099a9a21bc0960e4472f1199aa915dc65a6c285726e5872e2e783526d1835e3a58c963088c3230f9b926c88bb21199aaa04b80b610090363dd901a0ec856a0e385326cd45736c2835220d9abe6d1835e2d99b36328856215b9b7e15d9b6215c9b8a2e2839201580966a682fa113846a6c89b9230b842604a816610087cb8688fb115ccb666cd85626d1856e6df85766d883522eb83d615c8e623999b8e2e58c963088c3e6c884666aa812e6ac901a3dd9036102867610045736d183d62eb8dee2d68b666cd856215b9b7e15d88366af8d4a2fd87c64608d5245f8f6e405857115dc35e1489ac515cdb4637b8b5a20d9abe0f58bae3528bf61f19182354918a3e28fee4618f824298bee15d857215b8d2e6d896661f687ca6e147db1d080a62e887891f2c8366af87c64609b460f58dee2d68d2e60c982a60b873e1d3807a1f687ca1d789c243990ee3e68f9244090c6477a13a2389b8e21b8c7633c8af65b648e3453911a2eb8b5a0d498322e58c9a3088c3230f8b0e6e49b223448ce66ac8ee2330883e238613b26989a22b38a2e0bc95cd599c8366af885a5999b861cf807a1d756676d89b4615b9b7e20d9abe60b87420298ba21e38aca2678a2e5999b8e22d9a9a01a82fa84e8221599ccf23369b9a6e48ef73bd8f61460c97625e9b863f8c7420298ba21e34d4b6d18dee2d6856e6df8b666cd88366af835e44a912e3db8f764058fe244f91823548d4a25d897a2c29b861d080a62e887920e6885a1489b625999b8e321842a869c44e6c8566722d96666a6619f30f8415599db620be806a6d183d62eb8352170821600383a9328db0a20d9abe6d1a1866e1873e2dc807a25e8ca26e28dee2eb83d65998d52398a19e4058f6e426912a1d78bee2168c6e3279b8d867db460f58bae0e9c3520e9421b84e8219599c3d62eb835245f8f6e40583a5328c8366afa1866e1897a2dc8b666cd8d2e0d7982e2e283920e3801e02585226a69b620be872e599a19e8699b22398812a1098ca2216a189599da9a6af82fa5999b85869e1866e188366af897a2e28b666cd835e0e385220e480966a69b620be872e0078b7234b835260ba19e6c8812a109a18a2168c9a2c98c223038de6354840245fa1a346b9031867cc3e32584163a884962699521866cc3e32656676e388c621d843e5354b670d488366af9b460798d1615a84924118f6e426917e8619b861cf8b7201e897a353875a3798dee1f18c1a6e248370d7809e20d9b8e2e5839120dc09e6d1835e5999a9a86584ca14e852e1519b626cd9b96399835a3458b660e48b162e29b8a37b8d4a45f8f6e405904620d9b0a866848e17b85fa6c8813a105619b159a18f1169b7d20dc35a0f5856a20d5667027835e0e2a18e6c8809e14e9b6210fa186599483720d800e12456670568c5a0d79b8623188760e49b462e29b8a59983d61129b09863c12a10ba196863853a6d8619702788d30d78389231c8d229988c5864d1463efd0fe3ef618f1328c2a0d5852e1519b466cd9b9617e8b663998d16101903240e8f6e3df917e4128d4a171848d862c0721cf852e14c9abe6e582fa25e81721d791433ee90a346390a11aecd1e13043870279abe0259a9a01580221cf835e2c68b522e28b962e783866e29b8e6e5887625e875e42690a23db8f7e40590324468fba450a18a6c8835630a812a10b840605c8c8617b82fa39886ba6d8618b11584521129b926aa9b0a3098baa02d83522c383b2345856212f9b35861c35e0298ba20e4616f04b9aaa04a81c66a650074639005314cc5205484156becb9e34784c20088399448cf7e4488b0d6b1c60a12d84ba0088b1a0e64c9f3278b163285ab30d580b60ea4ffb4758ff9596cb86302562717985c617a93d91cbdb626e6872e6d155e702c8bae0ea55e30528a99576d19a4679085307cc1e57696262f89621307cc1e5798bde5784c1f2f98bea5964c1b3078b12306587761d9ac613a9af961dc4f213b9ab1203cae685b47fb20387fa27f587361c987627f61833108cd585fce5e3968b4d85ee15e0c88c470b6805120dcbae0eb482b20d89ce20a4c433118c422a6617728e82bd85cd1062ffd1be4364bfb2ff8afa2fe50cf46f91053bbcaea27f8eee2a64f973e590cd252cae61ea8842252890185bc7aa242616b3958f01859ce4a3b3466f28f82bd191c2ce19b86050b0cc522a642af0b089d60ab46431918a9619061632ea8c2e32d615f09e82d60c8615b3228c8e2d36157855954a19894d9855c6661a296c9854c2de0c5614f16c86c6852c48215f6147120865e147614333a8ce2832613f84f964e0cc944d5bfd6fe50485b250056ff17585c25bf613f0d2833a4f2613b6af829a6d1413704d813e2a6613707d84bd6b9c34e0df5a976b9806e0189a956b9dbfa0169ae5) (ReplayFast.packedGroup 6 0x46f906d1b9ce321b9505f475905d8a8ccc6425629f87e9191439d1d643989c1425cdce3758b4d267ca3226750934259091432d176432629b3628ace3b1614b36c85ba852464712086458a5caee1bfa1518a4c23a267628f287a28b2f78dfd87be17e87b6287284893a2bd61ef1ba864a19384aa87b62832f08c1189fc136014627b3728e1d89dcb8a0e362732b3899d252c1ba252626f1c085a189aca963b150674679065899cdc636f8b4d872e1ca47462633948e4e2d3625f024824200f8181896c96e3938d29895caea39586fe3c2625306d8901893c9662b2899d892c96626762471d88995890c94e21088c188fcb7e325623b2598995444d116444623730c879188cc1f612d622f2eda22b2df8c11889c46216a62233318cca2d3621f3578d7a2d3621b1258641885ce3619a8e71884c4827f8620f1258649882ca3e0ad620728fa1d5880c2da066831187fd10287ed1d64745b9b1a49b9987dc49616861f32b78dba1b58ee11b9cade36e86e63b861ef1048b4d87acdba1b5a1e1436d1be46e50b347090de26147f71fd90da46f90b159ac48218150df46790dd525d66a52561e71bb8286854566b0d19669878cade38c8f1a6e68ee246ea1df46f91d9876cbb63be50cf43391b9875c2760ad61d33558d6a2d34ff746f8ff5873d11244591a5872d1d641f619f09d8dda1685b9b3c69b9738c8e716e4c26e8545b8f28b8e1d6cdc2da0c5437f01f837d6c2caca1d889996afc0f2405d01646b8f9d2f3cbce2f289fd6aace5660ccdda3bf40db0d88bce03650332cd8b3e07f84c138ac0920604d232df8c0d32ccb8230347932df8c99001c0066af472f3b68ce632c46af0718479001e1ce872837a6cd821a6ba844e6c880066e384221cb40071ab9b621139b220869aea0d3800617b846611a9aaa6e4812e30b8bb245f84091abc44e6c8837a6cd821a6ba84de10686ad1cbce2a1abc44e6c8821a1cb9ae9001c44e6c8837a6cd821a6ba834e119846a6aa9b9230b8bb26ac901640691ae46c8ffe44786ae1e49b962dd8d160e080062c347933ac86b51abc37a6cd821a6ba84ca13b86ae3ac9b950ffc14e2a6437b6af836a0869aea0ff844e6c8837a86784226d89b8e3489b9a1cd9b450dedabe0ff844e6c89832874821a6ba845a1199b0a0de9aa90ffe1d26af9b460869aea17b862a1829b226d884f610687923ff91ae40c83fd874dabe873db460869aea0f1a1cb1169b096b1ca3e0ae4d233a986b5165c36a34885966b183c1867c21a8679ae9871c9fa0ae4d132df8d1186fcdc23885abf6df871e6d158336d1821a6ba85021419abe6e590370daa1c52bfcb9a365472f0de872d2becc2e87047930869aea0d387910dec0b60d38afe0ea8afa2c0837a86fa1c12bfc34e405901a46b91b23ff90360de8afe87047930de98320dd8b6e6e587926e361c707d85361ae61c304b84011d7c73e21d875d431c09206090c61af489b2a68136226818186fe1a23ff50ab43f90a9452cf6e3ff43ff0869aea0d3846a45283fd86ec18286dc89e22e8a9986cc7ae20c61af0f39b0986ac1f6869c092090619f10c841a10d9a9a6c89b8e863c13a867618b30a8c8585bcbba2d3613b1ec80516e1c12a05c475b1cf897a1d65afb26382516b1c03213147932e3821a6ba805601f807601b9b866af9a9a1d089921e458330d38b76144837960aca2a27f56af2e08c11599c0a2264825138ac4d26d140db03683c1386ce1a2748e29462cc3232551870b982e20144fb746c8fb5460cad23b1517f40e88fa6ac514b30b9b913dacf6a00551270b886493dccf7200550ef2e58c95431ceba3a4813541dc7421e4c8b61e4504b1cf8b7225e875d0e6c35e027853a0e6504728a899d407c8ae2258a993b4d1ae4114ec33b08a6a3b44fef1d087913e6c0da27f4f932ed8c113e3cbb63034f8b429915a461438b0d780960e24f830d79af93dfcb0e40691b24474f773e391493dbd1ae4054d4b0d780a62e883952f1cbb63828c0d23ecf7e40748372c38f8e44940d31d180d223e8bc61f0471730d8c3a2a643bf2d380520ef8b4e0148dde0a285a915dc35e2e78d1e0e6802212f43873a78e0a365421b08684ca0e14573406856746c9035086c572863857215d8386159821915dc35615d45670e1857617d85fe15943878619b860d7838e0e18389159db361489b61086db4608685661c59b35086c8368619b863529b4608687171488715344cbc2303421b6af9b9625e807a6cd81e634490463db8fde0864d4b6d1835e2e7838e14f87171c59b6115dc44a6c845730d785726e58b9e15d9b6214f838d344c1e61224ca330f8c952d9cb9e21bc35e21b45776d185761c59b7d2d6e1a241d457715c9b966c2835220d9abe6d185766e38b5a6d8844e6c8842a2d9805602580a66a69b8623182fa04a8b6a21d96ae86281726cd8fb2079856a17e8f6e41184892d9c5726e585762d69b626e3844e6c8842a30a8b9e6c2835220d9abe6d1835e0e685326cd81e6)) (q (ReplayFast.packedGroup 6 0x28ca34544dcaee85e472f2ea872d447c5b2851511b145a3690dfcb7a0df51172b19b993b8c352870475f2da875d2bdc3da57943a30d483a1124c35a124448f0d6848d122c35a12243ab0d483a90ecc3520ec44030d58401101c356101440b0d584091d5c73e1d54987257898525fc95e25f4ad72b58af52b7cade3b8430b2b883093b9cade3b94edf2b78edd23acada23a48df2b688dd239cada23943830d383810ddc34e0dd4a5b4458a59270d116270401746380153f9d18e3f94fa74638fa543ad1b243a4f7346c8f71427d1b2427500346c900143fd1b244f502f45d902d40ad19e40a50fb46791993f6d1be3f641eb46f81e942fd1be42f505746f9055410d1be410506b475906941ed07a45850f741e9135435d07a43550af41e90ad3f4d0fe3f44fab43f8fa93fad15a3fa4b0f46b8b0d3dad1ae3da50f346b914d3f1d1ae3f14b0f4468b0d43ad11e2c34a5b43e8a593f6d0f629649c343c89c13ded0ea27041eb3f681e9005cf7a00543af0d483ad8a1cad68a143872e08385891ca2a2b2a2458dbc26e0c54eeb2b78ee91dbcace1db61db2baa1d98d5ca3e8d5623328ea36d6cdcaee6cd4bcb0daa231165cbca165504b01e90492bec3562be46bb0da86b93e0c5323e0457714c857585acaea85a43970d783951e0c7421e0478f1d0878d34ac96e34a420325c82010e3c35e0e343930d783910f0c3620f049a725989a5266c96626649a325989a1215c74a21547871d087851e2c7421e249032b989011f0c7461f044170d98415241cae624148ff2b988fd242cae6242490f2b9890d3c2caea3c24efb2ba8ef93c0caea3c05aeb0869ae9130c36a13044c70da84c512fc36a12f44b70da84b512ec36a12e61370daa1358ecc27619b431f2bb831d0c4caee0c443172bb83153bfcaea3bf4f072ba8f058b9c6ee8b9630f38fa30d896cdce896618f0d9a18d314c366314615f2bba15d8ebc26a0ac43232bb83218eaca2e35b8e1d8e9c7aa25488318e8c1b28e7c2de1bd831b2bb83198a7e29e37e639b3a588c58e5c95620963932ca8c0d1dbc966360876d876cdd6876638b27e82b58e0da9270583da71e636b142851a79263470ad82be08aa2b5880caee880469b35186998cec11a09ba17542dcd0642ce33a42d469b2578ac61a690b18b5d0e247262cb2e28c1142cce7208490b1066c19a069805189dc82a2098b822ef8c0d89bca9231556d308ea2c9474d1d28c056c7248a3415aed5da1ce55f324e8d054adc35e89d51d34748e3e4ada30e3d58aea370846a3be52b752583464ad85e65b852b78e08666474834638f8aea0ca95ea5b896de09b8f4a8d1873a421919e466a2be5b894965b78be22ba96d228785ca37f96be36a870a3c2846e0c751d38c0a2d652583464748a3e28ea369474c34652592b647485be17496be5ac82764ac92ae8c2866e8e4a205474e2d60d196ca5ba86ce38e8ade19982ce5b7a30a3ca826e1ce907e475906a47486068778ee211f96be36aa26d4add4968e285e616f85d25b196ba09d92b64ae832a0ad82be57ca393089a2b60b6a2fd8e2e38219983465ba8e3a1b3a3898e3d0921ce638b2b796e23c88dae3b8a38787287398e0c3468b596c98dfce463908b4d8dec94e22f637729b8a963b3637346790b58dae36a5b4636f09b811a0ac630b0caa3098dad6ca5b896ea2fa8a1e3c885e636b8e3a1b3a36737f91928d8d1d62b791d23b8635f372a35b35c8e1d877ce3a2b786e236e8ee141be1de41b63573728e25191ce3a1b886458d4cd7238662532bb87aa254a251172c5ca36c8dfd8d3e2b60af629328ca29160ccaee1c298318d2c17e014498325789818d1c6c206c831d8d0c79a1fc633f342919a8ced19e45b627328ba2718cdc35e15363333898bbe27f632f3d5a3233708e1d8bec54e8c885518b5c32a8be4f8700590fe3e149971bc8995883c4961baa20e0b882e68b56293362a291267c9662b3899d8cac2e62128a996aacaea6aa63270fa9afd8c8c09e0e45b1727d82b1438d1164385af76e89af60f39b15430d1d6430631f39286a635c8ec5883ce4a1a9a20d89cc96689c631b2578a0e0848d422ae8985891c9668915b0b2599b098c0c3468c0517345d91718c5c9d627e8e1d8c4cad23af4997125a19d1dbc76e265630f2ba8f563708efd411c9662b38d8a4115b931bf8aea6e4630b0d195e989ccd6e89c63072bb9b91854caee85463030cf93f18a4c9662b3a2918bfc26e2bb83120af82b606682268ad62fb0d1833e57a93f28bdc26e8bccaee1bda15146ecdfa167c59e46e62ef43690818bae2ba37e422f08f822e01462e72bb82860b783218b8c9f627c85a18b7cace3b362db2108a998b5c27616685a2274a2b60ed82ba8b4c232014459f46f9195166c59a27e859d8b3ce3634f867239c62cb09da2c728c82b58b0c95e34e8985879caee8795aab1bc9aa98afc11a85d62bb2ff91958adc10e04080518accd4237e62af36ba1e18aaca3a0ad506315f8606418a2a7) (ReplayFast.packedGroup 6 0x3183c1993caee4ed948e0cd95b9992d8020f498e1991caea98497ee3cb97d5320cc263206163236a161990c0ae03a663f487a2b5452d14a980663b2bba62b989a62998dcaee98d95fb1b686d61b395f998dcaea2bba6365c786ca58166372ba8aee1b186d25856633936816598bcaea3a58f5d98ad45e0d195dd989c32a0ce94b1988c306062661f02ca5f9986c71211685a5985cf523ca8f3e5f743af02c83ad984caea3c8a60f3d38f365f7660b29e8aea2978f5e3d88d723b345871618711981cbaa2fc660302da5f997fc2a203a65fb2ec83a997dc0b62eb83a997ccbf297bd0f6409437701b837597ac4fa1409e85979c2a693465e301c87564508169977c0626b965db01b9ae5975c0f2758d0ae3eb531f4c79d621439e214c7c4e21379d314c6d31e4c680513c7cdae3c78edd5e6cd1e12f57875e1977a24897995dcc9365dc65d324789265dd577324a893a5dc5787246892e5e1659303082a696465cf28b8ace35ba23985ecf1285e65cb2048b86023878d45dca3645d65c728489222b565c3284a5bf2aa8ad596ed1e247990ca44488de26a8ad596dca3204382360ac65b3284893a095478b0238b86204878996bcc3e2e58c995a0cbe22f7968196ac0960605f0349c8bde4915b4b6c39e5a77a83d26bb5b0f6d283c60f79b0d6d2db4a0f29f01969d17244365a32e48b9a3b0659f55b8be2529659b52d8bde52965972b48c8e3b26593021811d963e58e79d841e71d658f109841a6ff658b7dc9c2e10c9e09961c55e957c1f61315c27961a55e70984226fc655f10ba55d961dc7e79f841e7de5c3770d842610c9e1170ddc361069c05960c42e82e657f07181da240657b7ec841a7b3657795da57a7e28426723657b10a843e70a65778259f6a10b9c6d95cd3562f793012b0cb962b0839195bcb960e45bd701d807e01b9bd595ae56a95b930624d92f595bc93a24b932595ad34e4c089264cb65672e7838d958e492303655f10e9e01956c4ee77364a381484d27a75c4b9288dfd707dc1e95684221079c49956de3a10b9be9707df4a77e843a7075b376cd8051955c03e0946553954a556790850a74b6557141850275c65537f69d621469e21953cb960e3654b02482512b0c02600a90950bfcac205882fd951c4520c64f033c08f06375a261950caa62b5653f2a989362b5653b2a9892e2b565372f5a4f194cc09e0298999294ca52237652f2e38d95949e23a949a24994ae24a88e81f6949c0a2090652329a8a6e1935b0b28a9b09947cc3a215651b28a8831945cb263026513024809a266650f9398c470668283939831e0c68282311650b4258f05941c19e06a8051940c09692e64ff898a2a33bfa2a23c064fb2a388bd93dc2de0c664f327589f620b64ef255882993ac7ba06b8901939c2d609e831591de4761d564e337e859e39e506f3ea9131191c64641ba1dd937ce4a19261c30a0a1c1270c9c237f614b38d8c6e39d46df09986dd416cb3632646df1b7a149296ca5a472451f261905a14764db4018fb9935cc7a39d636334fa361934c1ee0a364cf027a4cb2e78395931c0a23fb61ff3baa1fe2b564c320587fe27f64bf2ef8bba27f47f724c87f5924cb8292442570958ad592ecb960e564b706d831192ccaa28ff64af1d4898192ae2d66e564a734fa29f38ca29e2b764a38738ad5927cdae36c9741926ca0e34e8ab68ff505b43890598d8d1ba8b342578d89101092c2560088249925cd3a37e64932df8ec11a6ce321a6648f30f90ed922c74a2a664872eda261920c0960e5647f30c8b4d91ed0a21d5647742b9011469cb921e241bf0b681be0c447c31f089fd270c9c2469647321288cd91bce563c2646b27c8831919c7aa23f646309d82bd917e20244f645b856a37e3af645704682ad914cdbe34a61c7274a1c5913cb9a1e3644b1e69199911c1ae01464431e38b92232643f066832190ecbea17264378768c1190ccf5638fa42f3708ef990ac4aa34a5b172739b15851cdba85164272e88fed908c9fa0af641f432910d906c26e0af64171d3882d904cdbe12e640f3328cc6874640b30c8c99901c74e34ba239900c70a0c547f71d48ab21fd89818ffe2ea26163fb02687898fdc9fa0c563f32a388cd8fbcdda1c28f098fac6fe8f9ce563bf47f33888bd61fc63e326f8df98f7c8462d3449b374849a34a63db2948edd8f5c40e193463f18f8a998f4c2de0c863cf00f82418f2c7aa24063c721288c18f0c08e1e163bf1c383218eecb8e32563b72118a998e6e2461d8a39985ce17225f636b0a59b4d8d1d05e85262bb1c3a30d3e5cf9645e628b07c8311870c27a014617b36ba14738c8add45dd17620b5b9b8ae897d369c84223f4d9b3698b1a36655e738f8f01475cf468a2437b0de821a15351bf2e1878946ccac638d867a39c51af38f8efd467ce3e3be519b20f88dd463c496166517727c8e21458ca5239d515b2108901453cdca38850bb021808e26647771dda23921ec91e31b887a23790c242e513f))) (q (q (ReplayFast.packedGroup 6 0x1b19535237c2861c0831d1e9c1ba33489091e8c83e32b8eea47791e243e906643291722378d0634089ba26a87a21e98be22f68c5e15f858237e8d163df83a992bc6621ce614b2aca4ad581c6c61b396055e1cabe85247f728287f5475ca1247557735dc9785974c92a9744bc72e08bc597ac27a0c44963142a5e907ac96207a661b3c8a6196e8caea6e858172a89815264cb9a26453cb38c93c9979cbb634840c3030a5e596ac13a96a640302288d10dfc286900434f0d3837d1d7c0721d764cf151a4cd1dbca2a1db661b38e86ce9636613128a259982ccae2948ee5963cdae2b7658b8a1893a443a57345c8d0960ac96660a62eb34ea2ea25f5b97248879a23751bb36b91ba6e5487b20f8abe21e613f157854a3478d9184bc2de2bb8e4a2b48a997cec2de0c45ec709b82be880a2b56e8c96a1d18a3e37089fd6c3c66a8525af780d9c5621da029692cd723b05a476919a4a13f85127975a4b80da0de1419e7d691e0827b584f68375a332cb8b1e30359cf673992e13b9a79686cd3a84b59e76bd99e60fa83e67984d971d08b422c78a32266a23a08e8d950a9c2a627f59fb9549d8a1349d4967aca963b259e76e89f3a0f29ec5667e5724d359936c39e59661c7421d18a3a20b596b93ca175626e58e96253170db9c2610d9c3518cc6322a652fb37698994bdd2f6246892e4be52f74c589224bd595f1d087460468a3a209595728fa35d4cacf524ca594f28b8999638ca3e25a8746372989b09d89fd622c28616a532b2d38f4a4d58f2a4d98dc22ba896a1d1984e28f89fe09b9329619c32a49a584f48098070cf92694d1cd7228fa32d4cad80649a53134ca93121d49345610c13a10550b3249a34242c8d0960dc1a22148901605ca062b54993264878d4f2cf1a87c4e7b1bea3e539bce6e2928e794f0cc7234050770268b9241d4f5b664841a689458768c986e613843662245233c597e50c9c3263d69866148a63a9828a7e29ea65e16198c24f2845a112864d0c9d81614886a661989ee27281d60af832662693c29a3a6394f0d81614886a60c9989a684986607598420a889ea2bb8a5e272853e14e8e1e6a1a24a84f8d3a4f0833a50f4c573158b4d605e69614858070ca92912bdc3522bd53d3192844e19453bf4ef98e264983da60053bf4ef98060f398354efc3ca0f9995d3d6cf5a1cc872a6844f5b67987366904523148a639161c9ea2ba89ca3a5a681148c586148986629e89ea27b8a5e272a61a11693d24ef80960e4853214b8b963b38e220ad8f594f4c586116986663093cb4f481d665398fa0f298154efd3be4f299260f1995d4f2c3d60f898e14efd94e67e83ce63e458716198664efa6924f29a4686399861069912608c09695b53cb10a8436661991204e84160258b160e453bf1c685871489a1a1c799e5148d8664ef8522996853a16199ea608a639161c5229968526986452398e93be619852214e8526161a61a6084f5b2ba8aee9848f5a9a69a11148d3be6198aee1ad852216185e617899564f293b20cb944d655c9ea2728d723888556630cb8a21b458798699e9148d3be619852216198fa67a81d6605845a0f2994d161caea2bb93d2161982364483de07598214f4c1d699283de0f198054efc9ea27b86c298d85a2149a65a2ba98c24ef833a1b694554efcaea2bb93be1b393d1630caea2bb834a0cc960e1b39655626caea2bb8f1a3d095be61cc32a5955867655a69227a89ee626999e65a986661c871e63e8522168a67e9975873626999e655a69227989ea27b8aee27299ea61ca6620ad98c20a682ee4ea833a4e0599f66799ea1cd9a49667c71e1c99a11619d99e1c7986610e9a01667c9e627a89ee272a66661c589b9a4a64e626844e616d99e6168422622599f107843a667589b99399569a4989a9a5a61a148844e63a66971a9a65d63ad84e63a842e64b589b1169899993d9569a4844e116996a9a5989965acea6997589b655989a1cda64e63e86a6148a619626c9ea27b89ca6849946626996a148853a16999de0ad98de15a829a0bb93919a6c5e684f664f65589ea2728736984a64e63e669798b8736619841e65d662f66c841e62659579a4995698b986e642841e65f99e61c7844e68653c70cf83464f1662f655a6921ca986610c98f9655d95661b872a61959579a589ea2ba89ca67987361c79a42686845a98e99563d8a60a98b83d2388a68660766979a4871a109872a67a844e65d66932bba30a518833a536668f68499460f798419a2d2a64a8a2b59a1cb8a99a66833888f6199ac08a0e45a3399a843a10c9a31986c9ea2ba89ee2bba61999ee67a403667f1a9a63599ecfaa03a667703c8faa4036673304a66f2c98c9999ad90a10f992d999c43a691666327a89ee14e852699785a21a98ea698d9a4610e9911997caea3d7664f14f8e1d5fad7ea3cb97cd0c9e64e2bb832659483424f343270c9832e514665b27b89ca0ad66570cc9481991cbc20f066132baa6129918f423c697d9994cbc2) (ReplayFast.packedGroup 6 0x2558831160ca0e92540bb02ea17a4768bfe0cc833a0ca8e6e4ea858208ea771160e17a47790fa47690da2ff8dae52c85e6160952690e956a28e811a0ac885e5619b0a5678ab694d485f38ca4d653645835b4a1d65678a029254123287918d02ee76a43783320ce832a39b84ca3798ae20c0a6a29a79526497926656f8db217186d2099885e567895e2838ab634ea49a8ba8dfa081807a464919641790e6436858215f80ba88581e655282160b8a64a3f7a1c63da81228ad485f0ca833a21795861b485c639b8de608e9b0a52c956a90e91aa424a756552866a1ce485f1718db20ca833a3798abe5678a0e34e89ba9268dfa55a8206465811a217a1c699295492afc6d2171832a0ce8abe1ce868e5364abf0ca833a39b94b208e8abe379908242190da43ea43a55a811a871a64a5529b0e56c643b287a439437ce6e9da96d20ce832a437a1d628e959e56f956a34e899652c954a1798bea1b2866a9d7575b2f79399437e77256795be4378ab634e8996470a216552574f01883815d2d74a5d6974d0b8c2e29a4644391088c19dcc2068b0959d9dbcd3a885663737687069c364ef210894e23250bb21d939d02ac77242ea51294c80a9912c91691264a7888a71d39bce6e98d62c32ada2c139bce6e33062770ce95b939be76a1768e6e34f832a0cea27685ea4a647790fa37d8bd62878a0e567958655a8762046a4ed89dc33a0caa27656f64a717686da929627798d833a0ca95ba89d868634f85da0ce832a54995b21b496ba177a6259d7d6ba37d62771a18d3e3798f666aaa276366a75d89dce6e3798f666aaa7661a1833a0caa76a56c8a32379a76e8918762046895689d676f3798f6630696821aca0d59dac3320ce832a4ea67670ce832a56167632ada2159d7c6b283a675b1a095553e5cd063e588e939be6360ce832a1768e6e55295ba1b2866a38d8abe9c2e2ee73e4aff2668afe8924e6f39ba6370ca833a5414e6f3308abe34f868698d8e6e0ca833a56f4e6f0ce8cc2379832a9c295261b495b21a18d3e1768c6e39b63e326ca3e1330c33a33067578e2a6491facbde28790fa1fa89b68a36753081a2a99cacc6e56c53fb07d8655330c32a56e4c6717185da17a93f9177c5de9ca4c5f3178c664548cc160ac27260a674f17985c659d674b37686f291b67472e487819d0c2765be62ef8bb8739938cdb2938673f986a73b872a4ad935cabe1a3a4d59cdcd863598b4d9ccc7528184c0b8768c099cbc8fa3ee672b2f88df585ec6da85e63e343ea3e19c9e0a221d9c759c8c6d2825613b1d1a139901cb922df8821380cfb63e847eb43ea372380a4061fa575b1d497599c7cdda1c18f0937ecdb21718df93f6c83e3f6671b1b686d25d067172bd80b26af613f1578b8e84f67133618d66888670f3d98efd9c2cdda9926707254880d9c0cbde24c8d059bfc09693266fb80f850e799531f4c79e4a7f284ea75e66f793c82b19bccb1e2cb8c099bbe4be302605b81d9c5e21da0599bacb222cc8c0d9b9ca0e8ff66e309d85a9217cae20b48e362176427029a4259b7e5a21e06563876a5619b6cb162c98c0d9b5cb8e86666d32068c199b3c09e92e6587961854d9b2c1f6130518f24c918d9b1cb222cf8c9983ec7ba27f582b1ec9829416cb1a4165d2383e8306748488730f84150efc36a12983bd21fc87e29188858dae1fa9635ac36b0a369471e57247151bf20191bd9b0c1f619262c3283a2c1324cb9230e8c919afc9d227585a19aecb162cd8d916b0c29a0a89ac19adcb9a0268fed163c58e16289fd9accb8e2e489a59abcb1a2cd8c918dae36a761578b2838a1e5e26447246a541068c1a291164a736ba4a59aacb8e36464c71ee890d8cfce3e3b25b9b06e89052accbea2ac87526e64e6b39a91b560dcb92931497f1ea9835217d0da2ff8abe2838d3a25f885e3f6617324b875285c8ad539ae1fa85e485f2178e69152c35e1525ff735089857d2cb9e3b3571f1678df5585d17242256071b486ca5c755fb57e96065855cfb1a18d3e39c4e6f1cea2ee39b518f8cf8dfd319cc6631790e917fc6ea46345f77449cea1069cf917cc5f27e29ff617ea09517cc5f67de85f27d245f717f85f67f9659f1d1896a27f659b9678bea96666a72ba89662b38e3e04d66a3485833a49a63af28c822a8eb669f498833a4845b9b2839b999a6cd222dfa66d7fcc4621168f0976bdff276b84f283e41ab06a83b668c6697113844a16a669312782019a3c9c627882b1080c26a080668327189e20ad638b274a38999fc2720376667953838e2e78ebd998c36a0d885a5997c9de25b84c21695a331ec80dd661c11a68c9985581c6ca581664f20c88262e18fed992cf6639e62b3283a2b148dd1da8a986053f6c95e2ac8fd903fd256496805103ed23648c8051000c0fa00080fd37dcdf626b8e016e6db9a38065372838d3a25f8e021d3a53598ec55e1528d1e131663736b86da87863cb06e8f7f254a3c92f6cdda37384bd26ecabe1d4a2e926ac6ce)) (q (ReplayFast.packedGroup 6 0x74d84e67525c271439d6613b9da5143c51a14384ea7fa5be77099c3610f842a6f967c33388c81124cd1612440772dd851a01d83819efc18e3f4903d758c56a75867bb0f183818d9cf1a8d967b728ea13a014810a209569f5a7834652e66930468a3a2b287626c289569a4882608aa13a05ea3c59ecc44e70767af9eb850213a9fdd9ebdd8e1349d75085c1e608567ab6dd87e282c67a714da1359e8c84e24357e75f98f2a3d497d95f9d7ca3cb97e59e7cf223d28f4e5f4679b07c82e99e5ccae23a67932a88aa62ab95819e3ce9634a678b03683c22f0882d712ca167125d633db8ed20eb8b072c18491000cb5e1f880027588755873ca162f7a2868738df19e1c08a9e0cb8a0e5677f25c8966094677b34784b99ddc0ae9dcc05a03c67572d58bae1f98cf62fc67432d78af69c6c756427901902aca2a02a4c4f31384157f6e71a7909fea13d9fd99c6e71a7a184d280f671b13384de79948eb430a1fa23a5d3b28f8e1d6fec0c60475bd76f59d3a6f1807a6fe5d3b01a807274e5d3374c84f27994bcf2f387c1319cc665bf425736e8f2e0955dcf773a08a1409ee59bdc1f20904da3259896e36863db3768f0923ac8ea23989b68f666a709b831d998c02200684be2ca83c198fc7e21d55d8b75e9d8a1449d318bfe2fe0b59ec5878c9ae878662709d8dca99856073018c02898477735d8a2e1dd55fb58195f990acdd290a578b2859789324c896324614b282a14997ac2d697a65b3486a63d963cf2696c64b3283a4b1317cc5e230649f35ba245926cd1e3686497972808e1e38b9a388648b30087ae2084ccf333890d908c6fa91b63ff2f9a5898f5e4ce9b38ecd8ebcb8e368636b1d2874223343bf12a83bd8d9ce3239d62eb25c896e12f62db3349b898b3c40e05557ef1ed8901148d7ee3ce85215fbd7e23c997ed8accc7239d627f28ba24d849cc0638855f328595f183fcdda1c1a4d6929518f254918d818e0621f8a07d25fc95225f604728ea6f539bcaaa8b34d8739b8d662d38d8639b5ff725aa489688da22106998d7cbde1e7b6842e7045efb25b8d9d152c36a1525b8b06e9b432539617210890557ccaa27fd50a73fa90a519dce3631c86754c8cae68b65267427912d497c6fa8a851a36e29eae0f29f2d3fec7067fc85a93fbcbde9624f9738fa71d1a5c9e209ca27d0bfc6960bf4ae392f8c0d2acc0a220949c3461a3d601445cb2f885c926fc026012824126ec1360604993210a4e91fbcb923fb47a702782511e7c7524c8479717185ea503476f02889911b7c9d2908430b41e90250b4cbde57c4123989832a048876e2fa8a1e1f18de6306833a1798de63d895be36b86da37fa0fe46a90921ce844e5369fb2106842610a9ece72e9822849426736ba365048c32a26e85e61db8bea1f18de60ce826630681220b495261b486fa81142d30ce95b238f8bea1bc8dda3c282d232985e63349596871892658587390b4cca60ce83063348f9656541239da833a1db85e6099899604886d254942670cea76a26e8aea179876e2fa8a1e0c0a6a29a7954a56c82d21b28122541865e2aca17a1ce8d2e350907e421959e3fe905e43ea3722598a321b7a28e88ea24a1fa952636a89be26d874e028822a244892609d89fe0c287ee56587ba06180e2014a6a6078412326e926649795b23b58bea2878ae28a4959e2579b42549826636c85ca27091a21e5879a1e791725658122561894e1e95b431f18de630687068114f971e689263e54ab32b38ad256795863508ab14f5c3727964e6f126a15a3b347a317685e617a93d51dbe76a8ba833a9268e6e0ca811a6d082ae081a49626e95be5418dae1b6876e5678a0e350a2b28ff9192292a3691dbc76e2b3a6920e5811a8eb896656f8dae54194b24999262497a49637999863929efa549a2be27b8272014918606781362a681e2214884a56c891256587a25615efb1ba94da3d883727a75b430468a3a918a71a26ea2920ca811a28ea46292795be52c959e5498a0e09995b22f885ca4648ffa87ea58e3ba8a563298cae0c29596061a7050b8c2260b84e6f0ca8e6d585d6166c34e6f0cea76a8baa49a39b952617186d2046a2be27e94b237986fa56c9b4291b8be233284628118c0e7be8b8a0f29e4d9c0c5c617694ed9a4ca3a08d80a994dc32a55a64d70da836216b649b9daa2ea0cea1560caa4d65678a0e39b95261718db292686ca56c873a42190fa37f8be298964d739b9526171a49a1b289ba8a4950619786de417907e1ce649b0ca9549925c5c6176a7428af56071b696058bac32a0ce95698b7e5a634161c7541867e536617b2f8a75d6c3cbe2341518f1ea87a506ac1060a281a9456c36a0d98641439cd8a8b750df1198f093dae4ea4614e6f09da2bd033c0ce0f04d370248245330c43a1089c3d317cb9232545cf28985ce36c89c12cfc94e4564abf2c98c95280cb3e325467719d8e75048cbe22ac81221e6a70234d8c5d02fc0be014447f11f839e16949bb02e8cc1217ca3a) (ReplayFast.packedGroup 6 0x79965333728aee0a1a59d67aca8629e89fd5b1ca125b14cbf6fb9c221089c6132eca6e67a4b0332e8b0232f452398385225f664472b3a2398cdc0220ba62fb3728dda3d862c7309a86914ec09e14e88d15d3c5065d3629f1e6875221e627f0278391853c23a8b154e38cda2f93c4cf128a748370d48bb220d54cf5339d7a0a89ab9533c29a0a59b3d531cad24c8522348894e9489c93a605522348886d689f522353794daa12a88a41b94ca8e894ce87791de43e9222489826e06c83120b1a14e531a83a5388a161729495853ce3a197923523ac92a32b88e9419e1de4799112477906636ea44626ca14d89fe84a5324f1f0c48a928944a531e6892632b8a523c74d67359a27d92cca9222f56e708e89a1129e7da129a7e116ecd4236c85ba92c54e75b994e53fecdda3fe56e70d196e5938c70e921c1b29a963ab08e9735296ca5a5e15eef09b9c2706c83115bcc1c28e756ef2838d3a93856c3a21a3c20ab4f9b94ca4c92f3cf9a2f3506f41b91d25bc506f5b0906e53a8f2653756cf1d4a0295b2c2c219556c341b96ea3ca96dd5afdf0a77684ee7bb56b7347a7a514fc53e95955ef10486554fdd05e85349bf2b389669738d6e89c8e1a6e387422e180a226f89ea3718dbe9bd8b4e8dfa87d131e55e131855e0088391460ce42460905941bd6f241b8f0e3d38f525bb8dc28c396be57b870aa0596b674e834a4fd56b73d496ce5b08f4e5bb8d729de96b612085b219786aa7f256bf0ce906d5accb82921506f7098f0e5b9a89a5b88dc241ba3aa5b6506f70996e6a2696e238f8f0e98f98325af906e5b2a87a5ac865e16c848253682121aa9fca2f29d79a1ed346a1e689b3d296dd98fd5ea0ca94d94fcc06698f506f41b93f25369b928c268973708a365818e25a24e7fa6c1688f25588c9921cdc27faa4863bf688b0d29389a21c0a21e15ff7011804e0ba9ff5305cb2a3056883953a5663b062131b1a2115bcdc265b98f525bc5c273cf9c25a1fc7163af687b4fc906f0cf94d92fec0ae1f880f241b8bf9124c4da1245ab302d9ab20628fd240863bb30ca3b9a1dc8a646f489b0268899a1ccb868fe686f33d8dee1f983ea2fe67bf9ef8409017c29e01780f5a1acce22ec88da0638cb641e8fd5a04c0ae0198b6a1f5a8123e2686728ca23997cc3da2eb87e20198b6a9d08af631da5f11d6c07a1d65d630799d61429d04a01e897a4295f8f2eb9f8da18c08e46950331879031429d0a6088685f14fa4c9a16e18626868573d28121a14c45e16a684f0cf95058fbc37e2a5a3eda12c1b2237684787089fda10cdca28fa3565ab8e1da0fcdda16a48eb23a98158a7cd3a36ba29d89fce42126463f0b78a9908fc63a18f40ab08f80a95cdcd7e89f422f08ba24954ad73654a683b28fa2fda0dc08a0ab683309ba28a0ad640f92f8c115cdc3465cd4d77903a431356cd5a35da221a0bc26a882682b27c8825a09ca9229b89561da817e2304ae32e28ae1a08c9fe20082bda07c36a0d8859998fcb5e98f681b0b78e561bf864d3b8cf6e8689ab22c08ee197be5ee77983da46865ef0db83e64685f8f0eaa5ee2fb5b237e387e26c85a970199a95a05c6fe8c343231c381c23c28a8e2a5890e27d8321926cd429b962af2ad8d3a8ab40bb39880b98f8cdca28fa3563878b8292663638baa1363498a998d1c26a089a2090ffcc5230f83fe105571b1b486ca5c65663134a0151f2cc2a04a81721f28401591c96e130507309b8311418ce3634f8686176848236c90622939cfa8d891b626ca345418cdb218190628f89071590d6465988d46590564734f8d42591681342b8fae03b51434508171a03c7e297852fb2ba92f9a02c8769784abf2c48abd9aee6ba8ee574f2dd974d1a5c26a1a5478f2eea4be1fe878e28b8c19850e80a850a0b6336a0b9a02e0be8338cf683662d707183118b0cd3a46ca2d68b068078109e8a0f19f298a2c26e0af9ec6073a289a00c2da0c467ff00884c59fec3de0f49ddd9becbb630c9329958df160f19e75762ce3e958511b762911a9be67f71449e21139c4e67f667f39fc84da1419e259fcde4a13b9fc99fbcb4e303a17e35784a291467eb18684c1976cb6e10ea5d99f9c26e7ce519b430a1fa46689b63b767e337285a19f7c276168469f2b1869e8ac67db881a3b20218251433d0ce9505237120923687767d760ca7d32a5837d8ede3b62d361f7372a1f523ac8ea44067cf09c810a85d61cb872a1dd9f2e0e27a284227e167c7425919d9e7cb7e38666b30a1831545fd17e3b85feb3708f05790e6b2269a24a22d8a2a8fe4c5725a896e2a08a863154d532dc8d5175ccb861e34f8b21887d61d54d5325e875a3e28d51353c97a1d68f8a35357bb2368cee5ee493f33888da24f57bb5ed8f2e5ee5c372c98c11709cf425b757e79e797e5452cc2a10140db2f080d703683c203589fd143d14a0e044e33d39c4902ecf3602e44df138850e70985121379d71138dc361389e8613c9e25138c4e21459e4170ddd2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cf93c13fbcf463fb52f7278a65d4b5cf3673e52d30ee85a94b2c26e96da50d4b1ce5a90a514714fa85919ecc2a04a909a42a90ae86891463f08406321867a05c52c32dea4760d352bf026907622da51a46946bb14a861e07f86b940cd0323104d4f79683da776431713a84f27b942832dc8d4d051caee2a689e20c540470d9801e01181460a052bb36ea58d4aadbce6f684da6f2529f2dba5dd045ca3a04582b14a6c18a494cfc63ec523f58f965234e964d48be76a4f193820d29481483cb1a8e443233348321445c252014827244f403b00e90670c0832a9a8403b419926a00e833e480403b445a2f6419803a4bb499b88e854626651f314b85322695067445803a41983460d2a2f647c5207275a2f147ec6fe0b7a3f6992519b8fa89fa8a5511747e9291160cd3a3cd8dae1609115465ccae3ca8ee9419c34648f5057046882d3b7caa620fa5ba4668ede44089ae2b54df73708f5639e4df34ca9271365c6d69824d932f9a3411e7caca65347433708e7917ac286a0f84778fb84760c7459f160a76d00ec03a419859e0d185ea66191f117ac34a167c03a49a833e480832a8ce9291160c59e16045cf3ca920d00ed066657906617385ea1e78ace1d08d9628ca292266a23a0818d2e3648a1600e8df20d19f0137ccdfa37d8df21768dae4b292fa4af403b00a804e011803a464919687e905698683464a2922e4be911e03e4d9317385ea2b387423658a3288e8d2e26682068a490661e7a6f266792c236485da4be8df64b79196415911d365d84e0d2a8691e7cb3a2d08b4a2cb8b1e4ca8d964da45eb17a879e3d28d973d3934d1e7cd9695a895a17a978a419a6f21d0879e4c1934e4cf93262a8875285ca10637ba0551e7cd9695a895a17385ea5e290669bc920638f92523299be61d08bde841879e4a7a53e1d4910a43ea71e4a692d54a7c02a013804600e931a605a71e44292d243e929b36c85c64755253419a56a256978a9bc92521d0802a013804600e929a2f7a1061e792aa4c6981644391726c3929d4aae53e907a4491e7c79e4cd529b95a93024bf981644391726c39299481e56a25692521d08b3a2cb8cd63d8a11e8428cae4c44d97365a77a4cd4d976f985ce17a8d9649a8aa249c8f4e2b487421d28bde48188bf23381da22f5207316a589365c5ce2b490669bc85ee0d1999e3648aea38f9ff60cfa4e24804d932d08b4a2c78b3a2cb934e4ca92524d98cd63d88cae84a45eb419995d173d0666578b422d28b1e2ce8b2e49490663d985ce17a932a364a6f2365999e4d79a1a4cd4d972d08b4a2c78b3a2cb92524198f6617385ea4caa6f224a8d964c393422f79816442a3725b1874281885e64aa4d9749490663d985ce17a892a5e28b422d28b1e2ce8b2e4ca802a013804600e8aaa2b59106436a21634ea89d17ad3064da934e4dc933e2488f4e6058d3a98f9105173d066494874217393064da934e4dc89223d38e362aaa5c244190da8859cfa34b92c65b9834a48145cf41992522ce8b422d28b2e2c7932a17393564c2937a24aa5c22aa910643686764ae45cf2d08b4a2c78b3a2cb932a419a6f21738d9667e8346667920217aa07d365cb422d28b1e2ce8b2e4ca90669bc895a95aa11a0d1999d173cb422d28b1e2ce8b2e4ca90669bc85ce2b2926a7c092f6256a119173d32e4198d9647c425f09785cd296ce362b6883e29662ef7b69cc61079fbd74cc6ce8ab5be749183464c05ba310899b167ecaca36552fb25a874628c92f9657d3560d19279619e5324b7580767ea55213684ee74c53174c59be54dfdfda4b9a7f69fc52e77f684fe9fc4aaf2ab926a2b18aba9f8520b19e97852abcaaa2ab506741992e661992094b9d066601937e4b9934d4dfc6ce4d99ba248052e741998064808aee4198b3a2d08b4a2cb8b1e6e898e24ca93664b7a1de47a909249a86664a992e316f8739496c5be8bb520b4a490674199209483c6ce3b9520b0ce91fb0d19215419d806a1ea87e601925247ea86a38d8aee28f826e9679066440a1fa4b9a1dea2150672aaa5c641998160d18912a2250672aaa5c62bb98e20d18aaa19a874200a804e011803a4a2925a03e924687a8d2e5b9a24648b906649251fba1f8aee60191fa4df920a63892e287791e6444920e2abcaae2a8a7a5483d252971930e4838912657520f60583469e951fba1f98064948742973a89a48391fa1b3a8a2605910287e8ee648168a3494892a481689b4948aee638802a013804600ea89a0d180f9a26c742973802a013804600ea89aa27c34603f689b1b18a062a883464a28e3a0958912248a88b6579245a1fcf2ea1fa8870d19289a1fd806a1edba2a1ac34647c5ba309b9ba13b9ce3a32b8ee59f8c7429f852e736a8dca4b986ce2b767e34d7a5ce4cd67a71d0802a013804600e80fe97392819dec34649666a712086c67f358070d298054cbc34a49a5253494932d98fd0da9d8660f35f96e5494c346494655f28c89995b9ca325b959fb95499fa13584ea) (ReplayFast.packedGroup 6 0xdf922e61586c250d8e5636696962bf80ba0ca95512bfc6c261596963668a960df9436395946e2b18a960df82763768e4e38f8e5638b8a6a58492d647290e28c6960a2bfa6ca1684d9b2a598560df94361a18e3e39586b23938a6a1b298a69b2a2062bf8d9a590871e80f4aff28c8afd629d8561b0a19d615c6c262d985638f8e561ac94361a18e4e12ea2122a598a651a834657f58b76158e5662d946e0d1960d62dc6c22a598a706c8319615ce561b486ca0ca9515613c09e9e056973958e4e28f8276867a6ca0ad543750d969638f978b0d1832a5944c5f3178c9d5a5d4365a58e3e39583465d9569750d83463958e4e2a5837e12e8e3e5a586b25e284825cf578b2a5837e38f973e1b1870e7f854373958e3e5a586b239395565e284ba54c85b250d580b41a907d5e2e7d238fa276523574f2a18aea09d8a3e8d5a89692fa8415b9c3e67775697197a759591c972591568b8e1a145511c6ea87d544316c866a50dc4827f253c71bda43d2fbcbee4f19a614f9c9de27885a14e0e13e3a5855d4bdd2f669a53276339a7625e9a554bdda7637b99fd446ce6669c500b9a093053fac06e01a98ad2fcc96627689c61fba74602388312fbc8664464b772169049093c2be25a40f727889c60af40c70af824d003c0c6602800e6398a8a2a189e227180f693398b614f8b66959997a61585320be865265c82ba0a7938a198939503dc0c66698b7600398e602799a660289da27789c6861839266299722e29996388882e37b83ea03d4b7765c80c662d89e227182ba031980a0a7800e6398a862a0896627689de861998a25e93e60f4994a11784627fc99a224394465108cae50d40c765c800e6398a8a2a189de29889c6031a4ce669a66a900a68614e8b9614b9996388997a3b3999a1948dee399976e19894e5031d8b665c800e639808a25989de271a66a9a1a1862e7999666299a6388897a37b96960f580c6652496b259897209147872d883ce2eb8bf1143c51a14343772ed8375003c00e65c40c725a89720d880c60148a8a2a081d60738155124c7e24c9437725b896a2dfa47d003c00e0dd99490e9e2d648b437711696e504ccdee5a740f71f8968902fc0929df40833ac9381003c39e5b9800e13284f613480be4bd997a182996d003c3c625983764038faa0038b7a2db8b762d8998a66699a666590769729856602806e02c80f203a87c60a7876e62d400f0dd900e3ea80f6662807e00398560e9856a65b836a124808204c44930f1837603d998a01f98a614399a211a96e50e9c3763ff8f6e5b983c611a83a62ec99a1003c3c65b983763ff8f6e3b480f6662807e1e1900a3fa872a65e800e6698bee65b849262d829a0bb8215124c086150a77d003d97a5d398b65e2996e15a800e124578b25b89721828526130574f0a682ee25e82212fbc96e25c860a14a84c11e1c37603d998a01f900e3ea81330f1994e60240f740490f64038faa0f1896625c80f6615806e5e28bee65e84321e1980a02c937203a813262d478725b896697299962eb8786663880a1f18bf22fd8cfe33d8de637b99ae66699a63a5a6a9202ca822598a62613478765e8a862598a62202878691388a2669999a3b38e665394bef4038faa03d98565e2901243d96e60f189665d3995e602a5ca202a3c2665a44e2288bae669999a37b8bee336846a668595f01b83c6653c0b297f574f03d985601b83c65d3978b02380a260298b602c93715d3d98e40490f64038faa2a08966298974e6658bae5e287c6613e4421e1578b2fc8bf633f8cf633a8dee66b999a66899a63a7a3b95d3c9669729d7260287c602c80f103dd01243d900e3ea83c6259809a5e2998e5d399969729d7260287c601880b20a880f55e2c09a259a87622999969ad87862eb99a61f18dee2fd574f2599076666809a2eb8cf62fc8bee1f18dee91399a50ddc3769ee806201b980a07598550ddc3c60e7896627789e22d48b7a2db8b762d8998a66699a66659076615837610c997a3ac8c9e368930e9ae88a214a99a2382998e169996e66b856a33b95295b9c71e66041330a4824502fc4ca134a2ea65b400f00383a1020c08225a897204c80bd5b1d8be0a798194dcc3ca01885020a7a67a9ee4cb721893710c2cbb2980830a32d5673236a6024088fd2063566314196614f1c87669353832e38da14dfc5e259c511b21a9a55321c9621829805148c5223cb8f223c697d5258d11a321896274d850676944e7139a7f27f644e7139937d4decb823674c87446896213d84fe75246373dd8c8515ccc2e9878572100463318d86314dac0b64da53733cc87d642890d224f536b049a2c54d0cf623d78e0a3b3533f374a16d4cbc1f60914d5301e8d51497ce5649750633cd90614c9c0669d0400301980014c6cf4687353033d293014b0c07e4b04f8b016a6413cccb6a3e24e6f3cc8e6d4bdc9724bd53130f7974d4c3cc3288f530b0389a951d6cb721d653070229bf91ddcaca1dd4d872b48d854c0c5e685e52ff)) (q (ReplayFast.packedGroup 6 0x3b24d632b38e423588ec5374ca422f3454b009804a091854934acada3f64b4700f802206044af2d18dd212b80510cdd3a651f833656744af12b8d290aac02601282510a9c2aa9df82a5669c0920259805668ca32667487f24c875221f599f2b38d4a3e6a445666cace26959973e6a239663c1fe0ba598b00881fe86e56439eb9642753598737285a9660c01e955597b13698ed659ddce657d95e141850a753595f763851a79a595b28fa279375ccca375a42164cc09e9b28b1a0e5590337086863bf58d312583b6166588f39286a6270583f2b28a2e88e582f28ea3a5609ca9229b817e25381b6230808e0785797210a3795e4ce3e3d58ec9095c6d6095571b3958655584cbce16956035c696021b196115dcc5b29a9544f13484da7b94aff2bf966d415d22e27c89d24155413520a85656c532f092932e15353df07ca79a1a982514dcc9fa274901707782bd2fcd49e179952d093c24e5898bf13faccbe10b843a77f4da7513833e56d4c8304d8e292fcc5e216f941125aca3e8d6487314ca4c90ddccda32042b32da80721d5424f09396264fb424f170962659e416f0238809020c9fe071887205b80828619849020c24e02081c607397f2074802602898460a583760ac98862db845e61480b24dc98610acc2b22fc437707181ce5fc80a261182962988026074987e2a088ca1da82b262087e60f993dd0acc0621178376614988e02c83ca03a9016987408307181ce5fc80620748a82298880a5e487c6232845e114985200380b20f280f23e78fa2400896a611829601d9892020986a0bc841a4e240830209862132852a758985d093c1ce0af416f21c89fe073982605b80a2093416f073a1860ac845e05b44032d883e66b9416f3fa8452003812a21681ce36997fe107816e3eca1a2100846e60f4da7074845200381ce11b8fea04a885a36997725e5816e60b8fb2659a1a21005797107979662b82964ea93ae24a93a160bc0b23fa812a05b8fba3ec8fa6868840264c98d20f2829603a57975e582ee5fe98d215c98b1609c9fe071887207481ce5e480a20ac97b706c922d5ecd5860d2939d5e5c2ee62b5793259a64e202578302c83ca03c440330b84015dcd82e6469a6615c99594f8c41e109990124bcb1299b49170f6995d21cc9fe245887224b50df5e88346562492f07381d2117995a0718a8229888c260b82be67c82a20f493e115cc12a0f2841e15c487307381d227f891660b9a4e660882625999ea2fb892e21c977211b8a8223f9a665e08cae43797915dcca8225987e21d49a5e4cc837623f9a665ec8cae43797c521cc87221d81ce074982e5dc87e23d4a5895dcc1b20ce834651c492f24b97721d4834655b57730d195a124bd78e1d497bd245c9fe66081c60748a8229888c2073882665e998660987e669497722fb892e24589325ed934a0dd88fd5dcc1c60748a8229888c25e59771661c1d20718a8229888c221999865dcd7a20ce977206d962d661c1c60748a8229888c25e5c93a97481ba5e5598307181d22a08a6223081ce209987e5fc987a1f5997b5dd997a5e3a5d25e081b694d961d65ed77224d81b60ce96215ddd7760d1955d65ccd5634a596f2b488c9657c05a9c5594b2e28c0d639cad223058b71caa071615ca3620957877e79ca21079eb1433c03a93f8cd50e6cb960e64d8f363a2493cecf3a433574f94982495c7ce4e394a22294256ff258a6ca13956975c791b1590de6a1359e45433c9364339785582d60a6c15467007a3cd507cb862e0a2391a1c6865078a9659046871a190e34389506510c33a519541f1a1941e50dd38e0d193fd507c6860d2a84d438c3460ca95f53bcd4660d195f52bfd676120967d1a1cafe50d868638f8e561ac90e23cd85da3bca025438ce3e39586b250d8afe43896965078e4e2a5837e12e9552510952d507ce563938a960df84ba1a1974e59096fe7f2833e5078482504574f1a18ac638b98553bccef281056972bf94361a18e2e5a58ac65d398573cd85da9c2574f4389696593c32a0d1964d5a5d0e250d868638f8e561ac96963bc974e3d0833a52285da81056974388afe50d8e3e39586b25a5974f56d96e702e94815a5c6860ce948a176a025438d4361a18e3e39586b239390e25b9985648b974e5a584ba8849526629c33a51a574f9a8a69e48b94361a18e3e39586b23938ef25d384ba6298f420ce9fee1209469629c68654984827fb8f3e56c5857395946e0ce95495b9d0e23958a965b9954a0d296424e556e73958e4e2a5837e12e90e250d868638f86b25b9834a1c3a2128db93915b9ce563938a960df84ba438943638f86b25109525438d8560c090e25b9585739583460ca90e258356e70cf8a96395834650696431c3a36d582d6e67c650e350d868638f8e561ac8e4e2a590e20df84ba0cf83461c3a2128db940d472e2b60ac50e350d8e3e39586b248b83464a3929243896963bc974d438c6863938e5612e95fe88484823bc9fee366cf3e5924aff2a59856) (ReplayFast.packedGroup 6 0x57785be809846a6e2a70658a96c25b3961d496c6d636e96364969195584c34661c44a33928dbe1289971511dd4a51186660cf8346506544748b9d4a0df833ea128346506945650386c687791ea42492e24fa535f2b4a2414a9c8c623287668f74aff09d9445261c6ea168469f070a7e51a6e1ca4b842ab09b8a3e88282aa8a2467709b8a3e3729be6881a7da8ce897207d961114ac6761a7837e25d8f5e5fa97de1a683465e285364d797664d6852aa0e973e191970d1a6d7de0df97ea3d786761a783460ca869a2619ff51a6c69225da0620b386ce1a6852a2bf92de4b6a83a5be4aff1b38e324f291da47aa2a642486064b892a64a8a83a2bf60634bb92ea59fa83a1aca0625c057df0dfa0720d197dd81cc37e5fa8f5e19d869e1a483460ca93664d89656a0e86b25c496a6818c5d28105fe32a0a44119dc69e0df8aba5fa833e0d1922e514944a515941a19da84a50346774f291da43686768c056af2e18c113c6c7029ac4d4738796ae389469f0df83460ca869e7f8a1e6261c276881a2be0818aba3d797ea5949656587995a1a48a0a34b89851a6cf1a1a48aba351a1e21a65fe31a7832a0d197ea7f8a2f65e25fe328f9fe27fda7e6073a4197fdc69257f93ca1b5925b49691e97f8e2f6595469f1a79fdb879922d1a7c3460cf97ea5039456514944a4f28e3247690da1a7a301261e4aa2615fcb2dfa2815fae6165fa8f423c697d17c2c2763fe5f032b48e3e9658eca3b18c8a9c4a7c50dfc37e593a4e27c04b0f2c38f9d7c0c37e3695dcf2e48829769c1ce93d5d6385784bd622cdda1c29889311c70e73ea4e600e8c4573ec70e0c881c227e831d6d0cdda1c2913566bd9ae89551373c191363c259af1bf89fa8f456b31bf82de1954da70d18da5473c3460ca928d1f0c03209a87c1471d3ea16f940d155c246155511f334803a8885053898a42d257c5be16c966d14dc6661a497650dfc34614d895e44786865c2837e3d591c626b437f08490525d786664d2934e2ae97ce0ca8d46592837e5a6952a174851d447c5362578a3e4d3934a8bf89ad414db9226bc32a592451f120911e147905226c89ae4fd51c74718d6a28f8dc2389a33a90d51c73709d3939cc1de231453725785360d1a4e239c868690b846a6404e73471874228f8dc2132896a3878d2e35e8d5e39c86661a496b139ccaba0ca8742594960e57f8d9a39c86c6473925b42492e25774537257a4e23d585361a4978914dc346257a4e228f8dc225d832a4a3929249682761c1a19e881a3b216aa2be57781f608180e2043a2b6587a7da9418be614d87f6388962a8a09a9607781d62128b7e66b88c9496cf56938978a0ca8f0e2ae95fe6d0960e1b1832a8c295de49686756d0c32a93895fe3d5978a37086fa9089b4257d821216c8d4611586be190a03e5ad9d796d0e4e2370a42233496363318ca637592924a38a3e0b8a21e9848e228888c06587a29e58a819e8ad82be0ab82728b456b35c0896a5d94e731d0a76239c92ea4bb8e2e73e51c72baa35698998e21c196b2656495f48b895e0d1833e8ae9d61257c34648b833e5129d4a257a2ba5144a5b06d9b41257d41a19982ce3708aba257870e0c8943a296942a06c91fe480831a943a82650989268c093ea2f991c5752e3a248b4b3f06d8b3d288c9262884d9b7528d99758d44a3cf9451752cf523d0965d366cd9a5945cfb888a42d458d162712c3465ef516345883465f041a706980dd458d79e0ca91620d18f4a5cc963e938a4868bd97c61b09756986866647a90924b89691458e84a0d1963d44dce3e3d941ab0a1a6b206c81aaa099135340c3465cc48e7340916645a90c24369162239579f5e7833e50f51c719d8c724715bfb31d94e557be17e57b8b4d602ca8e2a48649200c6c61978482200873940dc34a4e94803602860514ac70209b8aee28f8dca656a35616a85a240d8bc28f882baa10852a2009a3e27f5be72bba626638a8390dfc70a943837e0438a968ec8f6660c5bdb038a3b1067c17a21282e6067a2cd6f3c6ea1295bcb2e28b9e3885b532438039129c27687d84a5374ca8a3745b0f3708f096c0c17a8d2579f0d083464e9558356083465e75a9709da69560bc11a60b52f34bc9a9679e843e7005a9710d843a71e52f372b9ec210ca0c9364c3ce6c04a2328880e63644d27349923a1a492f1349c66a199927d18fcaee12f84b68ba8d2618f5a736f49da210b9d55699db767a283e6835537f722a0e210b9f851e8c7a24df53ef6d483da7c253db17585b24f64feb93a884267e47a31e885d617493ed32fcfea7d78cbe1079e5d500c34a47b537f1e8937e5005a632d1a549697cdb27125a53259a51226e4de33468de1693c13a38a58ef67ea645513d44e7f79e46141a02162bd8ae63b84f264e4c172c68c15513d44e79a84ee8225a1b92ea4ca3b059fb006802e06059f327389d22f459eb39286512fec0662fe59af2998a6e05548ff1d1874a23f8039449c79a587449f12791253f6cc4e))) (q (q (ReplayFast.packedGroup 6 0x409c83640945cb3d285ca57692e1472c5c65ae8df93b7c84a91042132ae82129264a5332b8d0645990c287e8a51246c91a3b7459f2ad859d0a0c07a0a04d8f38e8d8d460cdca6a543772d5837517ac70a17a4cb70198cb5160c5820aa514714e9145351cab6351512733aa1613c4ca0e3c450c70f6a755418d1ce9a7502f39596b13fdc52e64c440301884010acc8760ac4f3336f99713b9c0663cc422f379822d131c4c612e4d973ca8d9538dca3aa08478f2c4878d270d15a270459f3cd859d369cab65bb469727b8695366cb7e9be4d8f1b89235356c0be4314d473cda76d331c12e6ac4adf4608ec1295c0e297b49af1b19061268dd9e0bb9c79257db0a150a2450c2c8da0c2487b09ba14d0bfc70e0bf480339586fa1af8649199c0d20c742ab0d182a912acd8e2d342ab08b964e19982aa08b84aa5f0469309ba202472466708b8da512ad3564d4847f09ba45d0fcc7461d29b510bfd71e8a8422f0aa832a0d1833e08b8692471866626b95f61a082fe37282768eca2be03895de58785d22f984aa58382ce0fc86f259543f33ca8e3a1b3873a41f908641a902a181847e0fc46f31a19f0912ac6660d1832a28f82fe09da2be8ec9292473913e12a8dca06786ea16a83ba3518f5e35b97de97342ff0d1832a471866657d868226b95fe1bc96565118f2a36e95de4b8907e420a1fa3fd93ca87c8eea465978a2958ca658da2726e2820658a82fe8c246f30d1832a471866657d95fe16c973e5948d9a20086f258348030d1832a19991c65cf965237091ce26ba42233188020d1832a577965257d868226ba30a1af88d231c837279f8c9e1dd8c95200ccd258d92923568ca628f82365b889a258a874e1dc912621e46672bb866698998e2881823608a96c1199c80209b8aee471896628f834696da202257a3a25b3925a199986654a92da5c58f2a38e873a7bb907e0b5a1fa0148ade3b98daa83e972d199c34620091c68e8925a09ba5b688086664d3934a44f46670d196ce09ba2021999eee06c8a920b58e35199cf2a199864659b4e373ca8dba4ba967e4bb80524b8907e87e91963ba9752329a4c5200c26e0d1a4e24d9936291746f30b38e3620046935ef963e4cc96925cca4e25f186668e8975508bc3460cf922e50fa84a48b902e0d1833e503822e51593ea1a486671b58f2a19946938e8941908bc33e0d1940e48b86f25cf945208b86928e8870e1ac941a1b1a02508bd20247f81b21c38c460c6801a0078a6e08b55ef1baa81e57b58d385f96ca2d355ef4b186ea17f98d20ee918657b56778139e4e13b9fcd57bc49617f86ea0d895ed471ca3e35f823a8eaa60e0aba38a5f74bcf35f9d711bcd67647144ab09d8dc21bca74a16885aa12a8dc22ba8a2e2598cd2356911e8498bcd81cc7069c7a81e4475d738c59d71818e6127fdd11e9085ec71ea98555b0c26e37287025b085a908bca2e35f822d75ccd7e08ea60e8ea9ac61e28e196f9e25a44757df1e28e214cde17e8ed53334cd933219d943d5f6e626638913d5dac0a620a57634c5906d5d7c90200e567717085e259d573f28b8d6e8cb573b255a4895c4e246304570f1c58c955b8c77a356983d199c6661a6544b077a4610dfc03a94142ab0d1837e0aa868a5b8437f0aa964ea1283460aa837e5f982aa5938da6512973a1b5a2f65d8a1de47a90924b8969d512c2aa0df83465f6498709d8dca26154471b586da57f495f257967617496f9496c6d61b3971542ce0b679d83ce7c549770d1945519dc26e2bb8a3e7b186760b5a4b514acdca9f7451f2b4a4590aac51e0df90b226b925a40b897614a8f2e4d382a9496c9ae40b852a3cb925942cc37e14790b226b944614aa2f60d1975e5c2a84a1919529511c9ae0d1925b4d3934aa0e49af0d189ad42cc51e40bc33e282c346512452b0d197d1147c52a0df8a0a3c38f2a3d490b240b8aba5c482121a0925a61c976a5c4826ea1281b25d083122578a6e2a5851e34b86aa3b1525b8bd987140bcf2a3d4902d42cd02e4d89366a0e987140bc33e5154a0b511837e4968a0a0d1832a5b3897642c95f6583965619186ce57f8dca09da7da881a3b28af81f603895de58785a61748be60e7873a0fc902e42250b325d826e06c83120b590b15b3c6661a0970142cc26e28f82aa0ad802a0944a0b496944628286660d1832a5c3960d282d4464968a3e14a837e0d1832a8d196ce8d18d720c98a3e25d973e3728276989a84a638a1d69188e228af820608c80e28ad8bd675c961e28287f658a8ad205e884a233935e31690b258d573f5cf960e57e95fe1a695dd5cfe34628f826e921a41a88086c29a2970e1a692da4b7a8395c3d2ea4bba8395b3d3624d99ec659556c30ed9b35496d446496868a8bda309584c27204082bd496d44625d9bce511a2f6496837e0d1832a57d95fe595821236e86d657792e241f908287e8bfe4658eea58d8ca606e9b8a9c1962a852961d496c52a51186a60dfa2f625d96120d1832a57f86d649681ba) (ReplayFast.packedGroup 6 0x7a29b7601c88760ac843a4b090ae0f28fc27ca8c6e417c45e7464f9b1f487553dacbb68b24e4f1f48e4d394c176864a7c1393c8662d7cb5e9784beb2d58876a03484f0f4a0411e5c12a0498bea7e146cb0499b7602b805a05a8fb23f1818d1a0cb928fe432b1f987d6835a87282c415f05781da83181d6071958668f9a4256c8932247956a5658f7e2998a8e2a4884e0ca879222688290cae0e23b28681057c15e1b2832a25481d256c9596746a39e52094120c195b6827874211a95be32ba0e50cad586722a0c621aa0e2219a0b22e4815e56c891e565a40a0ca415f72295860578796308c86a219a0e2a18a0b11e5c1de831415f6dd956a72295861b285ee56c8932831895a23594da1e5815e31da0e22b18c9a30881d274680ae866a7be7e14ac79688b7e2b14ddf0a59da9373c3e28104d3f746845e7ca4d036dd9e8a69983ca2dfa2827ca4c6f0498165303c3de8104beb1149d1926ac9aa55686d65454abb29b8a6a1c38ab92b1e7aa8354abb8fd8efd1b2c6ca552a84a54986c6827870e56f8a0b1a694b11b2c6ca48b49b35d693b126bd4865228bde51c49771079c89200c4627ca46cb200879655294821b2a09e1c488f656d8a3e8d7950681085d252c48f70489481200c79620088cb90c846a8c34803520812256d4797327857e838468b118a80515fc57e5f39bfa5e9468356ea72a561457f15f96de31b96d5191cb1a2cd8c95011c04622142ab8388ec210e82a9180c2429bda6c1177dc56792841e7d545837159e4a10ea03515fcc7231e97a114dca323528f9aa1944ab37792d10d1c94e2108f6a4c8433f0cf945a31e942d0cfcc7231d94310cacc9a30ea4650b3c1f695242b77a09c821079f7d0aae4ce7a2426723281e2212a2b5096cd6212e9fed08ec8f627f40ab0cf834602a422f36c85c637f40ab0ca80a9084c6960af40ab14d92924a382aa08e8f2202a95de179825a09d821208b963e2838582594a20e5838e3a1b382b6099422f084825a5b480a9084c25a0aa853657785e608e8dae3c88ed602a822e57d821258f82ce2b38a3225995f609d95de5928f622f895ea66783727b3994615f42cf0aa8f225948ac638c8d3e4b591c243e85de592425b14d95de08e944657f84aa09682aa14d80aa180a29258f8a0e0b346030aa85e614d823a3c8968a59444ab14d95fe08e82aa57785e636b8f223b580aa08b95f6084963e28c84aa59495ea66783723d89e6912ac6820aa8ac634fa1e90adcbea8af961d08ec32a08e8536096c68a57a423b0ca80aa096827608e85365958e3e3fe425b0ca853602a823a096a29258f82aa28395fe57782b658386c60b3c5ca59242b714d95de0aa80aa08e825a59595fe17192924a3822e1be8dd65928be21a982e280c8c0e3068cb22e2a7ce1578232623425b14d95f657f82aa577825a583964a1b18db23d292e2172907e26c93f5096c536577823a59582aa57f85c636c80aa08b8dd65928f4a2f8821258f8a322b384aa80c91464f595e908ec25a08e832a02a827614d82aa08b928e59596522658706376a6363cd960e57785aa39385e60ee82ce58f923e8b096960818bea0ad423b0ca82390ade2aa587423b0aa853657f85c636c96523cd965609680aa0ad960e1b1859e1ce963e4208a3208e90da46c8d2e893962a48296490adc22e99282aa14d95fe1718db227e82aa14d96523cd8ac602a822e8e2a14e081963e48fa6e5096c6460ca82aa08b868698d825a14d80aa4a3929257d965257f8f3636c8602084a64a58f89d227e8dce0ada13620082e644f464714d9871180d65258389ae57d45370d1897602aa84a0aaa74e191a4861b0a2f61a282aa3c88536282971514dc60292186c28bd86461a282aa3c885368a48a0a92186c28bd826e880868a0aa97562ae879514dc68a0aa8f2228292ee14d460309ba2020aa8dae3c8825a18092de4b696fa084913e34046038bd8601191e2f6855a4861b082aa4ab92b211f91d25b6a2ae53946030aa825a09ba20236b8f228ce86029868646477966e5c190fa90e46030aa92ee4ba86025c04d2b08c8115311c5da282e38698649770d1897602aa4e21a282aa4d89366a12a4865d086c211f97c628396a617297d1260c2de4f149770d196ea93880a914dd2ea5c5847e14d97551e5cdb2283873a42090862ff90fa37f8bd625d92a25a687965a0497728385ca90e934a5e3879728ea232046820608c8226260a13a90545370aa8a0e14d976634e91c9180c21244f975515fe4be12ad41e30344473d28f365f342cf3948a6a4be8a3208e84a9096c5da17196f902ad22e0d1a84a8e8941a8c0868a02a86ce0aaa61a47a90923c887961ce40aba12a302282a3a225d83461c381b285782aa3d2868a47f8796503941a48d8db21b182ce92b907e4209086417904243ea28e509918e50e8c460c6831e29ba82609680aa50a857e5e78d2a180816231d844548dd40e50693fe12d9771480cf66466922d473d4061d49409294c9262f78a51)) (q (ReplayFast.packedGroup 6 0x18cc30a7a2815e839811621686ca7ca86327e1841e72288aa22da0c682c85721f2cb7a01f83ca02c87d69c6a5f918cc1160579e8a0c286ca7caa0e62168c3e114a23e7468632722879601b816a3ee88faa01a60118cc1162b4815e1149d1a8399a3e69088aa227a18e831961684b8632236a09e0c194791b2cb7e839885a117a28274687c61129f86107812e72288aa22da0c682c88da01f8b7a1d5909a3f1837615cc1d66dd437702b818d0c2de8a0c2a0d637394950c2de8a0c29f86525a8060578b7e8398116216845e8a09d1a1f18afa40e903e4288fbe1d39c8a22da0b201f8b7a1d5430b112a806525415f83981168388376057830a7e1842e1b244032069f290c2e0e2216830a9a1a66a112a1868358b522e79f2a82c845283a873e74680b620683523368baa309a5fa7e3901a43f90ea34c8c7d0c2e0e27a2843a1b2415f0dda0e683881162169b7615c830a7e1842e72298c28358b56861920a057430b6dda0e23098116216844a7ca87ca8358b5633683da057830a722805a1149d1a04984011f2c44a7ca811621698c2722805a1149d1a049816a3ee88fa213a60115cdb767a285721f29f290c2c8a6071a0c60c29d191f2e0e60f2a0e20dd84227e1843a7228c26045845274687ca82c88a68318ce20c247cb838843a7228cb6076a0c515ce0e20dd85727a2415f6dd815e82c4573108844a7e14377839a0e2045885a15ca0d60dd913a86887ca7ca9496206c3d681047cb1129f862be905d1d3c06e6e146cb0759c8915ce0e215c8b8a1b2a66a6dd46cb6309c8a045885a016874e1129f2a213949515ce0e2045885a7a285726dd81d6722806e1b2874f1f29f851b2de8a045a0e215c9b760759c8a01b885a1128452746812605c8fba401a80697645737a28c0e5254403980a72e05a41772068f69059c05a049a7763808169057e7aa4fc926634f411705d811647f817604581d672287967a281668318402835815e1079f86393a0b22e4a199057c166831815e53589365374403059a0c610087c67a2817604581d672287962df878a866a0b27e1841e2de8866450440304581d6722815e30886c9059c1de045c1766dd81666089c8a045a0c62e6874e411411705d81666089c8a2e59b76327892e3268c360caa0d610087c615ca4f22459f2a0e4801a02781160f08ac7a12922d15ce4268a68d49100c16605d8b96327892e0caa0d63268c3a6089c8a9029b7668f9a421f6895a9ea81d2245890e7ca89ce27c80d6953a59a8d795710cace628b292b6652839286187c61328de635c809e82ca0ea3549da9059db7605d9e8a059a0c60ca9c8a1e58ac683585721f1840282c8b7a4634ac76dd8166831832a72281761e59e8a3938c6e82c8b922db45732dfa2828669f2a7e1857288da0e50cac1668319b767a2806205d81c674680ae0ca87c62b1a0d6699882a03c809a2e48f9e060a40a43c813a83991267e14ac7746a0c605d815e88da0e620388da55f8936566432b059a0c66dd815e0ca955e24d956d059db767a2806205d81da72281661f1840282c8b7a46c841e2db9f862e38b7e114a0ea6999d1a9dd8fa24009312810416705d81da72287966dd9e8a0188d020749d1a02b81668358c6e1078c9e7e1a19a2b194a531bc062470416705d81d2746895a23581da72287962dfa19a7e1841e06392520594b9b1f6a0b221987d655742ab0ce948505de0e22e69c8a0aaa0c621a817631b811a5ec41778388b9a72282aa831886a05da0d633d958905ddb7631b81761f182aa8318b9a722a0e23779047861a0b1377cb8a0168b6a4638ee600290ae0e48fae0278dde03b4c6f8388b9a72282aa831886a05786cb557893a56242ab0779b760aa86ca482a0d51b2cb9a72281d2746812683886ca1f1880682c8beb2daa8091b2c1d274691462e69c8a83887da256a0b223588761b242ab2e69c8a0749d1a04991466dd805a83892368358bea82c87da2e8a42602987c69dd8fa23ed8c6e05a8c7a31d839657182aa41152372e69c8a83894aa21da0b220187d9482c3ea81051472e69c8a6dd805a8389e8a10e81d27468c6e3ee9006303a5d905dcb9a722a0e21f18176451a0b12e6e0e207681c6075a0c67469b762e698c283587e6861a0b220a88625574b9b6dd9e8a2e684227e1813a1158182839809a32da0b1394cfa603b4d3f336a6052e6de8a6dd8e5282c8c0e6dd80624a7900e4048faa43d8d3e2e18b9a835a0eaa1ba04134fdb768fe87c603c80ae02c8d3d394de8a6dd87d62188c0e4b044037229b762e487c61008b6f7a2841e8669f85100dc8a1e59e8a01681663ee8fa61009d1a11797827ca44037a29c8a303a77505dde8a10e9b760168176831880683584024038fbe31b81d274641777a2843a2db9b76016886a39481768398fba401868a6b951ff2e5a669474c126393514301c91421d5474f1e5874e1f1a0c620a918e4ad8b72327a69a35ca0e9470e63210051b31e581663ee9006303a5dd463c8669785147) (ReplayFast.packedGroup 4 0x599c8a2eda0e218c9e8a8b284567e186ca05ddb7605d881223146cb045885a02c805a1b28fba05cc12a10b81711b2c7c63e9a77118cc11601f815e7ca8166722a0e2216843a976900e3ef874e1159f85059e0e2630868a6309e8a1159f861088bb611b9d1a3b88ffe4a7834e6dda0b220496ad057c46201fc166835815e01f91fe045885a608a1860c2dc8a82ca7aa1e58b5d059c15e01f91fe6dd8b96839811621698c272283928618796016809e82c9daa0599f8630b830a7ca80b218c901a213a61d18cc3561cf85664278f72102904a07985ee83a8f827fb430b01f815e2e583920279daa47f9b766309c8a0168796045885a117a28274687c602ba04205a829e3948fb9059c07e0578b960e4801e6309c8a4ad91fe6dd81162168452112a48e2219d1a7ca8ad28c78c1a1f1a0420f4816501fc15e83981167a2830a18ca0d61b29f2a2069d1a1149f861079c8a22a88b601fa0c682c90aa33a87d244c8785206de8a18ca0d61b29f2a0f3815e8398116216a6024068fb6427807e722879601b816901fcb6221688aa22da0c682c807e3e646cb83986328359e8a2d8830a0578116216844a7e1841e72288aa22da0c682c807e1f4875642690f2449905d))))) (q (q (ReplayFast.packedGroup 3 0x2c806221688b682c8b7a1f5a5d61d541777a2805e045885a22888aa82c9c8a2de81667e1841e1d3a4da9774167115807d017c07e059a0d605d811601fa0e2059a0d60179c8a1189f2a2eb84627ca846e74684567e18c2a10b917d017c05e05dc462100405f15c81767a2885a1189f2a0eba0c6017a0410ebc85a229849282c405f02c8bae43187e644a912e44c8f6e4278faa0eb93f2017856a82c9daa7fb852e35241771189f2a0f384627ca8bae1159f861088c2a45f846e746416701f81162ed815e7ca816618c86ca8b2884e05d46cb18c868a01f4633045807e0579f2a) (ReplayFast.packedGroup 2 0x59c116216807e017806e47f8b9630c8c96057a0d66088309057cbb60ca406f01f868a7a2805e01f8116216815e6dd81667e181d6722806e107874e3ee90066b9834e2d8a0b2835881288b415f7a2805e045885a018815e7ca817683181667e183ae722841e1d38fba3e9994e81043af)) (q (ReplayFast.packedGroup 1 0x57a0d604583da200411701f805e01b8b9630c8c96057a0d647f9b76045885a6089c8a1e5805a1189f2a02c8166228a0c61f9816a38080f1) (ReplayFast.packedGroup 0 0x7f1d19b5101be87282a405f01f805e30c806e47f8b966dd8c96))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3699591021080585),(1,27952979976),(3,55399466),(5,7154040715702963204),(14,105667),(17,16312066201247),(23,17617452562460),(27,1116631217628931999959100),(29,20081801185813),(31,31996872334),(32,8670640300698767),(42,29),(46,32829983),(47,28367202957),(48,12528190827145),(49,1996073755959576039556),(51,30917873295),(52,32130567823),(53,4439649723683007655),(54,4439755276799274151),(61,55390856),(62,3283766948358286364),(63,3824198903642761244),(72,33616415),(76,17058161259048),(77,8811378329066123),(81,8811238468959898),(91,7438223057164425),(92,4831699125557795332),(102,6836922119429764),(103,53835403),(104,7296518382493316),(105,6977934486737031),(106,3700037110361572511),(111,27824827531),(122,14675322630318099),(128,12252776573075),(132,1182624660512518715019396),(133,4973807084423358980),(134,14315832778760),(139,13238136266076215),(142,2273262788112291829398),(143,4006951489215751851),(146,28501422229),(147,33333784633),(149,2292127782259433527),(150,620166746334363751884552242),(151,1182775028582410907161),(153,571653829645508573959625868),(160,2165852236374370325),(169,2272955696431133692548),(170,21235810844),(171,40183944),(172,22279759104525),(173,2198555244323287889965),(176,4511883240118245018),(179,14592735259277),(180,6633810581368914505),(184,25146241683),(191,9024753373889695),(196,21381065870),(197,4620282292405036565),(198,25543128206),(199,25543126158),(200,34290114207),(201,114357),(205,14589775357980),(207,8880500969331224),(209,1182624552886484947780740),(221,18564731638793),(222,4402844529298808840),(223,14177993825924),(224,10280715587439108),(225,9059252440496820),(226,47270541),(227,59861157),(228,59853444),(229,30648912516),(230,31859231381),(232,20210784423430),(233,20709452941),(234,20217226874374),(236,20217230544390),(239,1107140187307116556260484),(240,30917873286),(252,62490254),(255,4511953608862430379),(257,10492234943190538),(258,20492646372874),(261,31455794826),(273,33856746080),(285,8985096188935830),(287,14663329332889),(290,10770410850248210),(291,10774259678341171),(294,17212682104501),(295,8809175004834451),(296,17419511625397),(297,8775502729670297),(298,31054196374),(299,2310247085608601717892),(301,12806297577106),(302,16655125670067),(303,16654588274322),(304,16655125145234),(305,4404043547681582259),(311,8597929985124405),(312,2183901135422660664),(313,16792832002101),(323,553542475641750233030148),(327,1211263736783643927217314),(328,34157490305),(330,17136699139225),(333,15146920528537),(334,49629845),(335,64322213),(338,14593809532568),(341,2254328210102042043524),(345,201515),(349,32931145381),(351,33876400736),(352,4258023998990872621),(353,8318861532272685),(355,4006810751191576243),(357,33200629415),(358,25549431974),(359,4406377427793464),(366,2310106995448637972),(370,2183724109344566825),(371,26267915427387),(375,3392699551838138413),(378,66940575),(380,4258096022131628091),(381,2180108500249846241806),(383,25146780326),(384,2309272372467189492356),(397,7336230560174479404),(399,3970287446398942866),(400,13081982624938),(401,66184941),(409,8422835583794838),(411,33460399240),(413,4493057671926726297),(414,1535776258602712896903684),(416,16313948932749),(417,66975412),(420,3897947000169375890),(421,2309813013807095421572),(422,2310315693145091625),(423,27832172185),(427,16380781481101),(430,32932980379),(439,64828040),(441,13449243309403679),(444,34273585305),(453,8354875116201114),(459,12886359923020351),(464,34426712763),(470,22280832846357),(471,22279762250253),(475,32935873173),(477,33480354509),(480,15696548434117),(482,31326309001),(483,4205497726623100036),(484,31871062732),(487,17139791923348),(488,33333260345),(489,14592731589266),(496,1163827537165161588667027),(498,2002453400643193353),(502,27432946341),(506,1018956456831687860072518200),(507,16315023723140),(508,794233480274071465295645704),(509,2039292057778137096),(510,4439755275991616150),(514,7438223057164420),(515,16383207117454),(522,15970888681608),(525,7335878853892539431),(533,16108059989642),(535,8176888847086216),(539,59853453),(540,32930351748),(542,28635905689),(543,5984763572326273548),(545,31858448010),(550,4511425704496542861),(559,16247378252996),(561,16245767637132),(562,66976505),(564,47270532),(567,48053902),(568,32945568436),(569,310076349858134020144789518),(570,2310319202811289102),(573,10874888962076),(574,203559),(575,62496963),(576,14321487285390),(577,16383207117966),(578,16383207115918),(579,16383071587470),(581,7225218963977),(582,2310319823034555981),(587,62246604),(591,6056750865802366991),(594,54368969),(599,14664815966901),(600,16792828323893),(602,9024618767149721),(605,2364574882970855560741),(607,54366859),(608,3501383942355362948),(609,17136296486041),(612,27971656327),(613,17548613347993),(614,7755433906367141),(615,17418832654996),(616,4185965305452853277),(617,16797136160916),(618,17479759330844),(619,8739489407319068),(620,4474618165323905048),(622,4511425704498371204),(623,9024618758498456),(624,2309344500499629018244),(640,33885112483),(642,1182882831296512159260),(648,11548249968366105),(660,4512343270923849),(661,4186670233060135433),(662,31998188191),(683,65373789),(684,3898442266671648901),(686,34426698399),(687,66181863),(688,17556680594597),(689,93848),(693,12393708111573072),(695,17626207217340),(696,4475784073818229398),(701,39487557129),(703,17136296487577),(704,25168269336142),(705,10773503226701330),(707,4777833921411843106),(719,27836910751),(721,53552781),(726,162603),(729,64309901),(733,22292655802901),(753,34558303977),(754,12806297577109),(755,17625662188185),(758,17556665624210),(762,3840053628377610),(763,8318039591262733),(764,17066872826908),(766,2165675695628361225),(767,213845),(770,4620675246526417096),(773,33349817032),(774,65131208),(775,17069315248670),(784,8425243860378778),(785,2310319747862918709),(787,33737496202),(788,53310635),(789,4295746193206367394),(791,4547983230514599052),(793,17066905120825),(800,4511425704498375309),(801,8598137351514165),(804,33885099717),(807,66181836),(808,33885112491),(812,33350341350),(813,3912966614556169),(814,17626205091995),(815,8315216172445741),(816,4401504215893301797),(817,3591766269508623),(819,15902035250318),(836,33348244135),(840,33348244198),(841,33871709757),(842,13836948417669),(845,14588969297037),(849,26130210138683),(850,51734693),(851,4185192337487710217),(852,2238015589686994965),(854,4277237421538617997),(856,17626206939836),(857,34020880053),(861,8989434394805410),(865,612899218765314208040839842),(867,2310315555570870810),(868,2995182450250107400),(869,3529349403372005657655),(870,4367909822055121521),(872,17350251357876),(873,1182847685273247051831),(884,600790960098548416147959958),(885,66965179),(888,8953906156915894),(892,2236279510269910647324),(893,34291970747),(894,13238136269221943),(902,34425137384),(906,27419548298),(909,4439755275991593622),(915,3699934615312906),(922,26199199117886),(923,13378667594151477),(924,16245362595977),(926,34426711227),(944,17626207213756),(948,199475),(951,2032968233055828383364),(953,22279761463817),(954,13449243307596862),(955,1216004116748851499054230),(956,24200636446),(957,34559090367),(958,17626477227246),(959,17626477227198),(960,4620674419198098594),(961,17626476174526),(962,17557085609150),(964,4477021452532792),(966,48053914),(967,14251951205518),(972,17419647444658),(974,2255782325351905339),(982,4024542159108594213),(986,32139219109),(987,199463),(989,208749),(990,7498148007314492438),(991,27836125838),(992,32932193957),(993,7298155903778819076),(994,9291426235685385),(995,33348768484),(996,32139233480),(997,34291965111),(1001,203529),(1002,207625),(1005,201485),(1009,199439),(1012,207631),(1014,2365749202913101174410),(1016,28506688165),(1017,203541),(1018,27971623559),(1019,4265088844609609),(1021,25011505813),(1022,34291150486),(1024,201509),(1026,7437668863781001),(1029,29045895830),(1031,4511953607518947994),(1033,5318266220830557223),(1034,215849),(1035,17548612031647),(1036,2208627126535143647411),(1037,14588955633692),(1040,213805),(1042,22280833894933),(1044,2365785690349556040866),(1045,17004902058142),(1046,63822540),(1048,83614),(1049,99871),(1050,211771),(1051,66092),(1052,21381067406),(1053,31865277069),(1054,208751),(1060,222017),(1061,8989020060222626),(1064,203589),(1065,2110363386518712341),(1067,208709),(1068,2143575933531698788393),(1069,11584469705740368),(1070,3680292820183166989),(1071,213837),(1072,211791),(1074,217935),(1075,2365496931657792978082),(1077,208721),(1078,213885),(1079,53534796),(1080,47266868),(1081,8918857738975413),(1083,33885115557),(1085,208745),(1086,215929),(1092,220001),(1093,1792582477283928380548),(1094,4403690527253647421),(1095,17556010027170),(1096,7155734524663464994),(1097,12885122160547343),(1101,17556817173694),(1103,7507624616864906),(1106,10492441101620746),(1107,17143959761079),(1110,25550747299),(1112,33341614109),(1116,217969),(1117,8777707393747080),(1120,33468274329),(1121,6838640511356036),(1122,33885641444),(1125,13449173378833982),(1126,34426680991),(1127,17626478013678),(1128,2143575159334322085929),(1129,16313948932740),(1131,17626478013630),(1134,605636534121101682309176),(1135,16039743163012),(1137,33476143769),(1138,2310108301523187767),(1139,1885177189232777915416),(1140,3699934615313933),(1141,6777679272678298168),(1148,7755225462302373),(1150,17557354542751),(1151,62212745),(1152,17557354542744),(1153,56981151),(1155,65136361),(1160,34133006364),(1161,12393710260365897),(1163,81048),(1175,9024753373902498),(1190,18489569711110),(1193,586236700529506369428604044),(1194,4401786243832358924),(1197,61171877),(1198,1173569987810915810359),(1199,4277589541349825160),(1201,32812922551),(1202,7507628377325209),(1208,11267803498704425),(1209,8597929985077813),(1212,4259573763872444461),(1213,8601235780072044),(1215,12956454058762285),(1216,4265295664937001),(1217,13766353039497),(1218,13491065852421),(1219,33885641449),(1220,20081805642249),(1221,8316453934667821),(1222,2183901962205182025),(1223,6626916070092853),(1224,8811239547181722),(1225,4403831274281687125),(1226,4367733418487251569),(1227,4402985264509692548),(1229,300138674135202012910626620570),(1231,4457805617201508002),(1232,4638654459053193404),(1233,17557489019545),(1239,17413864523916),(1242,3912966606691853),(1244,64856729),(1246,8742593091709108),(1247,2365441265846148167725),(1248,2374882537592023500948),(1263,8178121091125289),(1264,6633810856246812717),(1266,51304528439),(1268,17205151229082),(1270,12527360829992),(1271,2337338838533113451652),(1272,7436843795895821),(1273,28369841842),(1275,4401363203525996585),(1278,4510297531466984083),(1280,21917385244),(1293,24199063576),(1296,12390737668124),(1298,29045911193),(1299,9023990740877365),(1305,24199113355),(1329,8918854247750298),(1331,12939161532441),(1336,16798203341490),(1354,47767606),(1376,28507678796),(1400,4511425704485265035),(1401,17626478009534),(1403,4403548629875124868),(1404,11971014608316948),(1406,17479759379519),(1408,8738530569809983),(1409,4602520039787431074),(1410,2143214871364120891942),(1412,56701575),(1413,16383207119502),(1417,24467534393),(1424,9019453372170293),(1425,28368791731),(1430,17073763356869),(1432,4403828994703911461),(1433,16862759955090),(1434,2898338761752727808538),(1436,2002450922709193734),(1437,4402210521105330229),(1447,65073192),(1453,32931145365),(1454,25924438882360),(1455,4401787484004968998),(1457,3807662936205324825),(1458,1182763120097559780877466),(1460,28636441241),(1465,10874486308892),(1468,54359711),(1471,4404040798632495157),(1475,4547982818469323930),(1476,8601029357710029),(1478,8985096728695962),(1485,17139791915668),(1486,8776811894117060),(1487,34291970773),(1490,2328115997152212191802),(1491,4403268665779235474),(1495,14320815146638),(1496,8316453934667905),(1498,8177094996856965),(1501,27432884296),(1505,2180468788219767463981),(1508,8989434392459452),(1509,16247378778820),(1510,16860746704530),(1516,27420301340),(1517,77967),(1518,8951004065997327),(1526,4493410821315308682),(1529,66711681),(1530,66713729),(1531,15902170780814),(1537,16791486146613),(1538,13975604524722),(1541,24206461151824),(1544,62212749),(1545,14252488078981),(1546,8670639898833543),(1547,31192879769),(1548,17626477194911),(1549,16315023723157),(1551,17143954774724),(1552,31455794829),(1555,31320001173),(1557,8775229331048584),(1558,8318859110013477),(1565,4401293662086260232),(1570,34273578143),(1571,1196551483668824454663300),(1574,3753621256284446765),(1577,12528176622620),(1579,4402949392941738532),(1581,17620136927293),(1584,61164173),(1588,153671001157223430222937863046298),(1592,17140997254809),(1593,8915967357323404),(1594,4259255867573033508),(1595,16039066291853),(1600,17626476936372),(1618,33347194021),(1621,9024618750634649),(1622,17625670315673),(1623,9018489146763829),(1625,9023988857634869),(1626,15969947824776),(1627,8917891906114700),(1630,3807312189445138980),(1632,28501420683),(1633,17136699133078),(1634,2310120247046198598282),(1635,12805889144458),(1636,4185192348241653801),(1637,7755433906366629),(1638,17418832677012),(1640,17414663260825),(1641,16791480109621),(1643,17555459489422),(1651,4403832096503683125),(1657,4295601049061874729),(1658,8914590545564826),(1660,16386434642598),(1662,53549703),(1670,9024610562558596),(1672,3808369376994810405),(1676,7083486392946823),(1681,8601229862164533),(1682,9024618764531893),(1683,27425319565),(1684,4511425705306069133),(1687,1182775028789914136631),(1688,14595956746893),(1692,2180108499150053595668),(1706,34426681015),(1711,10384342939601924),(1712,16237696440345),(1713,17131724417160),(1722,14311925762056),(1725,4258307123239483448),(1726,7789308166874244),(1728,7226149638314630),(1731,17557086395582),(1733,26749511816),(1736,1921998196476869644842),(1741,1792762621681474276484),(1744,17556815048351),(1746,8174203805159465),(1762,62496461),(1763,17625670871253),(1764,34274623129),(1765,11759152459977801),(1766,31998451402),(1768,4619543832922708517),(1778,17144227410085),(1779,17139652980377),(1781,13491068016645),(1782,33468264969),(1785,8988814572872866),(1799,4257672570829038637),(1801,41759894),(1805,31602362568),(1810,28483561501),(1854,66952863),(1864,4403689086428172319),(1868,4477021452531771),(1870,17625670871193),(1874,95896),(1880,4366182001142480526),(1890,9024756743525052),(1897,25550470793),(1899,2254688814729420373045),(1907,8354669894144648),(1936,8601302889474189),(1969,8775230137141384),(1979,41759897),(1982,8742591207155380),(1984,2365785828814459333282),(1995,2365440632115133700644),(1998,25140472974),(2002,4566455164511287461),(2034,31870783655),(2038,49114776),(2040,2032968338815789897860),(2042,17626476960958),(2044,34291182759),(2045,8988952414484130),(2065,8176613286291592),(2070,4259574310397581880),(2072,4602343773654837922),(2076,17557084555447),(2111,4602484373706075798),(2123,8916104796272287),(2125,16654588274325),(2126,7085755747341444),(2128,4295746327954907708),(2131,28635902614),(2132,25550470806),(2133,48807997),(2134,4566173758384342178),(2135,25543124622),(2137,8918445423950011),(2138,17626474052795),(2141,27017948296),(2144,2347050046295766572186),(2145,101029),(2146,6561611423455139883),(2147,31858448013),(2149,47270549),(2150,31869474987),(2152,199467),(2153,12389946041485),(2154,12393570708109),(2155,1921456566119264700936),(2156,8178677569393288),(2157,4511953607518925965),(2159,17556950864088),(2160,6836922120737924),(2161,24184388124),(2164,4566420599288202402),(2166,17626477220583),(2167,26268053304887),(2169,49114783),(2171,2125489690049353958554),(2172,26268053337143),(2174,211839),(2175,605636407631978352910398),(2176,41757835),(2177,33468265108),(2178,33460399252),(2180,3429362618889694773),(2182,6697975105284778),(2183,4494221511301360290),(2185,16937119215254),(2186,31870799048),(2187,32140284616),(2188,27019522708),(2189,32140284620),(2190,16797136956100),(2191,33885115625),(2193,32805067465),(2194,16797136956052),(2196,27836125855),(2197,17556546614943),(2198,34289608370),(2199,14042972367501),(2201,8777913827689634),(2202,9024618089248923),(2203,8812479994746011),(2204,34022468244),(2207,59853461),(2208,31332602023),(2209,12393710260369481),(2210,7613177734705813),(2212,34013014681),(2214,9024618892720309),(2217,213819),(2218,27017948308),(2219,4477021452532796),(2220,3507191623459506518061),(2221,6836921314120841),(2222,34291970719),(2223,52769430),(2226,31333126309),(2229,21381065869),(2230,66952909),(2231,12428894635872336),(2232,26759229106),(2233,25146769038),(2234,28367743155),(2235,2365440632115133732909),(2236,49102486),(2237,49102489),(2238,67497655),(2239,7613180285632153),(2241,25550470809),(2244,9024618900871373),(2245,34425137303),(2247,9024618760337077),(2248,17626476964056),(2249,2364142396675182580260),(2250,4511425704498656907),(2251,17557489051864),(2252,2365677497923269665942),(2253,12803069777029),(2254,52772505),(2255,9024756740372668),(2257,33467740819),(2259,3897946999363282058),(2260,17626208522421),(2263,9024618759286453),(2264,2051558879628159169685),(2265,13378805572876348),(2266,16247378249356),(2267,25543128217),(2268,215881),(2269,17418838702235),(2271,8918925657080994),(2272,2143214869714853450252),(2273,26336755742776),(2274,64828052),(2275,29772729579576),(2276,33349817060),(2277,7613938893686920),(2278,4638616728295019148),(2280,95903),(2283,8883330581113012),(2284,33468265096),(2286,33887215341),(2287,17544847633550),(2289,7754883076790411),(2290,54367433),(2292,13081841052814),(2293,4566454059486235285),(2294,17557083487415),(2297,17626476149947),(2300,8847524772546700),(2303,2309826278006493737),(2304,47270537),(2305,8354461990884038),(2306,32140282060),(2307,4205392174315573398),(2308,8777907373172915),(2310,29032788616),(2312,34290130107),(2313,28507736741),(2315,17626477228782),(2316,34291970798),(2321,17418833472196),(2324,17213353486002),(2325,52769428),(2328,29039080072),(2329,16383207118025),(2330,8706511870202504),(2331,17556546616507),(2332,8318657663932555),(2334,13975077886396932),(2336,30648912525),(2339,33885083301),(2340,17626204326588),(2341,4494255456308529801),(2343,17419503770313),(2344,4618382336314599987),(2345,4602484373706075810),(2347,11267803498442797),(2348,8318658068973723),(2350,31856872068),(2351,8213862748890262),(2352,4439755275993715350),(2354,32930613892),(2355,64309909),(2356,6414433838246534),(2357,16930540701334),(2359,8914728121099418),(2360,66928281),(2361,49888915),(2362,27971654791),(2363,16247378778764),(2364,15969947823752),(2365,25550470798),(2366,8847524773337796),(2368,31856872077),(2371,13357122403972),(2373,17074032593096),(2375,16314218419850),(2376,15212555105962),(2378,4403268670215775896),(2379,8883537143519924),(2382,12393708110518857),(2383,12393710260367437),(2384,12393708110520397),(2385,25546276506),(2386,14592727393421),(2387,62220453),(2390,2365583970761425308180),(2391,15146924716692),(2392,1921853942472090087977),(2393,64317605),(2395,62212740),(2396,14962169425743952),(2397,4258096021049998381),(2398,2365368574519478876717),(2399,27836124301),(2400,2180469415755275064845),(2401,4404040798633028260),(2403,1173570164832963957310),(2404,26883205769),(2405,9024618896923324),(2406,26875318812),(2408,17626203261628),(2409,189281),(2410,27425327757),(2411,31863166629),(2412,5393260531175452),(2415,12393711870980176),(2418,31328406153),(2419,34022468292),(2425,33348770537),(2426,41756302),(2428,3842321375579657),(2429,20217629527567),(2431,9292596612697092),(2432,20218434833935),(2438,51304526395),(2439,20218434833929),(2440,18562718372870),(2441,33468270233),(2442,80936),(2443,4619543834538301989),(2446,3393263744272378002),(2449,31320526470),(2450,17557354572987),(2452,31320526473),(2453,21231581209),(2454,58536596),(2456,12531150966405),(2457,9024618894551205),(2458,59853449),(2460,16317848590536),(2461,10313974195424260),(2463,6977933679333511),(2465,61164169),(2467,28360124552),(2468,14664815953049),(2470,33348244172),(2475,33886689996),(2479,29175148210),(2481,62232739),(2483,31856872085),(2484,33347183241),(2485,32945576107),(2486,65132265),(2487,4620602260527876796),(2488,16930540702873),(2490,65131171),(2491,2291601657314299973782),(2493,12390349482628),(2495,32930613901),(2496,12531135705628),(2497,31998186126),(2499,8989365810359486),(2503,34291178679),(2504,4258096012707524127),(2505,1921998830070982023740),(2508,4618590962878550584),(2509,4566279105339288226),(2510,13484418940039213),(2511,2310319747862655021),(2515,24459395129),(2516,27017948181),(2519,2310108303670671416),(2521,53516319),(2522,77855),(2524,9293627405898246),(2527,28367202948),(2529,31320001161),(2530,3898195630326878342),(2531,4638619276025911986),(2532,28507685469),(2533,7444458926604590606),(2535,17625670343397),(2536,16386830994574),(2540,4258130517422007341),(2541,984109663875323186975876),(2546,2365441265849369393197),(2549,34426678943),(2550,8775501788295826),(2553,25140474510),(2554,8527630232802962),(2555,2162474519576435321506),(2558,3392558803611570697),(2559,16655125669509),(2560,21380013195),(2564,3840672102620681),(2565,17557489022623),(2566,17548748608671),(2567,49901219),(2569,27567404677),(2570,8705411282995336),(2571,33460398227),(2572,14869487763097),(2573,22186109061),(2574,8774264564563609),(2577,595841864647958121852769412),(2578,93855),(2580,16930540694671),(2581,31777311),(2582,16796599274132),(2583,32932973188),(2585,16797136160921),(2592,17626192504997),(2595,8318657665536652),(2596,1736990112672211292710)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30335,get4 s30335 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30335 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d495bd2bcd4e28c59ac648b81b211e86f61c084c50d3cb962ba834e90ca42e29a8a965c348ff6f49c7225e9c85165c59607488fe01b83ae2e5835e5f984663c045970eb806e47f97e6426919e27489f22b0982286190f21658c8a9e8882e2d5895a3dc90de43f8cee3b888665de49477fa8cf9250ccfe33ba0cd057cc8a323a15a899815e2f4481b00393e261a472f3558add17ccb8e9e7449379e9c7a1079f750f3de6e7da841e71b43af0f3846617c97ea0eb9fea1248f5241745f343c83ce07181d2073906e0ad989a2d78cee1cb43cf43c85f22d783ce07790b233b913917cc3f201b8b7e02a881a3cf8f4a3d48f2a2508fbe5fa8c9617c97d5250c59656f481b01b8b7e1cb8fbe5fa8c9617c84911cbc5965f9904602a868917ccb2641445972329d890f3df2283383ce7a0456710e9c8901bc06e017432b006a78905de84a0ca406f05d844a01b432b8ec922d01bc176118881a7dea0da30b8942337906e01b81765d8a18631ba0ca71f812a116a5761cb915645490a2159840a17b85f21658f823fd8f063b0a0de69c8b760ca494301b976205d846225048a70faa035206c176118806e05d9762250906e3be88a620690f1250c3622f0845e2e2994a0fc905245097e9229c06e250976241ba18648f81de23188a5250c06e5d88b8a99a923e41b481b0fa923501bc81a7de81d607181da6da9d1282e8af22c080ae04ba0ba8368d02236818e3f590d641e894625091261f187d6216806e832481b05d84622064cfb5799099206c81a3378cfa05d4edb2bc8e5133ec1da411845a2bc8726823481b206906d2c0c46205d481b6308176076881a33e84620758e2640398c205d845e2db81da2068cfa3cd88da4969e0204b83763f5907a2c08eda1168d31496d8c20f7909d494df729609c7548dd236715523f6a4842e6c7523710b9f55482c08a93251c34da9d0146cca6e92c417705d805d463c0b29dc50df7c8a03a0f49b6d339c3d280d432b0ca81623394f737059c560f49a912aecdc290b884f11a8efd100ca6a8fc417705d840202a8cf1100c17602a874d05dc84e3dc8ec22e7a4ce2ae8d721008d4a0e5808a05d90dd44ac31248b41770ab80aa44a8f5205d93a9437d0de0ab817645fc0aa4eb512b3d4958543ad7ae3cb97a12aecec22138f725f9912a38f8eca2b38ad290988a6077a4ce2ae8fff0ab922d229cffe22990dd33ccf3e3d495b9213c84e5fa85723dc9762113845633c484f3dc90f22138ad23b28a8e65b81de406484f406884e07790ea43751470778b5d450cec235ca8813dcc05e450845607681d611390f23408f722d98ec25fa9fea1245143450805f02a805d403c0aa52d4f73403913a3dc514307581da41b90f245098c22d98ffe3b08e1a12451434038dce44ecaf2411c0aa56c4cf37fa8cf21244fbf4118fbd43cd13215c88ca1d5c0aa1d5457343c857144cc0aa1e5512f2a5831944ad7e6762909b426849143fdf1680b83d682d50f33cf8f525a84cf333c8cdd42acbc2652433f0a7833d339d7ae5e88f165ea4afb6c79b6a10b9a91213cafa40681de1e2884e42a4cdf3398cdd401d6c66784cdf8328cde8334cf3340a6d2401407f2d0874a447807d339cce633ca0d943ad0aa33e9e7e7c790c70f1a03542ae56280b500f3dc8cfa403509f7d5a0361089e493dccf726d8509b3d48f4a417cf3e5f550473cf8f524d6503f141a0c1406d01aa249ef5406d01a0f2a7fa792501b6b783c66cf50074018cde403de7e7c783ca6da50077c89e820f29b6d3ffcffe82e8cf282d4fff33e8cfe8324fbf4db8f424d24d03340a0be337a0b9340ccee33ea0d92becafa340a0320f19e793e6de4a0f29ef53dcde760f29f153cdde821089f7d3bee0ca7dd842e71e4c7f3b8a0a61f99b5d213c84e82a884e31f4ee31f487d66d94b7b2dea0c9394e0b679d83e66d84e276b79b6a1089b1d380cdde78984d674d4ddf13485027594d033408af9373c81a82e4d3f34f9e7a6b783ea7924d3f34f83de0f89b6534fe0320f99b3d34cdf6a79b84228254d030f583ce79248a7213a0ba2299c7d31fc86671f4c6f82a9c7210b9f6d308c9d2a0a4b5f2d79609303dd126ee843a7384b9b10e9c6d2dede7a1089f752d7cb5e0f383da6b74b6f738842273d4b5f79e9b660f29f192d5e0a66d783da7c44afb7c69dde0f89ef5229c86682a486b82e9e7610e9c75213e72621a886271c481b7dc842279d48030d293b51e5d4b23cb94c11e1c7863d38f2e574478756d8f2256f475752e8f4e52c474f5718f4256c411f00b801e04744471118f4e3cd95b918cd32a18c417705d9af51b2caeea11468b3cb8f42572a43257146334dd8f2e4d345735a68f425aa44930eb97ca3d097e1111d5b63d095cd100cd4a2b48ec23b2a6fe8fc43af3d384450d3c9de2a18ef905dc34e0a781750d3dda26f48876765432b57295b23c595c50c2dd8a5f941776a49b6a21d9b5d059e1d28998e262738bd1057c9ce385411768e9a1e25e98bd) (ReplayFast.packedGroup 6 0x17c8ac6150c0d288185423d7995917cc2e23c5849a196872e3ce827602a833a5b48fee35e871e17ca84a33e4fef554a1e65224f3b02a834a48ba1e64e5472f0b8849a19680aa0ce86ce1cb82765b48d7aa12948935ecaaa02a8e3236ba2ae963a2be559472f1968e321b3834a02a85ee2aa93b236b8a169638f3a1cb4ac72b184991d3c0aa572449b03497ea11182e2126952a38ca1f247a90921b5865a0d280aa49b92724eb8d7a2c0833aa0e9485126c0aa126874e545a3a2629474f38c80aa2aa865a0d2a1f21b591da47a874e43690928d992e231c938a28fa346257a419126c0aa1268ac21d3952e04894691d3ce3202a865a87c91ea42492e20ce945d126c49a02a8aaa1d3952e5328c723fba33a546474f38c80aa2aa865a36ea1f21b5a58e47a90921d38d7b1718739126ce3202a849a0d29391126c0aa196834a87c86d64ec91ea171a38d0b8c0aa03495ca03480aa126834a4ee82e202a928a4a1a839126c0aa03494ea31c8aaa574849a3fb957a8ce89970d293b9257c26e880a5b11d3e33a55c472f02a865a4ec939a5ec895e1cb449b02a82e30ce9491034c0d23ef874e12680aa034844653682e2411954a4ea948231c899628f95261b480aa4988dc21bea4223578d7a38894b24c385be812474f0a4922e126c0aa03484468e895490b8c0d202a82e256d40d341b80d241780aa1d386b63fd8dc202a833a47194625218cfa9088ca6334849a24a947941bc0d248b48e702a834a4eb40d341788e637080d1239d05e02a86b61d388e6200c0aa20048e7370a25632986fe02a865a2aa834a93d938a4eb818606d8c7223993a1417c2e202a905e9388da5417c0aa0b88fd70d293b1357cdc27fd8d5e81840d328f826e2ba870e882a36e0c785422a28a9638889fe3c28e360344f3f28d914e0cbc706a078c06581832e81c449b605a5a64f0444717b86b50cbcd5e12642e33798f3e0b88fbe3798f3e0b88eda048832e1114f3f379870e06c831a0c78a9627ea70d0b8cf3e0b880aa5184f3f0ce80aa5b942e30b88ee20b88f3e3f586b66e490513cfc2e23f58f3e3d381220d293cd414c0aa3fdc33a5234fd70b88fbf02a95b90b8cf3e0b88f8302a8f3756d8da70ce94890b8cf363e080aa42680ba3cd86b6265946a1719212485865a99282e227e947631e8da6853947d3e0db921ad4f3f47e86b50b8c2e2992819e27489fa8d34f3748086b53c1c1b62cf89f60c748e724a88e53c0cc6632f4bf32fc85be17194b93bee2e675845d7175938e16c9391175c5c217594ed3b8c0aa5734edf02a95c53b6c0aa5234e532f99385340cc7231e962d33fcbde5464cfb02a947d33cc0aa51c4cdf2a48655288db0223145732f990b628843f30fc8571332cb169454c7f048948531bc0aa9c0452714985a12ddccae4e84ac302a86da1b594692aed3ca1b585c28e14a531718755283e46251a484f1be97191e3c0aa1d5953a29495411d5c6ce9cf472f02a93a674c93951a2da8a6a784226a3463310e9c5917ccab634e8a0e46e45977399bbe10e9d1d0fcc3f2108841e72f45737ed9c3a10e9e150fcded210b9c09017c06e01743af2e5a27d0cae22e30c811f255879101bc11e117806d05dcc7e1a2406f0ca81da075806e608811e11890f205d8e523b683ad05dc06e0ca811e118845a25197ea5f9872e076815e07583622f0a15a05d98ed0cac3f2047832a11689450cac11e01b97e65fa85f2116844a41b832a3868d720e385950cad06e112845a17c8bc2304859628d91fea208392861a35e0ca43f3118811d0d3dcf61079ce10c2c3f26a4411f0c2857201b86320479822213411f18c830a15c909a0d3811e01b8c323348cca2ae846a29a8a8e1e3914631746330c2806e4c3811d0c2c06e18c98222dd830a1d5884f0758b5d18cc06e047834e38f863230c8ac22134b77232834d2d5c0aa498474f33c874d2c0c0aa5704af302a8f4a3d495b5250c0aa56d480b7db9d5625e9f811e3cc320d78b9643347273cb95c91a2e0b66d887e282843f36c7841e6b7434f0fc97e6047806e5fa834e44c8b5e075863341b845611a85971c983cd0fcc06e0478c322df8bb688b8cd6252a409059e5ea48b415f1d1874a5d7411f057811e1138945047d7ea057806e11483f20478c3e0d981665f943af2509045059c5f20598e19047c15e01b811e2df8c3e1e492b692383922b4801e221a31e5f9408f204808e304880a964878d047d7e601b815e2df85962ef8dc630097ea30f8c9a2b483ae0d984520779616075844e047810e25a868a0a9863289c9fe11a2da3668997ba62a463328f810e2ef8dc63008b2e2b482a692fa27209a8ede8ad411f01b811e2219da648b45975fa8c3e0d98c9a1cb863285643af40691310d3e352953415f16583ae01b834e5fa806e0eb85962bc8b560d3872e41b91fe2e5835e0e4a54e44c802a35ca3820578b0241190ea05886892d5e3529404af301b83ae165872e47f8b964ad839235c809e2bc4b0302a8f2a)) (q (ReplayFast.packedGroup 6 0x31ca3fd1ddc7765c450338a1a53e5574df32b2a8652ced4ee4ae95090dfc1ba0df4b2f384a40d22cd31e22c84fa1339d2d2c7cb1e2cb8b4a2ce8df13fdc0aa5444fbf02a93913e6df0e6c683de77d4e6f4fba0792f2c4e62f2896139ace6a39b4f3b15781f61534f333e69b3d3c9c3c66bf4f1f7b3a07e0f79ba519cc48219c9fed3c5c06e8354ee3483937939dd0968f94e5f2c684bd127c55e397855101fc0ba4568e5601f849e270407f00e81ba01f4e5f14ba85938cc93a1fa420b74e8e1a924a26507ac20a07a407f2c7807d377c23237782ad127c0ba1274ddf02280861574dd332ba1fd36ac9563064d8707582ad35ec6b23d9805d356cef63c147fb2598d6e97387fa3884bf30da835e1534bcf014a13a0694aff8a1893a2f9a2dd2b8c1b63c745c309ba2022bb85c263885252b1e5a60b44abb3068a3a2b84033006803219e4ab70bc82f66f74a532549ec5289ca6e89a42d33d182d1172cf2a1724a1b02e9031282c0ba96148e302e88e1281c0ba98e49b702aa1c50dec0ba0de495f02e94e123dc0ba35648eb3c988e9175c0aa17548b313d8ddd200ca365ce454b02e85490edc70a0ed47f78a499a11fcc0ba43947c302ea2191e3c0ba9fa478702ea2990e1c0ba0e1455b02e8559154c0ba154455f02e855d153c0ba15346bf02e86bd1aac0ba1aa46b302e86b11a0c8b61a0477f3908f3102fc0ba02f475702ea4011a9c0ba0e2467b445824119de36a4a9403f00f998917ac0ba36145cb1b38699170c2765f645279898675138c9721f041ab1c081a90a9c0860a944af39796c911dc0ba4e04333371a331095c42e19e41c32d084ad066c65e88440ff02a8bf1038c1c200e819901bcf0e01b40bb02a80ba03f8256038934656d90462bc88f6038a4e2095c0aa03f93aa99580aa02e80fe4ea86a6552865a411825656d8a260cc85ea03843b70a18475095c0ba8ae80e303f904602a80fe02e865a1a9954a56f8f2a1b383b6520922e04895b61388a3e02e8d7202a80fe8a4959e095958609da3b2881914e8af80e20818bd61fd95690edc0aa03f80ba19686a655295be3ca86cea1284e10b5d5b61e18121095c2d602e80fe41180aa095934693895b62bc88f5095d22e02a80ba03f93aa0b590461a9954a196a2ba56d8a2609583331ad86c617294b1095c2d61c3a2da03f8b561b981aa09542d703f80aa56f80ba03f904602a8f2a1a9954a1b3865a0cc82d6520812256d83b6138ca0a1ad43b702e80fe2d58a3e58486e68d19b028a48ad209d9956372a4628af8ea6925a4728ad42d70cc80ba03f904602a8f2a2b494da2d586e61a99eeea0ea33aa128a8a2a595b69d382d61e3433302e80fe41180aa1a9954a53693aa0cc94820eda84a54943b73ca86ce87785c29ce42d7210894e93a93220b682d66098051095c0ba8ae870e2ba8dda3c68286622825637442bf2818a1a4e9425702e8e3e9c78cd200e8dda3bf8e9e359a4e60a1988a095a4d683f83b66cd877e66642570a1870214940ff02e80fe48ba2920ce8cfa2a88a0602a86a651b94863d4825651ca286440910a443a1fa43e91720af948a26b82d2986822e32985423e594690afc0fe02e833a02a948648ba29233e8aa23d48a0609594728a1910287e86a651b8a3e35c934615086ce38ea1de1fc9bda51a425702e80aa52186a651b865a8af827651a86c6095948a172945d095c0aa02e86a651b86c61969346150869a51740ff200a4e2200872603f82568ce82bd095c0fe02e88028a480aa1a99222a128756095953657295ae13895d11d5c0aa553954654584e2554425702e87268a480aa38e82562a8952229495a5095c0ba1a980aa26a8726196825654a8b0217188b1095ca1202a893a963825636b952d0afc0aa02e86a655c953a534957a1d5a84a2fc40ff200826e02ea29202a86a61968a3e8d1a20a0af823203f811a26d40ff09b8a3e0af872602aa84a880961225789aa03e80fe16f8aa222c49b74909246a0e472702a8f521c948b302a873a41f908e87e91128a1954e87795c9200c34a02a80ba1a9865a4e593aea1293921b188024eea2ba4ec8a161729385200c0ba0d280aa1a99396a1293921b18f52196869a4e147f324ea286963910a36a89b68dc87f1138c5c636c8aa22f7893a13846e702a92691adc0aa549454302a9491126c33a518444722c88990b8c34a4e540d3710843a78740bb0b88fbe03482e202e80aa56f40bb0b8904611182e217c849a02a80ba56d449b0b8849a31c84460348f5e5fa854217c8bce02a8e3219686b65678ab639d91b687e86e62bf952517cc0aa520454348b8447111826e8bc86b5126c0aa53644470b880d219697ea02a93aa111954a2aea1e654942e312682e2414449b03482e212680aa575449b0b88ede12685420b880aa8bd9555150c0d25fa82e202a849a1508ee298691e6444887a8ce95aa4899575150ca3e49f92828bf449b20082e32b185f20b88f1612685422c08122a12872f02a948517cc49a) (ReplayFast.packedGroup 6 0x27e85224268f5e1598499148c96203284ca2f284e6024915a18e89ee148a36239b9a4602880862b4849a3968f3302a91ed396cab23cc9af602a94a9292ca4a809498f1328bca25880ca024915a139a13639689fa18a898e3c2452312684ca2f28a66859896203284e6024915a18a89fa263a46e3d789fa2758e1e1484e6f1129159032c4ca25884e607d80ca0904ab310d843e6fb498f1159159144c5126644603180903e79d460313d84fe7ae427317493d9032c96213284e684d81f6032827227582529118df29ab457f02a947509cc02a0328e6e13280362f28962139a136396860207d8272014898e2b289d69119a4609b857e0ce8ab1426cf0e74e90992accab21264e6f00a84ca00d896213981f609c99820144d631f18c11148c52215940cb00a84ca00d896213981f609c80522f2a13639686020329afa263c02a27b89e22a686960549159032c02a25884ca00d84e607d82720148bca84d8e5a18089ee278901e60d898e2a68152193a6ae09b84ca2f286fa03245133cc8e6e1449dda0f69ad9180c02a00d862e461827218040cb13280362f2896213981f684d8e5a2b389d691180a203291be3d88d61032c02a27b89e20329186578805146fc02a25884ca139a13627589fa38880c291180a22f28ace8598e5a27b89e200da52a1a58272461901e46f81e1292ca4a13f84f67a651fb857a2e65e651f70d29385464d19268451ef17485b252751d70ce8cf9472d1c663d9a0613b99b5471d1c665e9939471c4d214199d146eda1265184d2677519365185066a1510b28f8e21423d08e71984ee711508f134850671350837f19d5e25e9f95419dee61079ccd40cc41e71a502f72e9ece1079fb1269caca1e7a52e2694f9b6e39d3a09249eb27289ea3874f4b3d29f621349f4d3d2c50613b9f453c9c0aa55a4e6b3e68e6a0f48f2539adb560f29e6938cde1610c9c3925dce32106897538cde8a1099c11159c5667a29c1210f9ed9159ce32159a0e138cc43610c9cc5340deb210c9ca12accd022ac4e031f88915331ccc63809fd613ca081380ccc614284d68054cc77719d6e1369d852ebcbae3314dff54a8c7631c9729363c5061469d852ffcbfe74a4c472d29e192ffdd4610b9bc52d2ded610b9c0d2cfd91a6478a992acd65e31d963119cde327ae84da795439b02e839aa0da4b9181df66821842e71a419b0218ab103ec41e79a40430b18d8d00dcb5600d80aa48e940202a833a8bd921100dc60602a927e41885ee18180aa0128026010836a00d910a19c83621ac80fa1c3819919ccb4a44285ee181836a3d78b3e1ac86712cfcb560d280aa47b90622d5910a2ff80aa012802601080364a180fa39a8b3d2ffc0aa1b186ce4a1836248c460718190612cfe62649d460702a83660da860648e82de39286f619546074428bfe1818b4a2cf80aa5008b552cfcb3e19780aa49da62648c8d8e0b19eed2ffc60602a92861b38b41181c0aa49b8e022ff8ace3118b4a2d5910a418865e1768a1602a836248c86c6120834a47b826e28c873a421860638c892a4908ae24934bff02a83660da8dfe2d58c462858b4a2ff8b3a4ce833a4a5836254a86c64234bff442865e02a90620d88f4a2ff92553d2c0aa012802601080361b180f92ffcd420d885da2d58a162d2834a1ce91ca9d7908247d8bde2ff826e4b3a75257c4c473118f2302a9275380c0aa0d9836a37fd23a40b9061311cf565cf910a2d2835e01280260da82525904b4b2d58f5244545af0f69ad10d8cdda0d8836a1c2828616b4b433c8865e3114b3f02a92850c5c3169569d4d22cc8b23804b3b02a95092abcaae3d38f4a5c24aaf02a950a02a950602a8a162ab8b1e52685e62f8a4e23fd8dae37f919287ea61a8e894f12c7c0aa2b1c34a4e34aaf3bca8560488f4e5c2474b29aa4f906bc7ba06ba67d1d1c0aa51046e700d810200b82ad1b8e57a835469b1988699057c432783403302a950500bc02a00b8031013ca0a257a7fe0e4403b53b94f253d8e3a1b88b3900ac0aa419804e00e87464858b3e49286e62a9802a49e8a1600e874a1d18b3e06da252243927240c92463298ac5013c6e602a802a3d3927900ac6e62ab8b4202a8b1e00a804e2d291ba0df815d46ed27200e874a1d1895207492462438ca62bf921d46dca1294e51a31f49b811ccc73201b4cc70c18cc5456d316126508f1978d42472506b125854e1ba95ee9af9bc9293c6ea12aa1ed292de4e144a04d126c0aa536834a126460741f908e41a91122b58a4e2928605126c49a53a938a0cea4e2518449b3b59222126515736c91d5454d04631d9141451e7ca4519eda10a9e1d451c41a10d9fbd450c0aa561513b02a957d44cc0aa554511702a926d442c0aa48a50ff02a921943cccea3389ec27cd83ca6e750eb542865e55350e705e884a65b4a5729591a286b9ae9437daa270483e672e50d761698e942de62e65150b310a9cd541ed07a6ec843e73a507b10d84326f0506f3529995417c43272e5053))) (q (q (ReplayFast.packedGroup 6 0x144a6b02a95ba19a9549265c0aa351464b89493a1072c49a072864a02a86be017a3a2351464b1928499221cb6a862464b0728ad22b781ca19287262218b963168ad202e8e46010899602a805e198955a32e8ec629a953a3948aa255187f60b84e538ff94a129ac95629a839132ec0aa34b854635c8d8a554954636b8aa24c6953a88c82e1221c0ba2b4835e3b28ec232e88868b5817a05f9231265c64a2b481ca26580ba391a1560174e4739282de67a85323b14d974d798225e547271c98d071a48041265cad20728add192c64a8e886a91a4c0aa3ca95bd192c6920728ad206c864a3918e4a61088863b08fda007a56d221ca8e2b48e8a36288cea238fe11a4c1ca2b481b21928eca9658ec614c869220ec88600783911a4c2de1bda4dd192da1a0078fda39282de1bd8ec647e8649072d2b23d781ca02992a2025935e02780222b48f0e0d78f621a48d063a980aa23188ce244883a01089964b293a9265c0aa36591be2659295365d81640d499702a91024309b9632b8995341c0aa34181ca4ac809e010835e0088f621a48d960d28e524e6469328f8691365c04234192b255a8be652c4d073c38f5e07280a6025935e4a892b2027804236592c2008835e3d78ad20108f624d78f0e3428d0631692ae1008ece38386922658cae46f4d974b09166430a1fa4b395be565956a173879a9e58d9655281868b986b54b3d17a4449166430981656b95925598cae8a18a466e552cb4b0959655a94b24ab85714b0d2ba565892655a52bb24e892a55852b307280a6022a82618a9c254abd5be32b9595072cf5e8618f620d7a56e2348ad202e8d723b3a3761d28402072817a4a9d2320c452a39738f614a7cad286183921a9874a7d252970d2939946fc34a4e848c30d7805249388c129aca8e29a8096230c0a62304d471a386625554b4301b9a3d28bdc526f784f27334a279d9857d21eca3e442914e904449f28b8d7e127474f0ff8479010c74e44580aa4118b4201091be02a9292553874e2d0804241195c298691da436834a4eb8a265718d460ce95a221e9485289c0aa1d390462d080424a4954e5708f620d293ae98691de43e8a163cb833a5218a2634b8dfaa129529289c0ba2899eed4a4c0aa411833a521834a8bd93ad46fc34a4eb922a0aa4b4302a86ce1b586da553952a8799485010d04602a834a4eb90462ce80aa46f95c21d3833a52180428798b42553404302a90460ce94862ce874e3cb804146fd0462ce874e3cb80aa0d2833a4eb9486170804301095290eec3ba46f528f71295a14a2c662553528701ba0414a0c1c693d527f411833a496526f5e684be2c68b2a36f8c12442525b02a925a572a4e2521525b3b580aa49b94863d890eb28f9259010c0aa8bd9eee55390ea0105163a00805141bd16256895a62f79565266c99a41b454f125854d49edb766cb84266a84fdb2218fd949de03637ba0c92b7e186953838a2b7527305f92113d2cf4a77e9e1a1369dfd49ac41e42352670f4a61d41ac06e838438399d8381312cc4a2d3402b00a9069293c02a2934e7700a8e752f3c02a2f3420b00a82090cbc02a0cb4f3f00a8f3d0d1c02a0d146cb00a86c9099c02a099526300a93350bfc02a0bf525f00a98d11a4c02a1a4447f00a847d496c02aa0c452700a8525495c02a7c041ab00a81a9493c02a6c0524b00aa265491c02a623498300a898148fc02a4b2523b00a933d19ec02a19e451f00a851d068c02a068523700aa73548cc02a870522b00aa8391a5c02a1a5522700a925d270c02a270522300aa289487c02a9fb521b00aa7b5485c02a92945eb00a85e90efc02a0ef518700a9185484c02a9434d7700a8d7544fc02a44f520300aa37d46fc02a887509b00aa2b5425c02a425503f00aa2fd40cc02a8564b4f00a8b4d014c02a01440d38bb9f2e10880d125dc9767e19c4210c9e1d2c8c0aa4e74a032c88a013c7c43e7979dee0f49af10f1c4363c79b4e0f19b113c7c3de0f29f053a4dbca89f4e7b39e84366a783de7184e7b6a29be20f49bed340cd027b0841a7e94d0310d842a783486b340886939ce1167cc83d681a4d03340843610f9bfd39bcf1e39b83e20f99b5539be32679a421300a81d605f8211396c1d639c4adf100a665292e59a5708be655c4a2300a8a21263c24209280a2911451326386aa144498f1448ade3a989fa2758e1e292898e1448ea63a489ee27884ca513996679a81f612d861e186a1367d9905a126a1b640c4adf1af8511292c5121af851227e89d63a98e1e03f498f39e97e5148cea63d7451313284e6258a13603280a2148851209b824a275a44688e8aca9ab462b27d89d68e54513148896213284e684d8b362c68c9a032862a02880862ca8bca27e89ee27889d6035898e3d88d2202a86fa144498f27e89f62758e223048956615451347b8512292945e1b4949d18ac52225884ca139a1362b78645148c4ca2f284e625880ca024915a18e862a0068522934a546456452326389620328092) (ReplayFast.packedGroup 6 0x22e87165c38c9a3a0a1b522ecea222e8c9d41ec4ca139a1aa25850270578d3e40983e21068c0d409d02610987460fa9a89409cc0e0fa9ad11d1c7467154f9b7a59c8e10ca0952deccf633a8b793cae03610b9c553c7db9e6d9842a6c947d31f987d2815485725c81f240741b706d8b362154047114a4f60114133678813268e4e7b67f83d66584d331058b162cd804d340c9e227689723e640df27389d60374b6f80ba06a10d9e550f1c3c634c45f717d8b6e10d8d01373cdce39e842a10d9e0939edf9e1069eb1397dad210a9af1340d0b217d4cbb83288a66da4b3b72884267e7434f0d38b392b8ce825c34a472919c3210f9fa5291c42a1099cad160df5a80c84261069c5e6089e59124ca46160415f124815e1098ae1303ddfe70884327d54b7b72fa0da10c9ed12cedbb66ec841a6ee4ae31069c012accd022de480b23f842e2024a472ac9c6210c9e5d246c42a7184747708841a6fb41bf06f9019057c15e70c45c341e8c0d0e3c8d20e3802239743c70f1842a1069e950f1de0610d9f8906fce7a0f18f1d00ec0aa54187462ce80aa40980aaa1294ee8bd8cba93895123caa1de479911200e94fe09b80aa2b8950606f94f500ee2f602aa84a93895125418cae32e80aa53b8f2a87791e64448e3a00d892a246981653e95029a4803a53d8a4617050274e3834a54141bf06f803602a91b653e81b625388420c4a5ea93a98260144bcb40983b100acdca00a469b1b18699251c4ca5bf485f1328bc901fc6fa01f45db3c3894516cc5da16c42cb046885d07ac2ca07a4c4b0d98c4906bc10206b454b15280352fccbf200d467b00d867915cc92615c403f25c803d430c0ba495509f02a9561422c0aa55c4f9b03780513b4c52e9b34b0b352838a95388c51f0d09e1f09dfe10d9f5d1f0c41a10a9e5d123c6ea1f0448b2a18a823e6911a68a40138688ed2122848e0048b0a101507f30b812e102503767284d663345b302a85b254b50175fc97f62a64f9b69b9a6a2a64f2f0b786a9312cbb63124cb719f866232e49eb3cb8c811cdd2e61aa84ca48ba1e6175402f224849a00b8f9a07589ea9ec444713287a100bd2e600b849a1aa86be392980647189ea1118eaa320901670744471cd944d00bc89232d86726b5849a60191c64b984ca00d86be1aa8e4a40589ea78e9c1e11199a600b9185111cc5a70781c61119cda78b82a2a0450172248cb619c9ad611589ea405900e78f8ce278e50170f4844a7754cb712681da32d88924b986aa1838f9b1c79e2932dc9ea707408f2e1808d224c49a1c8c50613492e660187220719cfe47184ca1af86aa39289ea59884223e69f4e3aa8622693845622681d62a68892807a0066ce8cb68024f9b3afa3123cbcace698472313485064b98d9a49a843a7d3a01640d844e3a99ffa1c8944d3bccef214184d26754ef364f84da63c4d9b4238f2d27ad80613991ca40d8ea6513907e2df8eba12684ca00d86aa42297e601089ea3e6877e8c58d9a2748bba492851e30f871623d8f4a07c926a2638ef233b901619c508b2df84e63a984ca00d922541fc4e640d8ea65138e1a2bc50371af84e53feda0a13b98f90aee4ce48282b93fdd79a5ada82d3d3c7425fa4f2f6fa84da7034ef378f84da7b747d31f887d26d14eeb5138031394d80600c431700c8eb23a98315391de1e757851a7f14af32bc90463d38b0135dcd7674f9eba1429e5535dcd7676d85067604d77140851a81b43170c59e4635da02137ddebe848851a76e4d771469d75351ca868ba8655341c2d651e4b1f425a4212b7c93624a91392b1c0aa4b04aaf0b58aae411962224896392abcac62ab89265874ac724e892a5864aaf0b59635260cb023c3812249646db77c9d2613c9dd51a4d8766b545cf1739e0e10e9c31173c42210b9c010b5c2d617b86a90b5c0aa0ce86da56d85ce1a482d66aa8f0e04842d702a833a0b586db9da85ce09d86921b68e563fe46db02a833a1a485ce9da95be1b680aa00c94b2174898228f86ea814849a00c80ba1af83723a79e4e4ad914d260cf0e6aa8d05173c5ce0ce86b51a4c33a2b7422b08a8051173c49a0ce85cd196cd768cb45cf02a85ce56d90462bc8121173c6be17380aa1aa8df656f45cf36e8ed600c85b21b480aa19680421a4873a41f908a87e91724658eea5658ca66e281ba9c19142454956a24c94b2149cbe6342403302e852600c45cb02e853e4ad8e19149c5263518e461ac45c31738cae47890ca6e5452735183022ab80ba02a950e00d85c2a058ff63cb852689ca5ce02885ca09b822a26045cb02e8b1d170caae02e80aa5438d463948ff653c8b3a2b180aa02e865a17094ee1729499394cd460c08aae02e80aa543973e1498f522ce4aaf02e8aad351c33a35145273518e5202a80ba3bc85262b14ef302e8ef23fda2ba1ac4ef302e80aa53b94f21b1865a87791ea42492e25264e533518e4702a80ba0d2a2f64e34d4702e8ef132ec0aa53c46a302a86a12b7c0aa55241a748c81a6)) (q (ReplayFast.packedGroup 6 0x61e9886218987d01ac06a0eb98ba47f98120a591fe9a38012259919501ad1fe0eba68e004896601a97fa0a6919501ac3ae47fa68e00489660a89195004c06a2a2801247fa68e459406b004809e47f896625c80f609140132598972004806a00489660518fe22a08a6204c815614c851604c89660518fe2004815614c8116031849a10a800e04e844a025835e11481d6340415725c896e00484be591813225981463f8835e2a289e20558b9e293415704584fe00e4133031801225981463f8896e25c80ba12686a61e3800e10b987a611a56625e9891031c01225981463f899fe031932614c853e6339a2e13e8039031c96625c806b027852e094401300499fe672806a00c9036136a4ce69d406b0049a2e1ca99fd004ca8229889660518fe204c88ce0d78a8a2a18a7225c89da27789e227180c6112800e122865231e80129338ece01a812a08581724c180820559099085cc2a68799c267b91e217e84ce1018b5a1a84173933844a003807221d85be6068dfe68e814634e81722f0a2c905cc9de2718e2268a87e25df406b25981463f885a5004c44a003848a31e8a862a286522a08a6225981463f888ce095817201a801261e4173051900901ac9660518fe29a380aa01a9a1e40190b901ac17263199c267b806a085417330a8b6a01c887605c953e3f0866a18d4257112800e12291b62e78a622a189660518fe225b89e227184ca4828da236782ba3b28e0a095827211693e5122c032126853a14f842e46f40c7259897227889c616d809e151848a02e80c5122c48a12645a761e986a61791c617e9749122c54616d89de27885a62a08a6225981463f881322338a8a2a18b6647a91fa933856a3b385e210f9a1e68e981a21d84da5c8972a5bd87e23f78489178c9660518fe261e91c65ca87525c9454716d89de27885a62a08a6225981463f881322338a8627187569338ece126a68647e8e921518e7a10f8e661e945bf04a80aa05c8fb23f0a1a23dd914a22185fa39999d116dc13216d875617891b501ed4aa16f951d004d86261a9846617807a17e80aa00445b704c8a8229889660518fe223385b6126425767b981267899f61f8825516de68e27789e216989660518fe240580ba00c92b616d99ee618981262e99f621d87e2083942116dd1ce16d9256489985d495c4d615a98b1489c9660518fe2670980e67188761f89421473c9660518fe2489925608384d647399c1495c9660518fe263198ca5fe88761f89721489c9660518fe261e984608391cd405e68e27789e21698a8a2a18a822988b6647a91fa15a9226401843e611829e405522725981463f8939250291ce058987947ed86210f99e147ad9be10f985d2d9d95210f985104cc35e2a28a86025813247a8b661a98652112813a0718d0147ac0be47a4133126922600391fa02fa4ce495842a02f99e26309a2a49a89de271a4ce388813149ac3ea0759819495c9de27198c23888a862988ece489800e12699ca4bd9a2e17e868e5db51fb489800e630809625981463f88b669a3925669599fe63399ca4c99a6a60ea85e1f8829e47e85fa505525712686a610a91f92d9cb66154a401489c0960d7844a04e98421148b1699a8d0147ec9660518fe22d9811547aca8a2a193d146dca6225981463f88a82145c8ce1454147861814531ecc7a68b842e61a4e7b624843e69d47a7624985e62087a66144dff02a958d095d86209599ed051c14612647a715a8dee5d1454727789c63889a1e68e99e268a986a654887637b83d65a341471e9814614b854627689c63f7882e47f89c61e98146151852e3f789de38880ba46d8dfe39e843e10b9a1e68e99e268a800e21d8dee112968e0f5995139ec7a6051854614b8fde47a80ba68b8e7a31e844a0034fdf2e2895d39ec7a605199fe14b99ca658856a27789e216985462718e224bd9a6a39e967937fc7a605185462a18a6202e8ece47a852e46d89de278986a61798626218c7a003844a169985215a8dfd31ec42a1099885051c14631e85e32e7a669085c5fa004d4a217885be08580123f7425701c8b6a21d82560ac4c7b31e91eb27689c663081d620b4c7b05191fe31e51e36968e6668751c761a8e666244c7b1e980ba46d85171268a862988ece02a8c7a0459326145843e6244c7b259958256a8c7a1a39a2d145c1164c9843e611897a61e44ff13f98d613e9a0513fc4fe14598b946fd84662484f261747a725989721e991be0514c573158bc211e41472988a8a2a18a82278a68e48b8146119831146fc9da271a786077882146dc95627689c6209a686208519702a93a5459ca7227689de27889c60209129303dfda1aa47471d18426303513b1069849423d13a7818432423514f2ec8bc944ec3ce109908d446d11a107842674d511b755843274a508f0f39c2a1069bf5366cd9a4239bed440d9426518a9937acdee37a9ecd38cde2263c802d0adce320ad41ff07f81f21544e3338c84261069c092ddcb764ee50cb74d82966b750b3) (ReplayFast.packedGroup 6 0x3848e0a168802e1ba85223d78eaa3a180c22ed80d605c8aee182861e85489e25bca18105cc0d6182861e2ed817227b8a7208e8b36066a65a48b419b02ea22684d4173035860a187861a02e8172278a2263514173035861e3e48bb601080ba00d8032286a18208e8a9a2d394c623c81fa4b180da0668d760b581ad035cbb612680ba00d803260191ca91482ba3128b4e31086121bc8655030c6ea3d7849a3a18eaa01085223818e1238285a200b80ba00d80320308aee3cb80aa03591ee0da817260191ca91481ee92f89fe304925e49887aa930860e32091522b7811507bc27a09b974d05cc0ba186860a8ba8cbe03686ad035e2e60a186eea1440c31ba8f5e3a18eaa1488e063848e0a168802e00c870203080d61cd852a3cc40d7010849a05c85ee00c861a18781ee0df80d61418cc10dfc37e361922d0dfc0ba02f8721035c0ba00d80320fc8c46338850a0458bfe07481de07d847a315974e2f0a46203541ef02e803600c81ee7849ed664a9ed21428c2e75181f65d38722701812a102903a23e8fa622180a2094837e11ea2822f080d616487f9221c29200da5ce7a9998201c909a6bc926677ba28211787c673a80ae03b47230b3889a97341ef00c837298a417300c8ef218690d605c992e1419a7905cca7e29d817264d8ce20768b3d05cc50610899a9030c5a23828e121ba85223d787021268e863aa8042381802e00c836a03098fa05c84221869975030c49a02e8036030861a1878cbe0718c5611e889a48b8bc2035a5ce6f340c31268c6a318a45200c9676472980612680ba00d86561128452188840e16696be4978ba62efa4be07b80c25d3a67e01480920288d9a10e9e667948e327379ada7988d161cf857a02b8bc9195c0361958cbe07c89ea084974d1c0c49a3a18eaa02e803600c8c86182860e47282ba1bc8cbe27a821248b46f300c8f4a0ae91ca02e80361cd87521c88b4a08489e91bacf561af41af17c893615f419b25f87aa2548036066824206b805108eccd62b9823a2a646a3221917d16ee05e75f84f27f441a727381a5168c0ba4ad44e31a892a90aecef205c42730d2959d05ccffa66e402f02e82722e081722e1802e3d98eaaa198b8a2c68f0e00d8c1a28e82ba0819222130c0aa16e42bb00c80ba60184be07ea2a909cc17200b80ba1bc8f6100bc6aa2e18b8a2df817200b84c212686be3aa82725e5a30649f80323cc86be0da8c760b5857d09cc17200b8b8a2df8b822e18e1230184c2126a3061afa4463a18eaa2c6803202e8aae13889ee29da20a22fa13609c895a3bc82b9138cb122c58b8a2df8b822e1817200b8e123818c06130849a1af8f56335a4463a18eaa02e927e2d48b1a00c84e212f91ca60180da09c8252366810e16896be0da8cbe59d8c6210e84527379e667949ada38c9e62185c0ae1cf8d1615e914d168cf3200c44c305c8e122e18b821afa4466f3402f00b86ea1aa402f1aa8b8a2e08032183860a3d281720a48b862df802e130849a0da8cbe10881d607181da7379e526b6a81219c44c31be8f5d09cc0ba00d85a100bc27202e8b1a2e28b821308032183860a3d2861605c8b7e00d87523bc802e13486fa3d88f5e3848eaa1268b4a168c212698427305c8b862e08a329118f5e1be86b105ccb862e08b8a2c680ba48b817209c84c209286be1aaa5ce1bf8f61130c03202e8c8612e980509cc1721c0922d05cc0ba48b8b1a00c88b209c81728be828611785a2857a3d213048b302e922e2e18b822df8b8a2c6803212686be1aa88b2601824a481a44522cc6aa02e861a3be81c632f48870d290451e9cc1e1e981222c047a730781224228be65a7478f19f80391d4c5061368e311a8c6a271384d671946a314284f271142572a6910214698d9085c25608541175e186a210e81151d1dc3e1089cc11a8dbfe728842270b45bb0b5803217c8cfa52285ba51a45574088fd298844ef02a94b10dace4a00c80ba68099fe7978e9e3aaa08236384ee7f5861a07d861e32f889a27aa54a37ca1a5012dac69a1855d009c36a009804a155468b7e0841e72143cf42383cd194d0667f146373d88ec518cc08a5da45fb3928c4d10dce2639784361069b29178c24e12245df7af843272a45bf80b9c5680ea0364709ef516dc3661048b1d16be4de11399e9169e08610f9c69151c7c221b851714585467d7843e70845471098919145cf2a7d5450f7a49de20f69ae113fcf9a13f843e10d9bf513fcb9a79b44cf1128bd1122c7461774447025929d101e18623143a71bda5210aede5618ca0690a6dece77d83da6bf425728b842e84ca01a13c9dc9085df5275784f27f141333168132173842e16b9dd105cc272111828666141577b89fc21079cc9051c3d60fa9acd04cdc026f883da1a24117782842e6ff40c77669f16742a0c279d850e82f406b22c931d004c01207580f60048a8a27883a5004ca8a27889c627689de29c81462598fe201a80122a08a62233958203180820c481de03d922d031cbee)))) (q (q (q (ReplayFast.packedGroup 6 0x54a417300b817239b421700b803208585ca1aa860a513833300b87421c942e32c68b2a304421708586fa1aa42175f9802e00c86aa182821651342a7a12826b48b81531af82a635b826a05486aa18284a509ac2a602e8ff6054c02e05487421aa41531aa838a0a980ba00b80328bd849a95986be35b8eb63ac8e8e35a8d561c991ba590837e054826a034844e0b8827909aca3e02e803600b8e2a952826a07c8332498438b26186a909ec02e09e80310dfc02e00c994267684d2683436b00b8ee9085c6a600b803202e849a182860e953a19608542e30b58ac215042bb02a89a90a9c02e28f995a74e8e1a36fa38a02ea1366138032513a3221c942733ae8715065c0aa065426719989fd065cf423d495c5064c1926dfa0ee1f8a0f5064c1926de87e683c41931f591a1002c192002819508ed80a31442371e7983e35fa1a5080caca47c41b734d855d066c13a8f141473958c4d045db4a0f88145030dca27278cda729402f1af802e126408702a82e2552402f1aa81b6142823a3a7802e00c80ba02189c627889de2768a722a28012020984a6488312627842e48b800e186860e62b990e9df82a60c180a25ff882e64587e233c40878e88086188860e18681b6142823a3a98e863aa8e9e02e803600b80320458f560108c6231d8c6a48b8a2614a844a98a84521038456066a272080909a09980c22558d4a08d8be604c4237183861a00c9dae0ae827208da00e13c9dbd0aedd527bc84f27cf423700c861a1839dae09c823602d80b26ab427372da0127709d220bb857a51a4237186803208d9d6a164a00108dcbb213c8d1615e827276c419b93b8c6a318853a0668a9a08d850e67981e2336888a78d9dea1659ea26bb86167b242731cf8bc908dc032077811a2ab8671066ca764ef81de65b4117021860e1428ea63a1802e00c922e0b581161158f62496853a91ba3da16c937208d9e59045c08618384563d8a38a91b40873a78f0e02181160b5a3a20e1922e17c925a3d8899e8e2a4569088cfa33c8ca62a88afd045dd4a08e8f560108c7606d8ea63a18eaa00b80ba881a3a20e18a2606682721738cf62f98116255813109ccd4a0e38cde233419b0108c768e88a2693b838602e80361828612119846a02a8202341826625581322f9819a32b82d6524419b72c842e7ea41330b58cf1021c08618281b63a98e9e00c853a0669c1e1368cbd021c20617b81b63a98e863aa8e9e00c8f0e09c819a04c8022028836aa19a30602182d633e84c235080aa3fb408706d8e9e3aa8e863a9827200b8132021802212e836904cc1b600b823a3a78eaa3a18ea609c85ce14280ba00d921248ba62a49f8cf633681160fc81de118813109cc0ba352809e09c837e4fe867906dc0ba0e282b904fe1e602e8036182863e12fa4f649c813e06d459325e85230b58cf90aec6aa1428e863aa8e9e00b81c607581da0ae860a93d8ffe10280ba02f82e60b3889a26298a2644830616442bb07681d607186aa1428e863aa8e9e02e803600c852202f8092168a7e61a586e60aea17619c918627a94c62ab45a302e803648ba6f651992a5164c9e6649980220c8cf21f9991d148ce9e394450b1aa80320dc838508ec03208e83721aa83878e8a6290dac0ba303824a2638f02262a5cd08ecea608e80ba0da8c0e1759e5d0dac23a1aa836a18283850dac6aa8c1823a3a9803298a85d20da44bb1b7910912bc0ba00d86aa48b860a49c440b18786a90e1c0323a98e9e67386aa0da88921d49ed50dfc0ba0b7a6f6a1993dd0b9c0ba0b3a86686a42c302e8c0e175427351987f6660423b1aa80ba900853a08e838e8798ffd08ec53a3a98e9e331803108dc23633d8cea7b442377ac8cda7ad40c303086da0f69eca75084f278d420f083827108ac65e59a417312686be3a38eb63ac86aa02e8b8208a802e0df8172054c2e604d8a9a05480d108ac9667be417300c802e0b0922e590849a1aa86be3ac837e3a38eb602e822a05c966607c889908acb8200b80ba00d80d2183862212b8e7608e8ee2306982a08a417300c802e0b0922e590849a1aa86be3ac837e3a38eb62e080ba00d80921a582363678d1a05c42c300b849a1aa86be3ac837e3a38eb62e080ba00d86ba1868d1e0348d9e259889a48b8237259a55e28c82361a582c10dfc03246e9a7e651861a6e842c392f8cb109ee4a27ff423b2e089de2ee8de20b0923908ac23608a41fb02e81f61828bda3bf419b3118746107843a7ee417338d8c15030c69261d9b3a1469ab500bc17200b8d1e0e1402f0308f6605c80ba066802e84d80c2483402f0668ea605c80c216880ba00b849a186860a3d881fa48ba45630641fb6e492823c0402f05c819a02e80c200ba39212e419b06686a9035c0d65d3419b3a180c200b92c681c8f6105cc1723a7819a3a18ea6030802e02e80361aa8f628968dd66f9884e89b8b4d066c1723a7802e02e80361aa819a07bdbe616d419b0308f6105cc0c23d940d728e8a2a09240c31aa8e06) (ReplayFast.packedGroup 6 0x1898c232e800a0759b6a018812e019a0aa2e8886d04bc00a076a0ba0759b6a01898c283287e60559d1202b80f23e78f6e861882a5a18af685084627c74063002a0360759b6a79f8062076a0ba0559d1202b83de97f8f9e3f1819e7de812e063818a2368306836846a825419f002a0360759b6a79f80620559d1202b83de97f8f9e3db8456112a0da9809f1d065d0460ce834a496917d055c45205541533828151055c00a0719c7e074a0ba45681b2861a0aa231886628941530029069052c00a650841a68f40df07181d6037413f0028c3a30f8c362cf813e3d6871504fc00a68841330029ebe831841a7e84117002872601b8e3e395819629a40fb0c98035034c00a1cc40bf027855102ec00a456a6864ad80ba6928f5602f807902ec00a4568b8a4ad807a002915a0d78d5e3d780b902fc00a02e8f5e85983a63ff40bb0028ec20178f4e024c0ba7ef843e710407b0028b8a0e4801e01ea2ca2c984164ad85520b884c62ef8092384805e3b0899502ec42610a9cc5024c00a2e285464ad8326004858e1c7a57501ed2b61278b8a0e4a1869a1835e2f580be01e8f3e28d8dca3878f5e002a3763c68ffd01ec00a006802228d80ba29487c6132801e3798d3201385463438dbe3878f0e0348f5601080928558ade02a981601e910e31da571024c00a2028091034c01e34c87c61328de637789960029a722be833e02440bf008801a02e95824a38c763779ac246540bb2558a21024c00a768a0de0a0a0a900cc84622f402f0459b4a00b8d926b6402f0f98d4d002c00a00b83321aa402f2bc800b126827a00b803202e86aa1af8152024800a03e80be0348eb29b390b6055944e141861e182994209c826a1e48dea3e040d3002809209e802e14e80d103ec00a02486aa00b8032466a1e608385b202fc27a00b80ba1819c6a7d9a6ce03e400b02486aa09e802e02e800a182826a02f839a8c1a1e6319860502fc6aa002860a02fa4f60e640bf1af86aa002861e3ac8eba39280ba02fa54e06740bf054814a06ea51d002c6be1aa8e4a00b80ba0028eba9998315002c02e024827a00282ae0b08605024c6a602481522d186be1aa827a00b803204c837202f8e467578eb613aa62a04f9f5104cc02e04c81c6076809205486be1aa8e4a002803265099467b69afe73b9d4e7af8296a049eaa02689ba3ad996502fc02e04c809200c84227728502821409304c815267e86be1aa8e4a09e80ba00d802e02f809227a9a6289791862978a7666c9a7e14d8422440413305486be00b803202ea5023ac813246488f504cc1321aa86be02ea5020c5860a09a8eb23ae9e420548b4600c813e0b5852235080aa52241331af86aa39280ba9408eba3ac8316102819e30e9e4241d803200b82e60548b46002a112076879237d813e20a87d604c419f00b80320a98a9a0959a8105cd2327ce4153067817a05f86be1aa8e4a00280ba00b803207ea6fe0718216590867a168a5ea05481720e1421705e817e1af8ad21aa8e4a02e803612b86960ab913e0b341fb2b4802e02e8ebe9408215067c6be1aa8e4a09e802e00c80ba10380d23ac84a651381fa083819e1e89c6a03e9f65067c0ba1af802e09e840e0348eb2129803251381f61aa8ad242d8c8e322861e182819e0ef824200d84ba4b1827612a851d12ec6aa002802e02ea66239a8385090c24237c82510efc89602883be8d844b72b48e4a00d935e028a77e0d144a710386be00b827a0348eb2055995e00c440f1aa800a00b840e129a4ce3ff44a700b86aa10386be2b480ba3928ebe9b38399103d19a072439b0028ffd085c8b608542e7002802e00c9afe6b2851a6eb400b0758756002802e71a827a00c9c121419cce2388399085c02e00c99660b9944d055c27a00b8651002c49a0028756056827a02e803600b80d20738b7e2388216055847a30ca2362eda22e25290cd055cd127f2a652372881e387400b1038756056827a00b849a107902e07381de73b9ebe129815644988da4578fd20b58009129c02e0739cee1189df612983d679a44a700b8bae11a9e9d103c27a00b840e7ef875678780322389fc61419f65103c75609e815a316802e0e6c0d2126427b09e84990a9c02e00c9a86440851a637427b1aa82a61aa860e186802e112845685a853e1c9826a166827a00b803216c9e6a7c39fde0dc857a0dac0aa52742a7183826a1af836a0a9862600b839a8c4436b0a9836a0e6c39a752436b0a980ba352861a18380320da840e331875611282ae1668c6602a85ba21d97b1103c53a0a9436b0a9a5aa0a9861a02e803286584e10a9c2a618683690a9c2a618397e611585d90a9c60e09ac02e02e9902083c0ba054820e09a840e1ac426b8e88269083c72608380ba054824a00b82a61759d8d083c0aa08380ba09a80aa054802e00c938617482a63efa3a206c808697a848212d9fdd083c20e00c440f00b89bd0fcc9d291a43e32e38ca10a6c4320a6438f19891310e2d2522ce843e10a9c2d0dfccfe)) (q (ReplayFast.packedGroup 6 0x5e80de000a24620a811a0418026014400312680360708c8e0038e963a0807e03788aa0698f0e00082261e98275089c2264938fea2b18b0202a8c7d037c32625c80de42c42274458f222d5812224e8cf1000c8b622a885a00082723568a59000c00a075827602a822629282920de8002828872a8154277002a0b67e6841a7ab42732b18195089c0aa06589b20d2956a2f795b501fc00a01f81a6126815e0038f0e0898f6293887a5089c00a070800e3a08c8e00d849a1788d663d8922e0d8921501fc00a070800e3a5a24600d849a01f802617881aa48b407f002800e3d8849a25581c2069815e3a08c8e00d82ca046a4e227c87b220a876a01f822611a83ce09c8d6681c427358082722f8a62909cd25a1b49529089c11a08941a7070a5e60708d22002800e07080360c9849a2cc8bbe2ee8c1a069827e09c881e04689fe48b8286178427300d81c20038b3230681a62ee822725581e209c8f61069c9563448c8e0c9817e05e81d607181a634090b1069ce9605f8bf23a080de22da2460698d3611d40df0c981f203741a70c9921a08980df00f8559003c1c2126800e4458f22037800a06989763d18b55069c8aa22d81d620a8b563d1813224e80aa49040df9ba800f00281c232280360c9849a2b481a63928ec648d827625d800e22a889e22d828205f81d686d813284b91861ef827a344a1da03780422098ac509ec00a04c86e220a8ac602a8b0204889ad09dd7e64308035069c1c232380360c9849a002805e855838e2bc897600388aa22d817e05e81d6071813204880aa4a282761b88d12069866251b41a748ca5ea2f381a69bb42772f5882a26ba5ea4ae8fea493426b00282de1bd864d070c49a2b481c209a8276002884245681d607181da22f8f7e10d85f65858dce052965a2ac8ef61f983c63c1830633c4277002826a210915a00d8ad235c8ece8dda16639082768b589f695f426b002915a076800a2b4803609a8d723b38e42859a3765e4915a1268dce1d2809a09d817a071a2d6010907248c8ac6927802509dc00a45681d648ba3b2282426b00281c245680361268ad23d88e3e1fc826a076922e37389822b18a3a418821109ac0aa09a4217447821509ac00a3d8a81a45681c6076a5ea37381964b0a33a094cd361528a061c29271070c00a12680362b4a33e4519a4a5f9414b21097ed035c00a57e87120f3403709a8042002814a00e826a1268f6200d915a3a580d66268956228a5ce002896213981f6092a7da49b40d7002814a00d915a3a08e96126827e09a8f6200e896213981f603584b64d794c625180a22caa6f6094877621e40d7002803a00d915a3a5896213981f62448ad22b1a39a035825204680a218aa17500dc00a00e80363928e4239f894500dc00a070849a0768dce09a8f6200e80362b48ece4d08e0e35b8ab208487c233d824a09e8061070c26a3a5889e22a8e823238f6200e803612681d619f81c22b9a4ea95f924e276827642c41c322a8e9600d82a60708ac60a241c300288b622a8e823a5817a05f880228d882640c87b2070885d0a9c8b622a817a05f828a2b1880228d882640ca13a12c877d0a2c00a180a02d0a0c17e95f89da0d1414b00e849a19f805d003c14a003427f002800e206842644e427b13e84f6751842a74a4277002803e07c84dd09ac03a1268aea38f827609e88ca09a85b109ec00a12287c2075817e05e82ae03d867a07ca1b509dd22e002826a126a81a00e8cb60178f5609d8c661f0405f002805d09dc00a3a5885d09cc46644d426b1c18dda38f9ff212688ca9b8800a00d87a216a848a0a2827e49342570028961090c0aa52842174259135083e5ea119a4e507ec812972878a5cd8c19067dc9a1099f95055dfb21099cb9054c00a705842e7ba412f02a94ae52e94a216794bd01bc8da0dd4067002806d018c00a0189c7e0199e7e45681567448126115844a8369f1e04b9b6a077a0ba431819d04bc00a0559d120188066456844a7c780b6113a096115a0da79f9c7e04983ca155a61d019c00a07e806271f81526da805a0559d1202b812e768809e019812606383928618fce2e2a0aa3e9a0ca1f880f107ec00a0549b6a04b9da202780660189c7e0559d1207ea0da0e488d2933a1862d48b8a14ba0de80d927682aa0ca7f982a21cf8bfa2ea835a3458f8a32a8b0d07ec00a0549b6a04b9da2027806271f846286183927c7a0aa2e28e0283241530028151067c0b659c412f0028066067844a04b81fa0778462850900d07ec0660029b6a081806271f82ee0a582ae4e1419f00280660559d120189c7e0499f1e02d819e82e81de6da82963e28f9e3db8fc6980a0da11a83a29c88189067c0620558912078800a0559d120189c7e04982ee9a1a1868328e4e82a406700280666da8153077a0ba0189c7e0559d129a1a186832a0aa02a91d1019c00a0199f7a1128151019c00a019a0ca0fe812e054cce67c7412f2e2806242a849a0e4809e05480b9019c00a229406300281d6) (ReplayFast.packedGroup 6 0x1718252183a73256242534458e3e17d82fd090cde608a870208dc662126422b38f85ea302417b120837d037c5c603740878e8a4e2021417305ca4e21a8417305c822a0b180d205e812e02a80be1c3a4e206c823656593aa0908ca615c80fd090d12e6c342371c38e622848aaa96f910643682366c38e2e12689968ac4237284a5be443917232992fe126422b05c8dc20c8417b1bf81b293d417302a95b69388fd504bc0aa04b95b602aa2ba56e412f02a834a04ba2ba93893b504bc0aa93893b102fc0aa02f957a3c9834a0ce939a9388cf102fcf260d280aa0ce939a33c80be42280aa49090e902fcf260ce80be3798ed603480aa33c817209ba2023d8822a54e817a04b957508ad24211fa7e61a7956606188ea427417b2858ed602a85ee98691e6444a53e5578ad207286ae00040bf02f8f2505cc0aa55b40bf02a929500ac49615380be00a41673d9805d04bc0aa55a8cf24a580aa04ba84a546412f02aa4e255e924217186d63c4847e55940ff03f836aa12a62903fc0aa13b91f602a84ee0e1824205994c21e5a1de0ce945e47790fa476a2a636e85621b38e3a43f9eee08a8a6e2a594ba03f8a1637e8d2e11f863604b416702a84ee47d84ee02a833a938945d01ac53e21d839900fc1c62808c9e05f817a01a8c9e22d817e07581da0718f663d7803e05ca3ba382961620a82c60f88c9e05f88b63d98f5e00f81728ee81da071816608d4173157983e190406b017899605c922d00fc1d62ba8c9e19188b61a1878e00fa1a6269a3ae1af862650d403f25c803e86d81f201a803908dc0d232788b604c922e3d999ae08d82511ccc93624e97751c9d15285580610b1cac602a956e5668922411422b7bb922a0b1822a00e4473467847246b4713706843e7cc45a72c59c3505bc16e40743d70cc820a0f5842108ec5a61c4400b002823905dc00a05d45bf00285bd1c8c00a2be434f002834d145c00a145454700285450adc00a0ad471300292851c0c00a3c546f70028b5d1bcc00a44645e300285e1122c00a122438b0028389031c00a03146ef00290c918dc00a18d468b002868916bc00a16b46eb0029025057c00a05746e70028f1d170c00a17046e3002897513fc00a13f449300284911b6c00a2db46d30028b790c2c00a0c241bf00281bd1afc00a41e458300285811aec00a37346b3002a3d51abc00a3f646ab0028b411a9c00a3dc46970029279159c00a15946930028d3d19fc00a21a40cb00280c919ec00a406425b00282590f3c00a0f346730028819199c00a268465700288fd194c00a8dd464f00292f1190c00a4cb463f0029341189c00a5334623002a881131c00a131461f002a7f9186c00a2704617002a141184c00a859406b0028069183c00a9b745870028585182c00a96846070029899180c00a95d45f7002a59517ac00a92445db0029c15175c00a77745d300298fd173c00a64245cb002986d16ec00a71e45b30029f1916ac00a72145a30029f25165c00a3b14593002990515ec00a824455b002a099155c00a71c45530029d05152c00a80a453f0029b5d14ec00a7db4537002a0a514bc00a7c4452b0028ecd148c00a3b0451f0028ec9143c00a82b450b0029b6d141c00a83345030029c8113ec00a7c844f70029e8113ac00a78044e70029bf1138c00a79c44df0029e6d136c00a45644d30029add130c00a6f444bf002997d12ec00a73444b70029d9112cc00a75e44af0029ab912ac00a6cc44a70029819127c00a6854477002981d118c00a6d64437002a0b5108c00a6d9441b002a0d1103c00a80c440b0029b710f1c00a80f43bf0029e850e9c00a7c5439b0029a910dec00a79d43770029b610d8c00a767435b0029cf10cfc00a7bd43330029b050c5c00a80b42e70029d150b5c00a74342cf0029ce10b0c00a19042a70029cf50a4c00a7ba428b0029f750a0c00a7e0427b0029f5509cc00a6c742470029aa5089c00a715420b0029b3d070c00a80941b70029c89069c00a8314117002a0d5037c00a810409331c806101fc00a024937d00de10210f9c91003dfa21099ca9000c00a00d800235c81c2322800e01f88b69738f3a2fc855e0828d3501fc00a2b480360008d720038ec6126811625d400f00d800235c8f3a003807e037922e00d800235c855e08c8a3e2fc849a09f8f560708e820c98ad25848052212a32a639944a03540df002800e0008f56010849a01f935e00d8d722fc81c23a08c8a48a826aa128a0a2ca8cd600982b501fc0360008d7215780a2126800e09f83260708e8240788a22258bf23d58c8a2b4807e93a81a2052834601485ea0b680d501fc00a126800e07088a262680360008d7215780a23228c8e2fc924a3d580423a08ac628da49e3888246300921e40f85ea035402702a8b760d292ad003c0360008d722fc800207088b6973803635c8c8e322924a003910a06d400f00d81c200088b69738e8235c8ad2384855e0848d35000c1c232380360038e963a081a601f88aa22d817e))) (q (q (ReplayFast.packedGroup 6 0x15041f30e684520918126108844a113833211880b60c1818a3f388fa0f581f101ac0760e6806201a8282108844a11582d206a428310e84d2112833201d853e01c8b8a0e4844e114809e118824612b80b604982ee0c1929a05a41f3114a5f6091407700f8076861829213640cb11580a3140843a13d40778618b920e08c9a0a0830201d803e06a80ca028877289c80be33280de2f7815d032cb920e08c9a01d89660a082fe00f830286183861c5a6c641691a628a805e3a5a24a07c82da263a41a438a2be91880c90b6ca2a259a29248b82da0b7a13a1b2a2fa28243830a0830201d8b921de839200041a30d781e206882c50a0c30201d803e2e48c9e2af8c92280918a32588a21d8877a30d82821db898a0e0a2ca0e1860621582c606889050e0c05e3d9a1be0d3428301d8c9e1de8b920c0803e0a083920c2428301d8c9e1d880be1de88ae2288b923248abe0c0803e0e0a2ca0a043830e083965cd81650e0c6061f9815d0d3cf5e01743032e4a19a228845200f81e101dc03e2e480763f8878222888ae22582820a4c44a19e80fd039c0e603f428302f8606000830a1f98c5e169815d065c29210785d901dc03e2e487c606588a29028806327892e9b18c9a86687ee60da4260bf920230e8672007802201583862a6807613984ea04a830a0ad81d20d386ee02b80ee3e7a1a23f1907e06285ee0c082e901dcc9e866830a057a40a1f18b620f9807613081d2017834e3a580ae1a2851a0e040770ad815e2ea830a32787c61bc841e01d82820e3ce96017407710783e62d8807640490f62fd8dee09e438717284be10785cd065c3862e4819622b805e00f81e20df8452000918a3d98f5e1199b0d0e1cb92065876a0e4433f08282260cf8916103437f2a18a7a2a58ae1065c03e2e4a40a326a19a9098c3a181a4660da8196017403f00f805d0dacade450891e0d8c0aa5654323382805d051c14617e8f5d0bfcea201742f32b485fa14a42d3336850a13ea5f214342ab2dfa199099c36214d897a10640cf099922d00fc03e03f81d60768176861869100fc0fe03381d600f8e12630867a48ba3b2584a64500fc1d60338bd606a80fe00f8f0e9baa6da0378c1a084922e3d8816638f82aa14a8d2e2f18b8242591361b093010aac12217c8a9e2b481ae02a85e66978a0d084ca3a48b40fb046922d033c1d6630821203f803e03e89d63d8816619e8bc20ed8cb203386520c440fb03f80fa0aa89fa03686790aac0fa0848aee00fa4be32c81c68b59f3a1948d79084c0fe3848e0607598c219e80da03ec9e22a2a2d5036caeea1280d900fc1d622e81da00f81761a0907622d92be28a8c9e2798e82694403f07581c603e803e48b40fb22e82aa0b489ca29e80fa08442ab9a6a3b20aa42d303f98220b4a3b234486790b4c0fe60886de19e80f67f28a3a036403f12698228e888de86382aa000803d0aac0fe60899fa99186790a1c33214b87e216c417720a817602f426797a9161097c49a861825e07681d6608882a02f817609981921f5a10e10a9f92113871a83c4193126a18609781d6076882a02f8176608a11610a9f9a113871a0644267126a18609781d6076882a02f817660886e6113871a6e0425f16e872a717420708182f225e958e6669581096c7e202f417b31c8179094c7d2819424302a947906ad04623982421cba4e2010408701080aa09094864a4954e02180de8ae8ede19a86a2496805d021c0aa4a4954e09094860219116010825a56881aa54a85c636c859e3b78196094425b411a69223942430ce9045021d046010808602a82a908dd9f286c422f15988ae40791021aa8432625422b1b78969070c11a02f417b1a3806105cc82a02f412f02a9541037c94202a8fd6250812e12680de0e3806602aa84a037913254ba4e2574869a03f412f02a8da5037c0aa8e88f35021c12e02185ee02f80d202a81723798f66037866a29a8d263b7817a9f5953105ecbde24e80aa1719a5e2a8834a56a847e4ed40df04b81723798f669f5812e05c8de63d980d20378de602a837e306870104bc08602f817204b817aa1286b505ed0462f78a1e03486c6171822e46a909292b849904bc70e021823604b817a070834a3d58aea9388a423ef8f1a0a18dda6d08a8a09941c305c80861b181c105ec0be034817205e822a090825a097893a2b3896604b8f5638f8aea0bf83220b48d0a3298c5a6d08f0a14a87f227489fa3608c6e9bb840d0c8c93a45b871e1fa89d606c831d0bfc0be034817205e822a090825a097812e3d58c1a15e425f2b386c21c2825e0bf96268a48c6d0bfc93a02a873a0d290864e48a321fa425f17196ba455425b090817a02f8172034825a02141c317181c1096cb5602a870e73e923e565a84a4ea8ada1e686b61b1849e097424308d808508ac19604b417b05c812e02f8bde065412f0348e3e02185ee60c812e5cf878608a803a02a8172197870205e825904bce6204b8e3e60c80d202180be37980aa0908bde0df906e) (ReplayFast.packedGroup 6 0x31683fa110904245a8c3e11280fe1bd80661e4406f0058c3e016806a028805602c82ce0498076138930a05d837a88f87d6219845601784f63a5806e0ef8fce2dca47902cc0fe02c8056112867902cc05a107806a03f83de09e40a30748056114846e0ad845e016806a01d930a18180a213885d61f5867a02c80e9028c41e065853a21987c901ee40a0009189016c056139806a03f83de089401701a80760158062016801619f806213681523b990a243487d6218893e032401701d8056018805a136806a4c2807a074814617080be02b87ce1f7812610e859217488762da873e112844e11585d613780a20d483063098bb20628fce3f288fa42880164488fb60ec875e098848636d816a07a8f79054c45217041471f182b242b8fae074895617080ae04980ee2fa8342454407b01d805601a930a01e87c607485c202b84e61368062112845617680a20f280eb6afa61d01ec06a01584e601e805e12483de01d930a07485c202b82a203a8fa2400931216a80b73828c1901ec076015864e01a806201687e2136844a054405b155843a1384057015805a1a980fd016c07a015806a01d805a02d818605181d20478c3e079414701a805601e805a02d81460c8838e059414701d806a015807a01680b606187c64ad84ca0eb81462168c9e9a68e6237998560639b165ed414701e806a015805a02d807606192b61f184ca0eb8146327a69a3988de606381b2289418f15484ba35482e5051c06a015807a01680b64ad8b960d78146483805e04a8f621c186fa013414701d806a015807a01680b606192b62e5835e05186460d38fde0cb8d5e131414701a805601e805a02d8076061862a0eb9ac6051a432072922d061d2b613283ae2e58c1a88b85a699c90ee2169b8a35c818603f81aa2b183a60f48315061c1d215484ba0b982960bb90a502dc07605d81d215482d63808359016c06a016807a01580b606181f201781663a5833e06385b21688dee037418f016891606341f301d806a015828607c818f10380ae0a883d203a8f9e3dba6020e8850615b846a15e418701a807602d812602b805a01e8b96015818602f828607c840e0a883d203a8f9e3db8fc698083aa06385062e988d630c918a2328cd507cc0ae1f883da97d90223ea80ea0a88549061c07602d817601e89560178c9e3a5917502dc0b6061807a01581e2079c1e636aa699079cb960e4802200692b60c983ae00481e688b85a699c847a43b8d7290c805e0728b2e25782ae162828d079cb960e4802200692b60c9801220587fe04789560178c323278e96381847a0bf8fde377a4c216387160c3828d051d2b60c9807a2e58392004835e01d918a3e38f6a2ed82fe4d78a36196a82686040b7061807a2e58c5a0db83fa8668442410916a03f81aa0788067244895602f8066149407b015806a01d806201e8176054828602d87e205140b701a805601d807a01880b605d81520a180b2155853601683da074855215282a203a8f9e3dba602115850d054c152155852e2458535054c1d205482b242b8fae07982d60d683da46341e704980aa2fa415316ea5f2176414703f83d2103407b02d84521138b8a0e4809e00784564ad80560d7806a01d805e051812a6c38e0a0d3863e01e8a66104921e03f81aa3008bbe05482f23338959054c06223185be45489060f48ade0e9412b4838f629b6821502dc062015806a05480fe0f4851501ccbe20374057015844a018806a01c8b8a14580b60fa80fd02dc28a10b85b901cc0561128546116871e18040570eb805611684b61c784b1015e54e01c85322e58392008801e00683ae004806a01d805608986560a782ae082820246540732e58392006845a01d807205d90aa8a0a6468b8985501cc44a11682c22e58392008801e006a54e0c9845e004836e01c8c9e24b8c9a0bf83c2079871501cc0fe06a8912316839e25580be7f280662f9857a342871e45b902a0fb4057112845e01c8b960e48056008801e006a54e132845a0eb801201a807614c81aa03f812a02d8fba082885a07c420b0c9845e327892e32682fe0f0871612581e723782e902dc45e3f980b61f180e62f99fca1998266088412b0f1871e15640b74288fa61d6855215280ae0a780ed01cc12604a82a501ac06a0cc845a118871e082406b01a82721c8830a0e6829212a80b601c83ae12b40731028d1601d853e2dc8b961cf807207984f20a0897a2168162087a40a3fc850a30b883502dc29212a839e0e6806a09c812a0d5830a01d853e1cf807293384ae08281e6135856a0b480b609184660ab859a0bb86264e442d33e190224138b060ec429301a830a1c8829214ca54d0a4c06a0c287223b484ae0e78b9609c807614f839a11d84a60a0885a219a40a0dd81d2327905a32682fe1c5847a953839218b801e01388de663428301d853e102812a01c904a42b8fc207cc2ee05a406b11481e201a81f230fa23e11587926e2844e118850a11482460478046306830606a82422328cae)) (q (ReplayFast.packedGroup 6 0x5f98bde7b3905e045407f01f8a99020c0ee076844e02084fe077871a0054083115845224387aa1ed89ce01e80ee01a87da8b2899a077801602f806a03481aa03f83922f98b9e097861210f87269e4a3fd01ec94e01e407f461874d01ec84201a80ee000a186365406763092b62e28c1a0e48d7202780b9015c452078403300c805601f81a9017c06a01e4033015805e02080b61158032019864e1b48085019c912071806500cc91201790e602d82f2015806a03c8b9e231803246ca482610853216b40b7017805601a800286197960b14083244805e439805602080026308405020c06a0bc807b17e80b6147405f0178c8e01589120b181ba05296168b2845601e406758582c5017c06601a8c8e0df8e4a01580be06a893a855805d019c0660208a8a2a4810a01580be01a8122075817e00581aa0b1834624ea155048c05624498e604880f33f88d8a35240ef1159b99020c06604289120208ae653189922108972004924e03b98e5020c0560b1406703c8126005805624480660b194c621089c627889de276808224041376d280fd049c05624481d60b18ae605b935d03cc0562448a9203c91fe048c0021159b9a0b140f33238c8a042805602f80f20488002105863a07b844a03f80422f99b49048c0f22a48056244806a048a50207f88c23fa82c5048ca9201589126398d4a02981fe06840f329f8a8a01a8912050813607840670c9878d015c066021891201a80fe04880de2f880f20008146115844a25b920e39081264ef882a0fc99e633b90f222d88960ff805608fa78d049c44e075811a04940f386180f247f8e5903cc9122c2832686180122528086005882a18a8aba75280f1051c12203f80660428086244806a0008456112814640c90e619d82f20758cb243c99e5051c066000891201a8b261eb81460668416054811a7524153244882628e9d49051c912019808603f81220378be200081462c4844e112810a1d8a5ca03f80d204a8e69051c7ae113844a11582360b281d6049c12e1934123019812604887ae2008c02371a18600084561334127019894a021806a3908d5614a8126005811a47f806a14a8002113812f011922d049c0f2128878d048c912019810a01a90324398676075844600580021e38d720bc410b0d7836600040f3855892a198812d03bc0d23a28e9608b40eb326879277340b31ea806a20389029028cd22a38b8e9018a3618d40a31148456203406701a81aa0da89120288f7e2038a9211a831a01980de03e8f7e2a48a8e2a087aa2b981e22269855028c1aa06e836901aca662b4806a06a836a8f2807f02f873224c914101ac0a205680b201a807e13681de00580e3113871a13f407f02880b2077801610f806a05680d20388e9a01f9baa1129f4203480fe0f48239038c0a202c81de005843e01a80d22b38ad20388bd62e292b60e4809e06a8d0a45e91123779ac24658b2260581624ea40e302c81d206a80b201a80a2077801610f8ace2b4a4260568a9e29b80fe03880d202fa3fe2f991421caa059038d96a93c912901ac0b203881de01a40e33a880a205680d22b38ad2909860a86686e101ac0a200584323ab8ea202c815a0348ad229b80e21b89afe7aa8c3e11487927b387e202f895293c83124158212385847201a40e302880161098eae3a8815a0348ad239880ea038a5ae24b9fc6652a2ca4ad8de61f183ae1328d5275740eb96b819d038cb9602880161098eae3a880b205680d22b38ad229ba19a1a59fb21f880be93c86220eb83920748ab64208d2a0c4833502cc0a205680d22b480b23a881a6177a5ae00340b3028815a0e2867e11280b29a180fe06a8456032c61610f8e7102cc0a2005843e056867e0e2844a1c4821a03f83d281a40af7259a9a727882a09640a32b38ad202881da075801602b80b290998c2086882a1ca825202f40b3005872a1b640af02881d600581da0348ea262d40a303480a202c80ae06da3a285540af2b491523a880ad02cc0aa02894822b491520348122037922e02b8ea272a81b6077822a26d40af018872a71840a306a8ace02b80a247540af06a8a6e7bb80aa0348ace2b48a9e29982be2b5910642f834a5ec919631d887e22080be20f8649028d22e0349816443917244190be2b48a9e0ce8a2631d887e2208d0a02f883e2f5982e090407702a807500ac5fe00a848d01dc07656e4053484826e8808052038810a1169a3101dc33a3b6834a4eda4e28bd834e265849900ac02a10483b901bc66e48b406b03481aa0378f62048805e15f85f215082422a98a161c68dae374406706a80d204881ad016df3a48b4057005829a437403f005872a145401700f80a207880b20158066016806a02882ce04980ae01d84e24c280160578e021f885d611683ce0c1818a3f38fa61ba80f1005c05a01a80a201580b20b3806604980ae00580764c2832a0ad848a0a8806e3e78f8a03b861e1f19fc901bc0ae3db8fc6499818a175830611683cd019c05602c801601b81aa) (ReplayFast.packedGroup 6 0x280020018012006800e03b401b7e6a11610a8435004c1da001800e02f800200280320e281de00580b6291400f000800a00c8006003838a1ae81d68618829003c00600081da00281de0058a4613681aa03fa1862f880de0219175001c002002803200181da077803d001c38a63086b9000c00a00c80060008c8e00491fe005801a0c9801e255802263083ae861839218aa826034800e3a5802648b804a2ae402706ca3be07240230078006255800a0008c8e18c8391007c01e06a80be00684ca002800600091fe005885a03f83ae8618be609784260bd80d27e49b267569fb203990a63a59fad007c00a001800247f8f6a0eb8c1a90c8035006c00a001800247f801632d801200ca50235292b600680be017888e84ba6ce3ff401b002800600092b692e895618c4007001801a4ad8d4a47f806a9b1892e2e592021ac801e811a4f292e86320058cb60748059007c006006806a9b1892e2e5920235291fe4ad8012009800a010803200780bd006c06a00180129b1892e2e5920200991fe002804200c802e029801a02fa22a007c95a017401b001802e06a809e0298022007801a2e5801201aa6c624b920200991fe005800a0348046014a6c624b920201a859606a8c9a0c98716902905a0ab895e015a69a381a4c2013a84a00a998d013c04e09a828d015c0fe45d80de3d88be23e5824e160405303f8e9635c8cb201c8155011c00647f802e029806a02780129b1892e2e59202009882a9a698566c5922e06c81e100be56e0014027025a5020c989b9001c03200981da00281d60118e8224b806a00180fe00b80ea04f8a8a29f8c8226e809a20a8c229a68e1201f80da3ff402700c804200281aa0118e963a0a6c624b806a181827e25681de005802628e805201588ca1b7a3b2035878e0c9910a5848dde1e491861c5405703f80de3488be2057405309a820e014a23208c8cb5009c00a06a804248b9d4aa1285e202a88ca26a83ce11a80260ad4047002803203486e2076813100bc1aa03f80be88a8be6031815d002c05600b806e03f81aa002844e11280320208a5601e8be601180fa02f408300b80d201b80fe06a800a30f8c5a113844a0d980322f58b7e342924a45b902a01f8006011922e046810e04091820b880820dc90e225a8e963ce924628240830fd871e7a3407f01f9de60f49e5501fc3de0f29efd015c02e01b80fe06a800a30f844e112836600c80de2f8807a1e48c1a34887ae01f805622d92720848825015c07e00b805501fc03211280fe01b802e06a80de2f8807a306800a113811a04b407b01981d6295402f113800a01181de01b80fe30f845211284560d9806a034802e39a87920478c1a3a08e962238e1248b961203d866e8ec89ee144807e37790e101bc00a115a5ae47f8b960eb883a16d80370728ffd002c082002a5aa0768445002c082113844a115803206a80fe002803603280c100dc36601a8b8a0e4801e17e851e01e8529002c0820048452113844a1158042077801601a80d200286221478036579852214c8e4a16682b9002e18601a800a3d8808614a865217e84020c6801e25683922e2a4f201b408735ca565002c06a38f8f963c2852a15d89d227e89f22e7800a0c78eee0e485b6053a335020c44a00c808219f81de06f80fd020c06a04e85fa147852a075844e112836600c81da03f8a562e0807b3828129017c01601780ae1099b21010c042020405f03c8435010c0fe010801e01e803207581da025808611280a20178a55021c04202581da03f81aa01e80321ae892e02ca22a02f8be6031408303f81aa01e8082021892e02ca22a06a80fe02080863168032034807a02c80be2f98d0a45e911206e8042398815e09787da022809e2e58016326a40a05584269e88e967e49b267569b167eb87de03982fa081a5424ea40b306e895202c408700c838a25480be2f980b9020c0fe06e81aa010801e01e8032115844a9c180be2f9805e020819296b808a005843e7cda0760f49b9d020c07a010801e06e84569c1805e06a80fe02f8be6112803201981de6d2405f17e806a16987920178529019c08610d404301e8042020806503cdc9e1099f99019c0be00c81aa03f8be6019892e88a80c695b815d031c1da6088275019c03202e815a07686ba019825d02ec0320e284da07780662918015020c04201e803206e895225f80b20608389010c07a2b9803201a844e0208a822a3885200289ba010852a21c867e254806a26e852a02f81aa01780fe21c8be61934043114845601080ba03180ef02f80b702d81a9031c95224240bb01e8456112845296b82aa010890a0778135010c07a8668b922d480820aaa6d696b806a2b98a8e2a089ba113800a3148452115844a00c89f21ee88ee1ea8f0a18680be01081f66f580ba10d8be603140bb00c808602dcbe603f40877ab84327274083114844e11284560d9807a2b9806a03b890e07689ce27c89da1ee87aa02f808296ba6d68668b7e01f8e3e3a0804238580de))))) (q (q (ReplayFast.packedGroup 3 0x18076015805a3d78e063829ff69c7803a1dd801628281c2092405b03480521b84057001807647f800900fc49a00f800201d8053075800900fc00201d88c68618052161803e002401f06a8b92861804a015401b006801e05c403b095855e00e40570ad815e33a8605014c1aa00180761e38091008c9d627d802100fc08e07e401700f8015013caaa414404b0008ca1011c00246240430008c9500fc00226540370008c9d00cc002280402f0008abd00ac0021914027000930d008c82202f401f1da80bd006c11202f40131d980bd003c10602f400b1a38015001c49a000c032) (ReplayFast.packedGroup 2 0x126800e861800201d81aa31c80fe00181ce009801200684da0388061006c046007400f03f81aa1268006231803200581ce47f8026006800e00881c20334027034800201d8be60138066057892611596160d84017000800a01d4007126803e0098b7e00b8d620108c369b6804a00a8032)) (q (ReplayFast.packedGroup 1 0x49a000807600181aa00d8179001c49a00181de0054007126800201d8052126800201d800a) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3488:=zb 17 0 (by decide)
  intro h16 h32 h72 h78 h87 h88 h92 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u86 := (R u88 (R u87 (R u72 (zu 23 1 [22,21,7] (by decide)) 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 (zu 23 1 [22,19,7] (by decide)) 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 (zu 23 1 [22,31,7] (by decide)) 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 (zu 23 1 [22,7,55] (by decide)) 72) 87) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30335 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 1 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1065 u23 23),(zp true [11,25,59] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1873,(zp false [3,17] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2662,(zp false [5,17,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z172 72),(zb 47 0 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R u72 Z172 72)⟩,⟨Z1321,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2044,(zp false [17,29] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R Z2864 u24 24),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z455,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z455,Z455⟩,⟨Z1484,(zp true [14,26,59] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨Z2242,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2242,Z2242⟩,⟨Z3078,(zp false [17,20,29] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z724,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z724,Z724⟩,⟨(R u87 Z1615 87),(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3261,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 21 1 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨(R Z1117 u24 24),(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨bk109.1.1.2.1.1,(zp false [3,63] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [5,20,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1352,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R Z2073 u8 8),(zp false [17,63] [40] 1 0 (by decide)),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2962,(zp false [9,17,51] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,(zp true [14,41,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R Z2294 u112 112),(zp false [29,63] [46] 0 1 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z790 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u32 Z3280 32),(zp false [18,53,63] [] 0 0 (by decide)),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 31 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z1255,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1255,Z1255⟩,⟨Z1967,(zp false [5,51] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2757,(zp false [5,29,54] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 57 1 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1385,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨Z2177,(zp false [20,30] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2989,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2989,Z2989⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1531 32),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.1.2.1.2.2.2,(zp false [57,63] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3186,(zp false [17,29,54] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨Z907,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1778,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3324,(zp false [20,29,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 0 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1305,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1305,Z1305⟩,⟨Z1991,(zp false [9,30] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R Z2813 u23 23),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(zb 61 2 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u32 Z1419 32),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u120 120),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2225 43),(zp false [24,33] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1572,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u86 86) u120 120),Z1572,Z1572⟩,⟨bk45.2.1.2.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3206,(zp false [17,51,53] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨(R Z986 u84 84),(zp true [11,14,41] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3380,(zp false [20,54,63] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 5 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u87 Z1083 87),(zp true [11,26,59] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [5,17,63] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),(zb 47 4 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),(R u72 Z180 72)⟩,⟨Z1325,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2049,(zp false [17,30] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨bk49.2.2.2.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z478,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1495,(zp true [14,28,59] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3095,(zp false [17,20,53] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R Z772 u80 80),(zp true [35,62] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1621 u96 96),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3265,(zp false [18,29,33] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 25 0 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,18] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,24,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1356 u92 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u72 Z2082 72),(zp false [18,29] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2972,(zp false [9,18,51] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1517,Z1517⟩,⟨bk45.1.2.1.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1742,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨Z2522,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,⟨(R u32 Z3284 32),(zp false [20,24,63] [] 0 0 (by decide)),(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 31 5 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1278,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1973,(zp false [5,57] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R Z2781 u120 120),(zp false [5,30,63] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(zb 59 0 (by decide)),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1400,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨Z2201,(zp false [20,39] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2993,(zp false [9,29,30] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z565,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z565,Z565⟩,⟨(R u32 Z1535 32),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk109.1.2.1.1.2,(zp false [3,5,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3193,(zp false [17,30,51] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1782,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3333,(zp false [20,33,51] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 39 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1309,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1309,Z1309⟩,⟨Z1995,(zp false [9,54] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u87 Z2833 87),(zp false [6,9,29] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(zb 62 0 (by decide)),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u32 Z1424 32),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨bk107.2.1.1.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u32 Z1578 32),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u86 86) u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.1.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3210,(zp false [17,53,54] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨Z997,(zp true [11,14,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1849,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u112 112) u120 120),Z1849,Z1849⟩,⟨Z2626,(zp false [5,9,29] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3388,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1102,(zp true [11,35,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1884,(zp false [3,30] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2681,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z194,(zb 48 2 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z194⟩,⟨Z1338,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨Z2054,(zp false [17,51] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z485,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),Z485,Z485⟩,⟨Z1500,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1500,Z1500⟩,⟨bk43.2.1.1.2.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z776,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z776,Z776⟩,⟨(R u32 Z1632 32),(zp true [26,35,37] [] 0 0 (by decide)),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u32 Z3271 32),(zp false [18,29,54] [] 0 0 (by decide)),(R u32 Z3271 32),(R u32 Z3271 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 1 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1955,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2738,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2738,Z2738⟩⟩,⟨⟨Z267,(zb 54 5 (by decide)),Z267,Z267⟩,⟨Z1360,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [18,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2978,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2978,Z2978⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u32 Z1521 32),(zp true [14,59,61] [] 0 0 (by decide)),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk109.1.2.2.2.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3158,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1768,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 2 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1287,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1287,Z1287⟩,⟨Z1981,(zp false [6,17] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R (R Z2786 u86 86) u120 120),(zp false [5,39,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z330 72),(zb 59 3 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1409 u92 92),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,(zp false [20,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2997,(zp false [9,29,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1544,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1544,Z1544⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,5,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3198,(zp false [17,33,51] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨(R Z957 u23 23),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u112 112) u120 120),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3352,(zp false [20,39,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,(zb 41 4 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z141⟩,⟨Z1313,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1313,Z1313⟩,⟨Z2018,(zp false [17,18] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2843,(zp false [6,17,29] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(zb 62 3 (by decide)),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u32 Z1430 32),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u84 84) u120 120),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨bk107.1.2.2.1.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3047,(zp false [17,18,30] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1585,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u112 112),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3234,(zp false [17,54,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1004,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1004,Z1004⟩,⟨Z1853,(R (zp true [55,59,61] [] 0 0 (by decide)) u120 120),Z1853,Z1853⟩,⟨Z2646,(zp false [5,17,18] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3413,(zp false [24,29,30] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z1112,(zp true [11,37,61] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1888,(zp false [3,39] [46] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 4 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1342,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨Z2061,(zp false [17,54] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2947,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2947,Z2947⟩⟩,⟨⟨Z499,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z499,Z499⟩,⟨Z1506,(zp true [14,37,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.1.2.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3276,(zp false [18,39,53] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 2 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨(R u87 Z1189 87),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1961,(zp false [5,30] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨Z2749,(zp false [5,29,33] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z272,(zb 55 3 (by decide)),Z272,Z272⟩,⟨Z1368,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1368,Z1368⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2985,(zp false [9,24,57] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,55] [32] 0 1 (by decide)) u78 78) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1526,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1526,Z1526⟩,⟨bk109.2.1.1.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3181,(zp false [17,29,33] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z894,(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),Z894,Z894⟩,⟨Z1772,(zp true [35,37,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3319,(zp false [20,29,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1299,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Z1299,Z1299⟩,⟨Z1987,(zp false [9,18] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R Z2809 u23 23),(zp false [5,51,54] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(m.conC 1 (by decide)),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u32 Z1414 32),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112) u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,33,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [21,47] [32] 0 1 (by decide)) u86 86) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk45.2.1.2.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3202,(zp false [17,39,53] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3372,(zp false [20,51,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 42 4 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1317,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2025,(zp false [17,24] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2851,(zp false [6,18,29] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1467,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3073,(zp false [17,18,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z683 16),(zp true [28,61] [16] 1 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1611,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u86 86) u120 120),Z1611,Z1611⟩,⟨(R u16 Z2455 16),(zp false [3,17,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3241,(zp false [18,24,51] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u86 86) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1862,(zp false [3,5] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2651,(zp false [5,17,29] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3420,(zp false [24,30,51] [] 0 0 (by decide)),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 2 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1067,(zp true [11,26,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1875,(zp false [3,18] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2668,(zp false [5,17,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R u72 Z174 72),(zb 47 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),(R u72 Z174 72)⟩,⟨Z1322,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1322,Z1322⟩,⟨Z2046,(zp false [17,29] [46] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2865 u24 24),(zp false [6,29,33] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z459,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),Z459,Z459⟩,⟨Z1489,(zp true [14,26,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3083,(zp false [17,20,30] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u87 Z1616 87),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3262,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 24 0 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨(R Z1119 u24 24),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨bk109.1.1.2.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1353,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R Z2074 u8 8),(zp false [17,63] [46] 0 1 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2965,(zp false [9,17,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1514,(zp true [14,41,61] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk45.1.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [17,24,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(zp true [41,62] [32] 0 1 (by decide)),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3281,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3281,Z3281⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 31 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1270,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u78 78) u120 120),Z1270,Z1270⟩,⟨Z1969,(zp false [5,53] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2759,(zp false [5,29,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z300,(zb 57 3 (by decide)),Z300,Z300⟩,⟨Z1397,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1397,Z1397⟩,⟨Z2178,(zp false [20,30] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2990,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2990,Z2990⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1532 32),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u84 84) u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.1.2.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3188,(zp false [17,29,57] [] 0 0 (by decide)),Z3188,Z3188⟩⟩,⟨⟨Z929,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z929,Z929⟩,⟨Z1779,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3325,(zp false [20,29,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1306,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86),Z1306,Z1306⟩,⟨Z1992,(zp false [9,33] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R u87 Z2828 87),(zp false [5,53,63] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(zb 61 3 (by decide)),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u32 Z1420 32),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u120 120),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨bk107.1.2.2.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z618,(R (zp true [25,55] [32] 0 1 (by decide)) u120 120),Z618,Z618⟩,⟨(R u32 Z1573 32),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk45.2.2.1.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3207,(zp false [17,51,54] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z991,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z991,Z991⟩,⟨Z1837,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3382,(zp false [20,57,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z1093 u86 86),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1880,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1880,Z1880⟩,⟨(R Z2678 u84 84),(zp false [5,18,29] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z182,(m.conC 10 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z182⟩,⟨Z1326,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2050,(zp false [17,33] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨bk49.2.2.2.1.1,(zp false [6,29,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z480,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z480,Z480⟩,⟨Z1496,(zp true [14,28,62] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk43.2.1.2.2.2.2,(zp false [29,30] [40] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3099,(zp false [17,20,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R Z773 u80 80),(zp true [37,38] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1626 32),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3267,(zp false [18,29,39] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,(zb 25 1 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z35⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1939,(zp false [5,20] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2731,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z244,(zb 54 2 (by decide)),Z244,Z244⟩,⟨(R Z1357 u92 92),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u72 Z2088 72),(zp false [18,29] [46] 0 1 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2973,(zp false [9,20,29] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1518,Z1518⟩,⟨bk45.2.1.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1754,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3291,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 11 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1281,(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84) u86 86),Z1281,Z1281⟩,⟨Z1975,(zp false [5,63] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [5,33,39] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(zb 59 1 (by decide)),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1401,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1401,Z1401⟩,⟨Z2202,(zp false [20,51] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2994,(zp false [9,29,33] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [14,55] [16] 1 0 (by decide)) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1536,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1536,Z1536⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,33] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3195,(zp false [17,30,53] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3337,(zp false [20,33,63] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 39 5 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1310,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),Z1310,Z1310⟩,⟨Z1996,(zp false [9,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2834 u120 120),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(m.conC 6 (by decide)),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u32 Z1425 32),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨bk107.1.2.2.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1579 32),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3211,(zp false [17,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z998,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z998,Z998⟩,⟨Z1850,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨Z2628,(zp false [5,9,33] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3390,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 5 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Z1103,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z1885,(zp false [3,33] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 5 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1339,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2055,(zp false [17,51] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z488,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),Z488,Z488⟩,⟨Z1501,(zp true [14,35,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.2.1.1.1,(zp false [29,39] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3103 u92 92),(zp false [17,24,29] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp true [26,35,61] [] 0 0 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3272,(zp false [18,29,57] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1956,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2746,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R Z268 u8 8),(zb 55 0 (by decide)),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1361,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2979,(zp false [9,24,29] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1522 32),(R (R (zp true [19,21,37] [] 0 0 (by decide)) u84 84) u86 86),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk109.1.2.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3176,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1769,(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk49.1.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 3 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1292,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1292,Z1292⟩,⟨Z1982,(zp false [6,20] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2787,(zp false [5,39,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z331 72),(zb 59 4 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1410 u92 92),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(zp false [20,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2998,(zp false [9,29,57] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z593,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),Z593,Z593⟩,⟨Z1552,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1552,Z1552⟩,⟨bk45.2.2.1.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3199,(zp false [17,33,53] [] 0 0 (by decide)),Z3199,Z3199⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2575,(zp false [3,51,63] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3353,(zp false [20,51,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,(zb 42 0 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z161⟩,⟨Z1314,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u86 86),Z1314,Z1314⟩,⟨Z2020,(zp false [17,20] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2845,(zp false [6,17,51] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u32 Z1431 32),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3052,(zp false [17,18,39] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1591,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u112 112),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3235,(zp false [17,57,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1005,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z1856,(R (zp true [55,59,62] [] 0 0 (by decide)) u120 120),Z1856,Z1856⟩,⟨Z2647,(zp false [5,17,20] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3415,(zp false [24,29,53] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z1113,(zp true [11,38,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1889,(zp false [3,51] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 51 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1343,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨Z2063,(zp false [17,54] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2949,(zp false [9,17,29] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z500,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z500,Z500⟩,⟨Z1507,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,24,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 (R u16 Z1644 16) 32),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨bk113.1.2.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u32 Z3277 32),(zp false [18,51,53] [] 0 0 (by decide)),(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 0 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1193 87),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1962,(zp false [5,30] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨Z2750,(zp false [5,29,39] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z273 u8 8),(m.conC 9 (by decide)),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1369,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1369,Z1369⟩,⟨Z2155,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z2986,(zp false [9,24,63] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1528,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1528,Z1528⟩,⟨bk109.2.1.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3182,(zp false [17,29,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z904,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),Z904,Z904⟩,⟨Z1774,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3320,(zp false [20,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 2 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1301,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84) u120 120),Z1301,Z1301⟩,⟨Z1988,(zp false [9,20] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R Z2810 u23 23),(zp false [5,51,57] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z335 72),(zb 61 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1416,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1416,Z1416⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.1.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u86 86) u120 120),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3203,(zp false [17,39,54] [] 0 0 (by decide)),Z3203,Z3203⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u112 112) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3373,(zp false [20,53,54] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z165,(zb 44 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z165⟩,⟨Z1318,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨Z2034,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2034,Z2034⟩,⟨Z2852,(zp false [6,20,29] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1468,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3074,(zp false [17,18,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z685 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u87 Z1612 87),(zp true [25,26,37] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2456,(zp false [3,17,54] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3246,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z1015 u24 24),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u86 86) u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1863,(zp false [3,5] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2652,(zp false [5,17,30] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3452,(zp false [24,30,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 3 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z1068 u23 23),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1876,(zp false [3,20] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2675 u120 120),(zp false [5,17,54] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z176,(zb 47 2 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z176⟩,⟨Z1323,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u78 78) u120 120),Z1323,Z1323⟩,⟨Z2047,(zp false [17,29] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R Z2866 u24 24),(zp false [6,29,39] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z466,(zp true [11,61] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1493,(zp true [14,28,41] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3089,(zp false [17,20,39] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z750,(zp true [35,59] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1617,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1617,Z1617⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3263,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 2 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨bk109.1.1.2.1.2,(zp false [5,17] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1354 u92 92),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2076,(zp false [18,20] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2968,(zp false [9,17,57] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1515,Z1515⟩,⟨bk45.2.1.1.1.1,(zp false [30,63] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R (zp true [47,55] [16] 1 0 (by decide)) u112 112) u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,35,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u32 Z3282 32),(zp false [20,24,53] [] 0 0 (by decide)),(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 3 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z1275,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z1970,(zp false [5,53] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2768,(zp false [5,29,63] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(zb 57 4 (by decide)),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1398,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u120 120),Z1398,Z1398⟩,⟨Z2196,(zp false [20,33] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z2991,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u32 Z1533 32),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3189,(zp false [17,29,63] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1780,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3326,(zp false [20,30,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 3 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1307,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1307,Z1307⟩,⟨Z1993,(zp false [9,51] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R u87 Z2831 87),(zp false [5,54,63] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z383 72),(zb 61 4 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1422,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u120 120),Z1422,Z1422⟩,⟨bk107.1.2.2.2.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [25,62] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u32 Z1575 32),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u112 112),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk109.2.1.2.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3208,(zp false [17,51,57] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨Z992,(zp true [11,14,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1840,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u120 120),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3384,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 1 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1100,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z1100,Z1100⟩,⟨Z1882,(zp false [3,29] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2679 u84 84) u120 120),(zp false [5,18,39] [] 0 0 (by decide)),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),(zb 48 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u72 Z185 72)⟩,⟨Z1327,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2051,(zp false [17,39] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z483,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z483,Z483⟩,⟨Z1497,(zp true [14,35,38] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3100 u92 92),(zp false [17,20,57] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [37,41] [16] 1 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp true [26,28,59] [] 0 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u32 Z3268 32),(zp false [18,29,51] [] 0 0 (by decide)),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 25 4 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (zp true [11,55,61] [] 0 0 (by decide)) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1943,(zp false [5,20] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2734,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z247,(m.conC 3 (by decide)),Z247,Z247⟩,⟨Z1358,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1358,Z1358⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [18,39] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,(zp false [9,20,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z512,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z512,Z512⟩,⟨Z1519,(R (zp true [14,55,59] [] 0 0 (by decide)) u120 120),Z1519,Z1519⟩,⟨(R u45 Z2312 45),(zp false [33,57] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1755,(zp true [28,41,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R (R Z3313 u96 96) u112 112),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 0 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1284,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1284,Z1284⟩,⟨Z1976,(zp false [5,63] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [5,33,63] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),(zb 59 2 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,(zp false [20,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2995,(zp false [9,29,39] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1538,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112) u120 120),Z1538,Z1538⟩,⟨(R u109 Z2328 109),(zp false [3,5,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,(zp false [17,30,57] [] 0 0 (by decide)),Z3196,Z3196⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3341,(zp false [20,39,51] [] 0 0 (by decide)),Z3341,Z3341⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1311,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86) u112 112),Z1311,Z1311⟩,⟨Z2006,(zp false [9,63] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2841,(zp false [6,17,24] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(zb 62 1 (by decide)),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u32 Z1426 32),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1582 32),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u86 86) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3220,(zp false [17,53,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z999,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨Z1851,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1851,Z1851⟩,⟨Z2639,(zp false [5,9,57] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3403,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 19 2 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z1104,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1104,Z1104⟩,⟨Z1886,(zp false [3,39] [40] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 0 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1340,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u78 78) u120 120),Z1340,Z1340⟩,⟨Z2057,(zp false [17,53] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2942,(zp false [9,17,20] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z489,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1503,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3104 u92 92),(zp false [17,24,30] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(zp true [37,62] [32] 0 1 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 (R u16 Z1637 16) 32),(zp true [26,37,61] [] 0 0 (by decide)),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u32 Z3273 32),(zp false [18,29,63] [] 0 0 (by decide)),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 28 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1959,(zp false [5,29] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2747,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2747,Z2747⟩⟩,⟨⟨(R Z269 u8 8),(zb 55 1 (by decide)),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1362,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2983,(zp false [9,24,51] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1523 32),(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u86 86) u112 112),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.2.1.1.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3179,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [55,59] [32] 0 1 (by decide)) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1770,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3317,(zp false [20,29,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,(zb 33 4 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z87⟩,⟨Z1293,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1293,Z1293⟩,⟨Z1985,(zp false [6,29] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2790,(zp false [5,39,63] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(zb 59 5 (by decide)),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R Z1411 u92 92),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,57] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2999,(zp false [9,29,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z606,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z606,Z606⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u120 120),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3200,(zp false [17,33,63] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨(R Z959 u23 23),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [37,55,61] [] 0 0 (by decide)) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3357,(zp false [20,51,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 42 1 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1315,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1315,Z1315⟩,⟨Z2021,(zp false [17,20] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2846,(zp false [6,17,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z429,(zb 62 5 (by decide)),Z429,Z429⟩,⟨(R u32 Z1432 32),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u86 86) u112 112),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3065,(zp false [17,18,51] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1609 87),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u86 86) u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3236,(zp false [18,20,29] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1009,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1009,Z1009⟩,⟨Z1858,(R (zp true [55,61,62] [] 0 0 (by decide)) u120 120),Z1858,Z1858⟩,⟨Z2648,(zp false [5,17,24] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3417,(zp false [24,29,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 2 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z1114,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1114,Z1114⟩,⟨Z1890,(zp false [3,53] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1350,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨Z2066,(zp false [17,57] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2958,(zp false [9,17,33] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z501,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1509,(R (zp true [14,38,55] [] 0 0 (by decide)) u120 120),Z1509,Z1509⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,24,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (zp true [41,55] [16] 1 0 (by decide)) u120 120),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R Z1647 u24 24) 32),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u32 (R Z1647 u24 24) 32),(R u32 (R Z1647 u24 24) 32)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3278,(zp false [18,51,54] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 5 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1200 87),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1964,(zp false [5,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2754,(zp false [5,29,51] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),(zb 55 4 (by decide)),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1371,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨Z2175,(zp false [20,29] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2987,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1529,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1529,Z1529⟩,⟨bk109.2.1.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3184,(zp false [17,29,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z905,(zp true [59,61] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1775,(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3321,(zp false [20,29,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 37 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1302,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1302,Z1302⟩,⟨Z1989,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1989,Z1989⟩,⟨(R Z2811 u23 23),(zp false [5,51,63] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(zb 61 1 (by decide)),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1417,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1417,Z1417⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1570 u78 78) u86 86),(R (zp true [21,25,59] [] 0 0 (by decide)) u86 86),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3204,(zp false [17,39,57] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [38,55,62] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3375,(zp false [20,53,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 44 4 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1319,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨Z2041,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2854,(zp false [6,20,53] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1471,(zp true [14,26,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3075,(zp false [17,20,24] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z688,(zp true [35,38] [32] 0 1 (by decide)),Z688,Z688⟩,⟨(R u87 Z1613 87),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3258,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1042,(zp true [11,25,26] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1866,(zp false [3,9] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2653,(zp false [5,17,33] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3460,(zp false [24,30,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 4 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u87 Z1082 87),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1877,(zp false [3,24] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u120 120),(zp false [5,17,57] [] 0 0 (by decide)),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),(zb 47 3 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u72 Z178 72)⟩,⟨Z1324,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2048,(zp false [17,30] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2893,(zp false [6,29,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z475,(zp true [11,62] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1494,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1494,Z1494⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3090,(zp false [17,20,51] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z762,(zp true [35,61] [32] 0 1 (by decide)),Z762,Z762⟩,⟨(R u87 Z1618 87),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(zp false [3,18,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3264,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 4 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1355 u92 92),(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u72 Z2079 72),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2970,(zp false [9,17,63] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z509,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z509,Z509⟩,⟨Z1516,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1516,Z1516⟩,⟨bk45.1.2.2.1.2.2,(zp false [33,39] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [47,55] [32] 0 1 (by decide)) u112 112) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1731,(zp true [28,37,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3283 32),(zp false [20,24,57] [] 0 0 (by decide)),(R u32 Z3283 32),(R u32 Z3283 32)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 4 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1276,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1972,(zp false [5,54] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2777,(zp false [5,30,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(m.conC 2 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1399,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨Z2199,(zp false [20,39] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2992,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z559,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z559,Z559⟩,⟨(R u32 Z1534 32),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk109.1.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3191,(zp false [17,30,39] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1781,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3328,(zp false [20,33,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 4 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1308,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1308,Z1308⟩,⟨Z1994,(zp false [9,53] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R u87 Z2832 87),(zp false [5,57,63] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(zb 61 5 (by decide)),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1423,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [26,35] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u32 Z1576 32),(R (R (zp true [21,28,55] [] 0 0 (by decide)) u86 86) u120 120),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3209,(zp false [17,51,63] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨Z993,(zp true [11,14,61] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1841,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u120 120),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3385,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 2 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1101,(zp true [11,28,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1883,(zp false [3,29] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨(R (R Z2680 u84 84) u120 120),(zp false [5,20,24] [] 0 0 (by decide)),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),(zb 48 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1330,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨Z2052,(zp false [17,39] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z484,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z484,Z484⟩,⟨Z1498,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1498,Z1498⟩,⟨bk43.2.1.1.2.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3101 u92 92),(zp false [17,20,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [37,41] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),(zp true [26,28,62] [] 0 0 (by decide)),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3269,(zp false [18,29,53] [] 0 0 (by decide)),Z3269,Z3269⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 0 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1949,(zp false [5,24] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2737,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2737,Z2737⟩⟩,⟨⟨Z257,(zb 54 4 (by decide)),Z257,Z257⟩,⟨(R Z1359 u92 92),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2976,(zp false [9,20,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u32 Z1520 32),(R (zp true [14,55,61] [] 0 0 (by decide)) u120 120),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk109.1.2.2.2.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1756,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 1 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1286,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1286,Z1286⟩,⟨Z1979,(zp false [6,17] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨(R (R Z2784 u86 86) u120 120),(zp false [5,39,51] [] 0 0 (by decide)),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(m.conC 8 (by decide)),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R Z1408 u92 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,(zp false [20,53] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2996,(zp false [9,29,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z579,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z579,Z579⟩,⟨Z1539,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1539,Z1539⟩,⟨Z2329,(zp false [3,5,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3197,(zp false [17,30,63] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨Z936,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3351,(zp false [20,39,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,(zb 41 2 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z139⟩,⟨Z1312,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u78 78) u86 86) u120 120),Z1312,Z1312⟩,⟨Z2017,(zp false [9,63] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2842,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(zb 62 2 (by decide)),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1428,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1428,Z1428⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1584,(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u86 86) u112 112) u120 120),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3232,(zp false [17,54,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1003,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1003,Z1003⟩,⟨Z1852,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1852,Z1852⟩,⟨Z2645,(zp false [5,9,63] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3412,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 19 3 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z1105,(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),Z1105,Z1105⟩,⟨Z1887,(zp false [3,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1341,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨Z2060,(zp false [17,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2946,(zp false [9,17,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z495,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z495,Z495⟩,⟨Z1504,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1504,Z1504⟩,⟨bk107.2.1.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3105,(zp false [17,24,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1638 32),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u32 Z3274 32),(zp false [18,39,51] [] 0 0 (by decide)),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1960,(zp false [5,29] [46] 0 1 (by decide)),Z1960,Z1960⟩,⟨Z2748,(zp false [5,29,30] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),(zb 55 2 (by decide)),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1365,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u78 78) u120 120),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2984,(zp false [9,24,53] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,55] [16] 1 0 (by decide)) u78 78) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1525,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1525,Z1525⟩,⟨bk109.1.2.2.1.2,(zp false [51,53] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3180,(zp false [17,29,30] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z883,(R (zp true [55,61] [16] 1 0 (by decide)) u120 120),Z883,Z883⟩,⟨Z1771,(zp true [28,59,61] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3318,(zp false [20,29,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 5 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1296,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1296,Z1296⟩,⟨Z1986,(zp false [9,17] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2795,(zp false [5,51,53] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z333 72),(m.conC 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1412,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.1.1.1,(zp false [20,63] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,30,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [21,47] [16] 1 0 (by decide)) u86 86) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1567 u86 86) u96 96),(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3201,(zp false [17,39,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨Z960,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u78 78) u120 120),Z960,Z960⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [37,55,62] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3359,(zp false [20,51,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 42 2 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R Z163 u8 8)⟩,⟨Z1316,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2023,(zp false [17,24] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2848,(zp false [6,17,63] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1466,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u86 86) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3067,(zp false [17,18,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1610,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u86 86) u120 120),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3238,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3238,Z3238⟩⟩,⟨⟨(R Z1011 u24 24),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1861,(zp true [59,61,62] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨Z2650,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2650,Z2650⟩,⟨Z3418,(zp false [24,29,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 4 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z1115,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1115,Z1115⟩,⟨bk45.1.1.2.2.1,(zp false [3,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 53 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1351,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R Z2072 u8 8),(zp false [17,57] [46] 0 1 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2959,(zp false [9,17,39] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z505,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z505,Z505⟩,⟨Z1510,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1510,Z1510⟩,⟨bk107.2.2.1.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u32 Z3279 32),(zp false [18,51,57] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 31 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z1254,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z1966,(zp false [5,39] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨Z2755,(zp false [5,29,53] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R u72 Z286 72),(zb 57 0 (by decide)),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1383,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨Z2176,(zp false [20,29] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2988,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1530 32),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.2.1.1.1.2,(zp false [53,63] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3185,(zp false [17,29,53] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨Z906,(zp true [61,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1777,(zp true [35,37,59] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.1.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3322,(zp false [20,29,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1304,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1304,Z1304⟩,⟨Z1990,(zp false [9,29] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2812 u23 23),(zp false [5,53,54] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z341,(m.conC 7 (by decide)),Z341,Z341⟩,⟨(R u32 Z1418 32),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨bk43.2.1.1.2.1.2,(zp false [24,29] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [25,26] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u86 86) u112 112),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3205,(zp false [17,39,63] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨Z982,(zp true [11,14,28] [] 0 0 (by decide)),Z982,Z982⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u112 112) u120 120),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3378,(zp false [20,53,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(m.conC 4 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1320,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨Z2043,(zp false [17,29] [40] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2857,(zp false [6,24,57] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1477,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3077,Z3077⟩⟩,⟨⟨Z696,(zp true [35,41] [32] 0 1 (by decide)),Z696,Z696⟩,⟨Z1614,(zp true [25,26,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3260,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z1064 u23 23),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1869,(zp false [3,17] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2654,(zp false [5,17,39] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3488,(zp false [24,30,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

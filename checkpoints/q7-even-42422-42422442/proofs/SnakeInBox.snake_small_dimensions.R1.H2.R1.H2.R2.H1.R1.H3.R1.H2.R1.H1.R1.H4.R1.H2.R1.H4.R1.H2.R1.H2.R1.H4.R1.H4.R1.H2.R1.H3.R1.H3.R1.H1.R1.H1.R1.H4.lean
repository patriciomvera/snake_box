import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 855787287454646308) (lf 57349)) (node (lf 26941189365801) (lf 9371810759746200797200) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967751) (lf 8855247895680004816936) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867109) (lf 1135012667535917120) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 44531361882121) (lf 100066161770526) (lf 140746078748714) (lf 44531361882121)) (node (lf 31339772796951) (lf 783709904489005080) (lf 31339772796951) (lf 31339772796951)) (node (lf 778311) (lf 954857684640153644) (lf 778311) (lf 778311)) (node (lf 114852675792886373586534460) (lf 1152998479011405836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572064459407374) (lf 105565330604086) (lf 1153049056546455602) (lf 86441664369572064459407374)) (node (lf 139100905971885) (lf 1116976278525444120) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 9298276001523035996206) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 7231970428395444469768) (lf 3252619) (lf 3252619))) (node (node (lf 89464347826477860678582280) (lf 6420178585559972954128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14228717765) (lf 864777994169171998) (lf 14228717765) (lf 14228717765)) (node (lf 139104127393965) (lf 9298113876334496874550) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375425) (lf 1062930883167993876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 103358119886886) (lf 40134926082057)) (node (lf 35737416572945) (lf 9298239956233342550032) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412305) (lf 7600923341861002149928) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555110105268) (lf 9150539933640156676168) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 82814444134824463330082835) (lf 100066832859176) (lf 3758506032) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 9371756720948718764056) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 1116987273641721900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711701987074490430) (lf 116011093688362) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6509813777) (lf 112163071557696) (lf 1153055653616320568) (lf 6509813777)) (node (lf 34638576082975) (lf 756691605259616286) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 7822284277342989189172) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 76969169731596) (lf 3522845) (lf 3522845))) (node (node (lf 33538124898341) (lf 756683906128085008) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 9298023791147809767454) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203907735727) (lf 1116998268757737530) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293515) (lf 1071938082557067284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155085) (lf 100065222246416) (lf 127550328602662) (lf 1155085)) (node (lf 1482805) (lf 711652310450946072) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 9371900844932887904296) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926621122617) (lf 954876377143345230) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 109962706092076) (lf 855787287454646320) (lf 3691192343)) (node (lf 94298575369917379513745432) (lf 1116976278525132824) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564270233) (lf 7822239238048180518958) (lf 14564270233) (lf 14564270233)) (node (lf 70927023841345) (lf 140746078969904) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10773348927599102173188) (lf 136353669906516) (lf 9445804936808404729936) (lf 10773348927599102173188)) (node (lf 864796144030826654) (lf 6715398556030482104350) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129453998121) (lf 1135006070466150452) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 1152998479011184652) (lf 3162411) (lf 3162411))) (node (node (lf 90673421238059478307651596) (lf 783705503892357136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162635) (lf 927828391100006430) (lf 59928820162635) (lf 59928820162635)) (node (lf 70926084153425) (lf 1135039055815114810) (lf 70926084153425) (lf 70926084153425)) (node (lf 3359063) (lf 3221569572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 25840603750407) (lf 95667712540696) (lf 104457765781546) (lf 25840603750407)) (node (lf 33538661720085) (lf 7527046284777389129752) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 9371729710346070769708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410180968664) (lf 9298276022413756923988) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84122707067016) (lf 95663954616366) (lf 1153055653616320560) (lf 84122707067016)) (node (lf 4094124085) (lf 9371846792941266337816) (lf 4094124085) (lf 4094124085)) (node (lf 2056395) (lf 918829987938271278) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 74770012225544) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 57727649128487) (lf 6346364587667236257808) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744829) (lf 810734800788160542) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 7600923349557583544374) (lf 7449960491) (lf 7449960491)) (node (lf 3506485) (lf 7674692289463813898254) (lf 3506485) (lf 3506485))) (node (node (lf 34637770743847) (lf 819734303461523472) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 9298275992726942973982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856721) (lf 9150503900445091135552) (lf 132507057856721) (lf 132507057856721)) (node (lf 3514795) (lf 129749620228132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 1071960072789655588) (lf 2483101701)) (node (lf 35737416622121) (lf 9150485859658302554128) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 819747495050919976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306044981) (lf 9372026958916594040896) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 44533509398537) (lf 112160789856286) (lf 1062952873400696874) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 9371729699350954491928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 7527172396562072010796) (lf 974871) (lf 974871)) (node (lf 141304224653501) (lf 116008409301012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552459926) (lf 138550679928886) (lf 855787287454646328) (lf 999903581552459926)) (node (lf 138551150149804) (lf 9298239960631389061144) (lf 138551150149804) (lf 138551150149804)) (node (lf 778271) (lf 7084369478396991160372) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 666609713483513868) (lf 3293449) (lf 3293449))) (node (node (lf 15570641032) (lf 7084261372214724771856) (lf 15570641032) (lf 15570641032)) (node (lf 6912794631) (lf 954849988058759198) (lf 6912794631) (lf 6912794631)) (node (lf 1135039063399170220) (lf 1135007169977778230) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3522881) (lf 846758097833033748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001391241) (lf 3441023) (lf 3758489638) (lf 92919001391241)) (node (lf 91880723694654925561987088) (lf 9372080975723843518480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395921) (lf 9298023796645367906344) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 1117002666804510792) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 112161460944936) (lf 129749620244528) (lf 3556974613)) (node (lf 66524816023607) (lf 7527091320773662916632) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 9298276000423524368428) (lf 8120901717) (lf 8120901717)) (node (lf 141304358887615) (lf 116012436029482) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 794649) (lf 131954281152576) (lf 7674728343549600366652) (lf 794649)) (node (lf 69823216672815) (lf 9371702681051725103134) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564517) (lf 9371810779537410097204) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 1062926485121482764) (lf 3178789) (lf 3178789))) (node (node (lf 59927477723179) (lf 8855193839290336739344) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 7822320294045380313118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139654084812974) (lf 109957605818426) (lf 139654084812974) (lf 139654084812974)) (node (lf 3457357) (lf 9002857866071852417044) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5167521805) (lf 113259361976336) (lf 855787287454646310) (lf 5167521805)) (node (lf 64325255864371) (lf 9371657641756916432920) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360118984) (lf 1144006672785342504) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 113643749955258445950943288) (lf 9371900865823608832078) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671562903) (lf 136350985551916) (lf 1062952873400696880) (lf 10671562903)) (node (lf 34638576115755) (lf 7527136356769936703512) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 95663954542638) (lf 1007691) (lf 1007691)) (node (lf 70927023743073) (lf 936852082156765244) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 56628540203047) (lf 131948912312387) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 7822203200455068467230) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 9372026952319524274228) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 666610813397794830) (lf 3375405) (lf 3375405))) (node (node (lf 15839109260) (lf 9297942718657935556624) (lf 15839109260) (lf 15839109260)) (node (lf 59928820162629) (lf 954849988864278558) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991999184976) (lf 1144052852273938490) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490135) (lf 104457765732388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 113810124972175) (lf 105563317338136) (lf 134148203610154) (lf 113810124972175)) (node (lf 93089501971846011145191444) (lf 8855211858086892765208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 810742497369554988) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615675) (lf 1135039055815114848) (lf 8389615675) (lf 8389615675))) (node (node (lf 118757524684936) (lf 139649654702126) (lf 127550328602674) (lf 118757524684936)) (node (lf 8389107771) (lf 9150503878454858579992) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 954858784957300782) (lf 6510321749) (lf 6510321749)) (node (lf 141304358969585) (lf 1044909887320277000) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 31339370061861) (lf 684626312090026000) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922748) (lf 9371756724247253647390) (lf 140750441922748) (lf 140750441922748)) (node (lf 68727060930667) (lf 9150449851752004452406) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 81367618846740) (lf 3506487) (lf 3506487))) (node (node (lf 61026049810447) (lf 864770297587777552) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 6715398561528040243240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587536) (lf 927847082797678656) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3342691) (lf 103358119952420) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 2483200005) (lf 3187075) (lf 1153025966801928228) (lf 2483200005)) (node (lf 62126769446959) (lf 9371864802941729341456) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 864783491727310888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 7600977402648716738632) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 114908697059465) (lf 86867861594142) (lf 1062953972912341034) (lf 114908697059465)) (node (lf 93696104730988573316399126) (lf 7379508360984463310872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2023641) (lf 918828888426643500) (lf 2023641) (lf 2023641)) (node (lf 9445872513900345000124) (lf 116011093688356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253977) (lf 13825065018) (lf 1098981670956531768) (lf 253977)) (node (lf 69823350956091) (lf 9372080980121890029592) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288977) (lf 864790088797077556) (lf 6510288977) (lf 6510288977)) (node (lf 3375385) (lf 76969572335628) (lf 3375385) (lf 3375385))) (node (node (lf 32438747488267) (lf 711647912404434960) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729796874309) (lf 1134993975837933598) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574799) (lf 9372062982216054931510) (lf 69826572574799) (lf 69826572574799)) (node (lf 3227973) (lf 81367618961428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109961364504713) (lf 12885450816) (lf 127550328537126) (lf 109961364504713)) (node (lf 91882494649641645356941328) (lf 6641539518842936737816) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843385361) (lf 900812290893873192) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523800631) (lf 9372062992111659581512) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704425477) (lf 136350717116456) (lf 103358120001584) (lf 5704425477)) (node (lf 35737953542185) (lf 9297978751853001097240) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 810743594331045934) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099733975230) (lf 134154579509290) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362280977) (lf 13422559304) (lf 9445777904215524180028) (lf 4362280977)) (node (lf 106115691372703) (lf 774706001218994206) (lf 106115691372703) (lf 106115691372703)) (node (lf 7986798631) (lf 9150485879449511854132) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 846753699786522636) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416805) (lf 6715389541134645952528) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 9298059819944828796958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1974385) (lf 113256140750906) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 9445831925420820168724) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11543904397) (lf 131951059927056) (lf 1153024867290284070) (lf 11543904397)) (node (lf 29140480991253) (lf 756688306724732952) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9298275998224501112872) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 1144027563506270286) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1253401) (lf 100067235512366) (lf 1062953972912341040) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8855301930079440338968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 7600923345159537033262) (lf 1810643) (lf 1810643)) (node (lf 70926889590881) (lf 1153051255569743955) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10847144912192706764806) (lf 17046683744) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8657575999) (lf 9297942726354516951070) (lf 8657575999) (lf 8657575999)) (node (lf 136355549880520) (lf 864791188308705334) (lf 136355549880520) (lf 136355549880520)) (node (lf 3457327) (lf 846754799298068494) (lf 3457327) (lf 3457327))) (node (node (lf 26941189349415) (lf 9150395787665754980368) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 9371900839435329765406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111225898279994892218925104) (lf 900825485033406528) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3490139) (lf 134148203560996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 113260302041231) (lf 131951596797976) (lf 114354578407466) (lf 113260302041231)) (node (lf 12617949332) (lf 6641611576436974796824) (lf 12617949332) (lf 12617949332)) (node (lf 729171) (lf 7379517379178834346028) (lf 729171) (lf 729171)) (node (lf 17114833147) (lf 1144052852273938528) (lf 17114833147) (lf 17114833147))) (node (node (lf 483355) (lf 109963242962996) (lf 855787287454646322) (lf 483355)) (node (lf 8389140541) (lf 8855364980474223640600) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9371900848231422787630) (lf 6241820749) (lf 6241820749)) (node (lf 141304224751809) (lf 855758700152176648) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57728185999397) (lf 7600743184681767469072) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7527091324072197799966) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 900819987475267638) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277113) (lf 1098959680723779604) (lf 3277113) (lf 3277113))) (node (node (lf 91277957943850287122169894) (lf 1134986279256539152) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197556295) (lf 783718700582027304) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 9371873836529263165504) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 140746078699556) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 1153051255569743908) (lf 4764852231)) (node (lf 62125695672361) (lf 1116971880478933008) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 1116985074618155048) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 927851480844189768) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114358941237384) (lf 139648580960286) (lf 1153035862406725674) (lf 114358941237384)) (node (lf 16510279830) (lf 810731502253277208) (lf 16510279830) (lf 16510279830)) (node (lf 1728663) (lf 954857685445673004) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 14160363562) (lf 2089087) (lf 2089087))) (node (node (lf 2080579601) (lf 16643981370) (lf 1071961172301299768) (lf 2080579601)) (node (lf 69823350956063) (lf 756691602709479454) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 1144013269854797876) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1098955282677268492) (lf 3375389) (lf 3375389))) (node (node (lf 26941055131685) (lf 9371657637358869921808) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 7822284265248361283614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438324271) (lf 927847081589604410) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424585) (lf 1062930883168059412) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006739467) (lf 92368640737296) (lf 140746078699558) (lf 1006739467)) (node (lf 63225878470707) (lf 7379409281792660979736) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858316945) (lf 927833888658145320) (lf 114912858316945) (lf 114912858316945)) (node (lf 139654621749430) (lf 1117004865827766348) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14228324501) (lf 98967589650476) (lf 129749620293680) (lf 14228324501)) (node (lf 66524279119913) (lf 918817891968040984) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564368585) (lf 819750793585803310) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 103359663538224) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 13825212494) (lf 8781587032269226901566) (lf 29140078370853)) (node (lf 140200686117023) (lf 8855211861385427648542) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500754985) (lf 9150539922645040398388) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260711) (lf 846753699786539020) (lf 3260711) (lf 3260711))) (node (node (lf 33538124849165) (lf 8855211853688846254096) (lf 33538124849165) (lf 33538124849165)) (node (lf 99740291179273090748661770) (lf 9150503881753393463326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 136347495694394) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424597) (lf 103358119854116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13691617421) (lf 86871619387416) (lf 1153049056546455590) (lf 13691617421)) (node (lf 64325524332597) (lf 6641602569237720039448) (lf 64325524332597) (lf 64325524332597)) (node (lf 1745107) (lf 7379481350381815316524) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284712) (lf 1144030862041153620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3825410057) (lf 112161863598126) (lf 1153035862406725680) (lf 3825410057)) (node (lf 35738222026805) (lf 900803494800850968) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056415) (lf 9150449847353957941294) (lf 2056415) (lf 2056415)) (node (lf 70926889394241) (lf 74770549080072) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 22542605918217) (lf 138555109113976) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362543153) (lf 7379508364282998194206) (lf 4362543153) (lf 4362543153)) (node (lf 1117024664621220008) (lf 1135007169977466934) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3326257) (lf 78068681408526) (lf 3326257) (lf 3326257))) (node (node (lf 34637904994343) (lf 7084369458605781860368) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1144001175227203614) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363561) (lf 9371846814931498893376) (lf 141303419363561) (lf 141303419363561)) (node (lf 3408225) (lf 103358119936036) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187857) (lf 92369580261406) (lf 104457765847082) (lf 1187857)) (node (lf 134153036538004) (lf 7379481339386699038744) (lf 134153036538004) (lf 134153036538004)) (node (lf 729111) (lf 8855256905078282829868) (lf 729111) (lf 729111)) (node (lf 114852675792889672658419772) (lf 9372081032898448162936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 499733) (lf 136351522422836) (lf 1153024867290284082) (lf 499733)) (node (lf 8389107757) (lf 954846690329395224) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 1144009971320225838) (lf 761933) (lf 761933)) (node (lf 1157564759124345024) (lf 1152996279987879944) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 57727649128457) (lf 9297843639466133225488) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 8855256897381701435422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 9371864823832450269238) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473723) (lf 81367216242708) (lf 3473723) (lf 3473723))) (node (node (lf 12752117902) (lf 864770299735310352) (lf 12752117902) (lf 12752117902)) (node (lf 100948774286038799349235726) (lf 810740295796162600) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528306159701) (lf 9298113881832055013440) (lf 66528306159701) (lf 66528306159701)) (node (lf 3408241) (lf 127550328602660) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 936852081955274788) (lf 90119)) (node (lf 35737416622125) (lf 7527172381168909221904) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967695) (lf 9150395800859894513704) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 1144019866924875840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3288473613) (lf 10603675678) (lf 855787287454646314) (lf 3288473613)) (node (lf 34638441930791) (lf 8855220865286147522584) (lf 34638441930791) (lf 34638441930791)) (node (lf 778263) (lf 94564442914860) (lf 778263) (lf 778263)) (node (lf 141304224768237) (lf 116008006533134) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 116560447045686) (lf 1153051255569743922) (lf 105014032031887)) (node (lf 105565801316524) (lf 1134990677303361560) (lf 105565801316524) (lf 105565801316524)) (node (lf 794719) (lf 9372062977818008420398) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 8560136001704948105224) (lf 3293443) (lf 3293443))) (node (node (lf 1384584) (lf 6641539514444890226704) (lf 1384584) (lf 1384584)) (node (lf 14228750533) (lf 900806791725006878) (lf 14228750533) (lf 14228750533)) (node (lf 138554573168844) (lf 9371900852629469298742) (lf 138554573168844) (lf 138554573168844)) (node (lf 3408193) (lf 1153002877057581076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 114354578341926) (lf 79790579942186610048679940)) (node (lf 62126769446953) (lf 9372026932528314974224) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 864783493874843688) (lf 53331750395977) (lf 53331750395977)) (node (lf 136355885252788) (lf 9298113886230101524552) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1220629) (lf 11274764328) (lf 103358119952432) (lf 1220629)) (node (lf 66524279136309) (lf 819738698957897752) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1135001672419639340) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 122608163455018) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092319) (lf 113262583201856) (lf 8781505966376422457404) (lf 6510092319)) (node (lf 69823216705583) (lf 8855193846986918133790) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852630117) (lf 864790090944610356) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 76969572384780) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 7084306408210998558736) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9371810767442782191646) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507191861423) (lf 1135012667535654970) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342667) (lf 1098959680723943444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1140957195) (lf 9664151568) (lf 130849266139174) (lf 1140957195)) (node (lf 33538930286643) (lf 8855148807692109463576) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912724066449) (lf 1080956277062631464) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306077753) (lf 8855392031758801862734) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 116559775957036) (lf 882808885621522480) (lf 3691175955)) (node (lf 94300641436780481776877592) (lf 1134990677303050264) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16711884953) (lf 819750796135940142) (lf 16711884953) (lf 16711884953)) (node (lf 70927023808625) (lf 104459175182386) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10773348927599370608644) (lf 138552693194836) (lf 9445804950002544263272) (lf 10773348927599370608644)) (node (lf 1144019871287656622) (lf 783713200473751582) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 66527500509225) (lf 1144013269855109172) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195179) (lf 8707709956493916209164) (lf 3195179) (lf 3195179))) (node (node (lf 130304812884109) (lf 7084333429808762830864) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 8855364983772758523934) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926084153393) (lf 1144046255204073530) (lf 70926084153393) (lf 70926084153393)) (node (lf 3408215) (lf 3355787300) (lf 3408215) (lf 3408215)))) (node (node (node (lf 43433863667727) (lf 98966247473176) (lf 114354578391082) (lf 43433863667727)) (node (lf 64325524299813) (lf 7600833261072361553944) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 7379508371979579588652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 9372062998708729348180) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 131953073193006) (lf 103358120001586) (lf 972861642219094152)) (node (lf 68723570860085) (lf 7600977376260437671960) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 7822347324439237607470) (lf 1663131) (lf 1663131)) (node (lf 141304359002361) (lf 74770549096456) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 31338833174537) (lf 6420151563962208682000) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953567420) (lf 8855247890182446678046) (lf 12953567420) (lf 12953567420)) (node (lf 8255266859) (lf 7822284278442500816950) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 81366679322644) (lf 3359031) (lf 3359031))) (node (node (lf 25841409253391) (lf 9150404794865009737744) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 9372062969021915398174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419347153) (lf 9298077853035035983936) (lf 141303419347153) (lf 141303419347153)) (node (lf 3162467) (lf 134148203610148) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 1098981670956531748) (lf 4630585349)) (node (lf 26941189333009) (lf 9371846788543219826704) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 7379517376979811090472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 9298276011418640646208) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5436219409) (lf 113260301500446) (lf 1071960072789655594) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 6715425574329711493144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 900814489917128748) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664527037) (lf 14160314404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459918) (lf 139650191573046) (lf 1044938474622779448) (lf 999903581552459918)) (node (lf 1564735) (lf 9372026936926361485336) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 819754094670823476) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 76968632811532) (lf 3244301) (lf 3244301))) (node (node (lf 15570641032) (lf 7379409277394614468624) (lf 15570641032) (lf 15570641032)) (node (lf 13893181639) (lf 86867861520414) (lf 13893181639) (lf 13893181639)) (node (lf 138554371571884) (lf 1144014369366736950) (lf 138554371571884) (lf 138554371571884)) (node (lf 3547567) (lf 1062930883168043028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3473791) (lf 103358119936038) (lf 110511187435657)) (node (lf 91882494649641645491191848) (lf 6198817661073102192664) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843418129) (lf 9371810772940340330536) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523817079) (lf 1135017065582428232) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 116559507521576) (lf 130849266090032) (lf 5704458261)) (node (lf 31339772715033) (lf 7600878297068635340824) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 9372062976718496792620) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 127557509644330) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 532497) (lf 136352327729216) (lf 8560226102284798001212) (lf 532497)) (node (lf 69823216672799) (lf 6420241643651337650206) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 7822320306140008218676) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 1152998479011069964) (lf 3195173) (lf 3195173))) (node (node (lf 59926403964941) (lf 9150341744470226436112) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 900806793335734302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957436039342) (lf 1080973869248479290) (lf 131957436039342) (lf 131957436039342)) (node (lf 3490125) (lf 9445579723841686962196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5167751181) (lf 116557896908816) (lf 936852081955274790) (lf 5167751181)) (node (lf 33538661834789) (lf 6420223625954293252120) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360118928) (lf 9150666016837537234984) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 113643749955258445950812216) (lf 1080977167783559246) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175639) (lf 138550008840236) (lf 1071960072789655600) (lf 12282175639)) (node (lf 67623924949035) (lf 7600923333064909127704) (lf 67623924949035) (lf 67623924949035)) (node (lf 1007643) (lf 1116988373153038382) (lf 1007643) (lf 1007643)) (node (lf 70927023743041) (lf 1153024867290472508) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10846928735012546469894) (lf 16643981408) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592317) (lf 783713203023888414) (lf 4362592317) (lf 4362592317)) (node (lf 136905372803241) (lf 9298276004821570879540) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457325) (lf 666610813532012558) (lf 3457325) (lf 3457325))) (node (node (lf 129754989961356) (lf 9371729694952907980816) (lf 129754989961356) (lf 129754989961356)) (node (lf 44535388872717) (lf 8855392005370522796062) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184944) (lf 7527172407557188288576) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359067) (lf 114354578341924) (lf 3359067) (lf 3359067)))) (node (node (node (lf 113811198713999) (lf 113259898847256) (lf 140746078683178) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 9150359763266782461976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 8855247897879028072492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 1144046255204073568) (lf 8523833403) (lf 8523833403))) (node (node (lf 118757524668552) (lf 100067638165556) (lf 129749620293682) (lf 118757524668552)) (node (lf 4362575925) (lf 9298077831044803428376) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 8855392014166615818286) (lf 6510321741) (lf 6510321741)) (node (lf 141304358969537) (lf 74770012258312) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26940786647049) (lf 7084234350616960499728) (lf 26940786647049) (lf 26940786647049)) (node (lf 17181450430) (lf 819741997492781086) (lf 17181450430) (lf 17181450430)) (node (lf 68726792478765) (lf 9298023804341949300790) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522871) (lf 846758097832935444) (lf 3522871) (lf 3522871))) (node (node (lf 61027123585063) (lf 79171280125968) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898083468) (lf 783718698031890472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011731837136) (lf 8855365002464456196160) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3211625) (lf 114354578407460) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 4630814725) (lf 3219847) (lf 1062963868517138468) (lf 4630814725)) (node (lf 62125695688721) (lf 927820694518611984) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 900812289283145768) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 918844281589432392) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114908697043081) (lf 131951999451166) (lf 1071961172301299754) (lf 114908697043081)) (node (lf 12752183446) (lf 7527082313574408159256) (lf 12752183446) (lf 12752183446)) (node (lf 1777815) (lf 8855355984270085161004) (lf 1777815) (lf 1777815)) (node (lf 9445872513899808129212) (lf 122608163455012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253969) (lf 14227767354) (lf 1153024867290284088) (lf 253969)) (node (lf 35738356211759) (lf 6420223629252828135454) (lf 35738356211759) (lf 35738356211759)) (node (lf 8657838161) (lf 98962489425972) (lf 8657838161) (lf 8657838161)) (node (lf 3408153) (lf 846753699786424332) (lf 3408153) (lf 3408153))) (node (node (lf 58827831894059) (lf 8855148803294062952464) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120437257) (lf 1144001175226892318) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 9372080996614564446262) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293509) (lf 846758097833050132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109962438246537) (lf 786499) (lf 140746078683174) (lf 109962438246537)) (node (lf 32439284441139) (lf 6715326495137909162008) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192721) (lf 8855337967672552390696) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114800375) (lf 927853679867445324) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704687637) (lf 138549740404776) (lf 104457765847088) (lf 5704687637)) (node (lf 35737953542169) (lf 9371765728147973521432) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901705) (lf 7084360467899201519662) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099197104318) (lf 140751649374250) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6509764625) (lf 136352864600136) (lf 9445795918614033694780) (lf 6509764625)) (node (lf 140200686117047) (lf 7379472335485979164702) (lf 140200686117047) (lf 140200686117047)) (node (lf 6912794663) (lf 918833286473154612) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 855760899175481356) (lf 3326245) (lf 3326245))) (node (node (lf 33538393350157) (lf 7379472327789397770256) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443753096) (lf 9371846796239801221150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856913489) (lf 1080977167783411770) (lf 62129856913489) (lf 62129856913489)) (node (lf 3457359) (lf 2818883620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13691388045) (lf 136349106503696) (lf 1044939574134423590) (lf 13691388045)) (node (lf 64324987412517) (lf 9297915701458217795608) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 9372062974519473537064) (lf 696403) (lf 696403)) (node (lf 136905775554793) (lf 1080980466318442580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677893641) (lf 11677417518) (lf 1098982770468175920) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 9150449835259330035736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 7822284274044454305838) (lf 1810635) (lf 1810635)) (node (lf 70926889590849) (lf 666607514460258312) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 9371729702649489375262) (lf 4362575929) (lf 4362575929)) (node (lf 136355549880488) (lf 900819985864540214) (lf 136355549880488) (lf 136355549880488)) (node (lf 3178801) (lf 846754799298101262) (lf 3178801) (lf 3178801))) (node (node (lf 34637904994347) (lf 9297969740255699828752) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947084) (lf 1080950779504492574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107241) (lf 8855337980866691924032) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539291) (lf 140746078634020) (lf 3539291) (lf 3539291)))) (node (node (node (lf 113261375783055) (lf 136349643374616) (lf 129749620244522) (lf 113261375783055)) (node (lf 16376103093) (lf 6715398552731947221016) (lf 16376103093) (lf 16376103093)) (node (lf 778329) (lf 7527091331768779194412) (lf 778329) (lf 778329)) (node (lf 2072701) (lf 9298276037806919712880) (lf 2072701) (lf 2072701))) (node (node (lf 3959676955) (lf 113261777895476) (lf 936852081955274802) (lf 3959676955)) (node (lf 4094074925) (lf 9150512885654113337368) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1080959575597514798) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686273) (lf 74770549178376) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 57727112224777) (lf 684626314640162832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 7600878300367170224158) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 9371846809433940754486) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 1153002877057531924) (lf 3359035) (lf 3359035))) (node (node (lf 91277957943850287122169870) (lf 1143993478645497872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 8855220874082240544808) (lf 43435743043599) (lf 43435743043599)) (node (lf 111830139851395719213236274) (lf 954868680561950784) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195245) (lf 103358120001572) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 1153055653616320548) (lf 1122313)) (node (lf 35737416605713) (lf 1134986279256850448) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 1144006672785031208) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641074869) (lf 8855365006862502707272) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114358941221000) (lf 94569274638376) (lf 1099008059235991594) (lf 114358941221000)) (node (lf 135252682399894) (lf 8855247886883911794712) (lf 135252682399894) (lf 135252682399894)) (node (lf 2023623) (lf 9150539918246993887276) (lf 2023623) (lf 2023623)) (node (lf 115457138711704186634747998) (lf 14965669930) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4362330137) (lf 16912449594) (lf 1044942872669356088) (lf 4362330137)) (node (lf 34638576148527) (lf 7084306415907579953182) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 7379562419573154644020) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 1152998479011020812) (lf 3391773) (lf 3391773))) (node (node (lf 33538393350187) (lf 6420223621556246741008) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135164195684672269221896) (lf 864777996316704798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438291535) (lf 954868679756480570) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457353) (lf 1098959680723894292) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2885804043) (lf 94567664025616) (lf 103358120001574) (lf 2885804043)) (node (lf 11289920815357227335731) (lf 7526983234382605828120) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 132505178595529) (lf 954855486422417448) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039929) (lf 1135019264605683788) (lf 2039929) (lf 2039929))) (node (node (lf 14228553877) (lf 100067101294636) (lf 130849266139184) (lf 14228553877)) (node (lf 66524279119897) (lf 927825091356999704) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885013) (lf 7084369475098456277038) (lf 16711885013) (lf 16711885013)) (node (lf 70927023841401) (lf 116011093688368) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10773132750418941878276) (lf 14227865684) (lf 9445669818923978719294) (lf 10773132750418941878276)) (node (lf 105015642808479) (lf 9150359766565317345310) (lf 105015642808479) (lf 105015642808479)) (node (lf 66528037642341) (lf 9371900851529957670964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 1152998479011135500) (lf 3326247) (lf 3326247))) (node (node (lf 59927477723173) (lf 9150359758868735950864) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893214411) (lf 9298077834343338311710) (lf 13893214411) (lf 13893214411)) (node (lf 70926084186193) (lf 138546787385402) (lf 70926084186193) (lf 70926084186193)) (node (lf 3473749) (lf 114354578309156) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1171471) (lf 711652308504789016) (lf 3355836458) (lf 1171471)) (node (lf 31339638464533) (lf 6715389545532692463640) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 783720899605282860) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284696) (lf 9150666041026793046100) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252196339615170568) (lf 113261375242286) (lf 1062977062656868400) (lf 84628054252196339615170568)) (node (lf 4362575931) (lf 8855337958876459368472) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 9298023799943902789678) (lf 1728715) (lf 1728715)) (node (lf 70926621089889) (lf 846751500763168776) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 57727112241189) (lf 139654620758136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657575993) (lf 7527082316872943042590) (lf 8657575993) (lf 8657575993)) (node (lf 7315742795) (lf 1144014369366425654) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 846754799298150414) (lf 3162419) (lf 3162419))) (node (node (lf 26941189316623) (lf 7379517363785671557136) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 9150666011339979096094) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 7600977398250670227520) (lf 132507192074449) (lf 132507192074449)) (node (lf 3440993) (lf 104457765781540) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1140973581) (lf 94568603549726) (lf 114354578456618) (lf 1140973581)) (node (lf 1499191) (lf 7527055291976643887128) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 9150404810258172526636) (lf 680007) (lf 680007)) (node (lf 114852675792889672658288700) (lf 14160748586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 499725) (lf 138550545711156) (lf 1062953972912341042) (lf 499725)) (node (lf 106115557138605) (lf 9150539907251877609496) (lf 106115557138605) (lf 106115557138605)) (node (lf 1024093) (lf 9150666020136072118318) (lf 1024093) (lf 1024093)) (node (lf 1157564758855909568) (lf 846751500763332616) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 57728185999369) (lf 9371630615761105649680) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 9150404802561591132190) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104396091597) (lf 927841585239539766) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506491) (lf 81367618895892) (lf 3506491) (lf 3506491))) (node (node (lf 15973466287) (lf 8855301925681393827856) (lf 15973466287) (lf 15973466287)) (node (lf 100949364644900102929465358) (lf 7084360464600666636328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159669) (lf 9371900858127027437632) (lf 66528306159669) (lf 66528306159669)) (node (lf 3457393) (lf 129749620293668) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 1044938474622779428) (lf 155655)) (node (lf 26941189365777) (lf 900799096754339856) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532717255) (lf 9297969753449839362088) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 9150666030031676768320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435957261) (lf 105563719991326) (lf 936852081955274794) (lf 5435957261)) (node (lf 31339772698647) (lf 9150368770466037219352) (lf 31339772698647) (lf 31339772698647)) (node (lf 974919) (lf 1080958476085575724) (lf 974919) (lf 974919)) (node (lf 141304224719085) (lf 116008409186324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014031999119) (lf 12214599734) (lf 1153052355081388082) (lf 105014031999119)) (node (lf 138551351550132) (lf 1143997876692320280) (lf 138551351550132) (lf 138551351550132)) (node (lf 778319) (lf 9372080992216517935150) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8781496930589865377800) (lf 3326211) (lf 3326211))) (node (node (lf 1900713) (lf 6715326490739862650896) (lf 1900713) (lf 1900713)) (node (lf 1630279) (lf 918821190502924318) (lf 1630279) (lf 1630279)) (node (lf 138554573168812) (lf 1080963973644025910) (lf 138554573168812) (lf 138554573168812)) (node (lf 3440961) (lf 81367216291860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 140746078634022) (lf 79791760605864921497911300)) (node (lf 62125695639569) (lf 9298275985030361579536) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 8855301938875533361192) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554908508340) (lf 9371900862525073948744) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 3556941843) (lf 105564391079976) (lf 104457765797936) (lf 3556941843)) (node (lf 35737953558569) (lf 7084369463003828371480) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 1144008871808598060) (lf 6510288981) (lf 6510288981)) (node (lf 141304358985967) (lf 116011227922474) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 204817) (lf 116561118134336) (lf 9002866895261339729980) (lf 204817)) (node (lf 69823216705567) (lf 9150341752166807830558) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 9150449850652492824628) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 846753699786473484) (lf 3440927) (lf 3440927))) (node (node (lf 59926403964965) (lf 7379454313390888255504) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 7527172388865490616350) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773255855) (lf 1144019866924613690) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391821) (lf 1153002877057695764) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1140957189) (lf 105562780467216) (lf 134148203675686) (lf 1140957189)) (node (lf 31339638579237) (lf 9150296712871999160344) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579089) (lf 1116985074618466344) (lf 132505178579089) (lf 132505178579089)) (node (lf 66528305946681) (lf 9150539936938691559502) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691241495) (lf 11543511084) (lf 936852081955274800) (lf 3691241495)) (node (lf 94300641436780481642561560) (lf 1143997876692008984) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007709) (lf 9150404811357684154414) (lf 1007709) (lf 1007709)) (node (lf 70927023808609) (lf 116011093688376) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287591070) (lf 7379481342685233922078) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 108807751488355205487820840) (lf 9150666023434607001652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 8707718963693170966540) (lf 3309867) (lf 3309867))) (node (node (lf 12617883788) (lf 783705506442493968) (lf 12617883788) (lf 12617883788)) (node (lf 42336231399437) (lf 9150512888952648220702) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 1135043453861691450) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424599) (lf 3758440484) (lf 3424599) (lf 3424599)))) (node (node (node (lf 81605370723237347941498886) (lf 100065759117336) (lf 127550328537130) (lf 81605370723237347941498886)) (node (lf 64325524299797) (lf 7822194189957278826520) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 7527082324569524437036) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 9372081013107238862932) (lf 8523849851) (lf 8523849851))) (node (node (lf 118757524684948) (lf 136351119769646) (lf 104457765847090) (lf 118757524684948)) (node (lf 4094124077) (lf 918817893310365720) (lf 4094124077) (lf 4094124077)) (node (lf 2056347) (lf 927837187193028654) (lf 2056347) (lf 2056347)) (node (lf 141304359002353) (lf 846751500763185160) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 57728185999399) (lf 6641512492847125954576) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922748) (lf 9150395795362336374814) (lf 140750441922748) (lf 140750441922748)) (node (lf 7181262891) (lf 864791190456238134) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 81367081975828) (lf 3408183) (lf 3408183))) (node (node (lf 61026049810471) (lf 9297978747454954586128) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 9372080983420424912926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419314385) (lf 9371864829330008408128) (lf 141303419314385) (lf 141303419314385)) (node (lf 3228003) (lf 140746078683172) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 2483134469) (lf 3473785) (lf 1153024867290284068) (lf 2483134469)) (node (lf 62125695688745) (lf 918813495263854608) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 819747497601056808) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329300565) (lf 9372062987713613070400) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 79724190736521) (lf 116558836432926) (lf 1098981670956531754) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 810731499703140376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777875) (lf 8855337969871575646252) (lf 1777875) (lf 1777875)) (node (lf 9445872513900345131228) (lf 14965620772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552427150) (lf 12885426234) (lf 1062952873400696888) (lf 999903581552427150)) (node (lf 35738356244535) (lf 9298275989428408090648) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 9150404814656219037748) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 76969035464716) (lf 3293455) (lf 3293455))) (node (node (lf 15570641032) (lf 7526983229984559317008) (lf 15570641032) (lf 15570641032)) (node (lf 13826064583) (lf 1080950779504181278) (lf 13826064583) (lf 13826064583)) (node (lf 1957999) (lf 9372026953419035902006) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1098959680723877908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 104457765781542) (lf 110512261177481)) (node (lf 91882494582086001678942224) (lf 6346391613663047041048) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 7600959370658021179432) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 1144024264971386952) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 11275075624) (lf 134148203626544) (lf 46732801155093)) (node (lf 66524279136297) (lf 819738701508034584) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288969) (lf 9372080991117006307372) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 129756532932650) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 794641) (lf 138551351017536) (lf 8781587031169715273788) (lf 794641)) (node (lf 69823216607263) (lf 6641602572536254922782) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047274535) (lf 900818887963639860) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 76969169780748) (lf 3227941) (lf 3227941))) (node (node (lf 33538393350181) (lf 9297915697060171284496) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560226109437932765320) (lf 8855337962174994251806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144046262788145326) (lf 1144024264971190330) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3359055) (lf 9002866873271107174420) (lf 3359055) (lf 3359055)))) (node (node (node (lf 81000834017446539126980612) (lf 9664462864) (lf 1044938474622779430) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 6641584554839210524696) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823360086160) (lf 9298239969427482083368) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 113643491687329514818043960) (lf 1117005965339394126) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282224791) (lf 139649520484396) (lf 1098981670956531760) (lf 12282224791)) (node (lf 94902964506261946789871642) (lf 7822284261949826400280) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608356753915930) (lf 7379562416274619760686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023611969) (lf 1062963868517163088) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10847144912193109426215) (lf 136347495694403) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362592313) (lf 8855220868584682405918) (lf 4362592313) (lf 4362592313)) (node (lf 132506789159081) (lf 9372062981116543303732) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506477) (lf 846754799298052110) (lf 3506477) (lf 3506477))) (node (node (lf 129754989961356) (lf 810727101656629264) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132458639373) (lf 9150539910550412492830) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991998988336) (lf 7600959383852160712768) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3391835) (lf 127550328487972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 113811198828687) (lf 116558433779736) (lf 3758506026) (lf 113811198828687)) (node (lf 93091568025196665124454420) (lf 9297933715856727310360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 9150395803058917769260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8255332411) (lf 1135043453861691488) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 12080070708) (lf 134148203675698) (lf 1269787)) (node (lf 68723839311925) (lf 9371864807339775852568) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 9150539919346505515054) (lf 8389402717) (lf 8389402717)) (node (lf 141304358904001) (lf 74770549129224) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727649128485) (lf 7379382255796850196496) (lf 57727649128485) (lf 57727649128485)) (node (lf 17181450428) (lf 7084369466302363254814) (lf 17181450428) (lf 17181450428)) (node (lf 68727060930661) (lf 9371810780636921724982) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178809) (lf 936830091722522644) (lf 3178809) (lf 3178809))) (node (node (lf 61026049777679) (lf 1080943082922786832) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 7084333443002902364200) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 9150512907644345892928) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3309929) (lf 129749620244516) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 2617319431) (lf 3375485) (lf 1153049056546455588) (lf 2617319431)) (node (lf 35737416605737) (lf 9298086833846011674640) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 92365419659304) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 8855355999663247949896) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 79724123619464) (lf 136350046027806) (lf 1153025966801928234) (lf 79724123619464)) (node (lf 16510337207) (lf 7600869289869380583448) (lf 16510337207) (lf 16510337207)) (node (lf 1728711) (lf 927836087681400876) (lf 1728711) (lf 1728711)) (node (lf 9335178535360133824700) (lf 14160314406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 532511) (lf 786490) (lf 1044939574134423608) (lf 532511)) (node (lf 69823350956087) (lf 6641584558137745408030) (lf 69823350956087) (lf 69823350956087)) (node (lf 106390194929471084095537232) (lf 1080962874132086836) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3424537) (lf 855760899175383052) (lf 3424537) (lf 3424537))) (node (node (lf 10994736874783114616842) (lf 9150296708473952649232) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729259970569) (lf 7379562407478526738462) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856700463) (lf 900825483422728250) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375433) (lf 855765297222008852) (lf 3375433) (lf 3375433)))) (node (node (node (lf 109962438312073) (lf 83572547584016) (lf 3758506022) (lf 109962438312073)) (node (lf 63225610018867) (lf 711652307900809240) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858317001) (lf 9371846801737359360040) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 8855365009061525962828) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136316053) (lf 139649252048936) (lf 114354578456624) (lf 117110136316053)) (node (lf 66524816023605) (lf 864774695634288664) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973286937) (lf 7822230230848925761582) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 5570445360) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6510092313) (lf 116561923440716) (lf 9445804925813288452156) (lf 6510092313)) (node (lf 106115691307167) (lf 7822194193255813709854) (lf 106115691307167) (lf 106115691307167)) (node (lf 1908841) (lf 927840485727911988) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1062926485121531916) (lf 3162407) (lf 3162407))) (node (node (lf 59927477755949) (lf 7527046280379342618640) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 918821191845249054) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 116554675683386) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375445) (lf 3221536804) (lf 3375445) (lf 3375445)))) (node (node (node (lf 112161729937549) (lf 138548129792016) (lf 1071961172301299750) (lf 112161729937549)) (node (lf 64324987412501) (lf 9371702677753190219800) (lf 64324987412501) (lf 64324987412501)) (node (lf 942163) (lf 9372080988917983051816) (lf 942163) (lf 942163)) (node (lf 141303956283625) (lf 1117009263874277460) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3825410069) (lf 105564793733166) (lf 1153025966801928240) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 9298023787849274884120) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056413) (lf 864786792409727022) (lf 2056413) (lf 2056413)) (node (lf 70926889525345) (lf 74769341120520) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 26940786663461) (lf 138554572243056) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 6715425577628246376478) (lf 4362575921) (lf 4362575921)) (node (lf 131957033337000) (lf 100062001053750) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211569) (lf 855761998687059982) (lf 3211569) (lf 3211569))) (node (node (lf 26941189349391) (lf 9371756716550672252944) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114897932) (lf 1116979577060327454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363565) (lf 9150485886046581620800) (lf 141303419363565) (lf 141303419363565)) (node (lf 3318163) (lf 3355836452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 927837191354318991) (lf 138548666662936) (lf 140746078699562) (lf 927837191354318991)) (node (lf 134153036538004) (lf 783709901938868248) (lf 134153036538004) (lf 134153036538004)) (node (lf 729159) (lf 7822239236948668891180) (lf 729159) (lf 729159)) (node (lf 70926889558125) (lf 9372063014101892137072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1294491) (lf 12080382004) (lf 1071960072789655602) (lf 1294491)) (node (lf 68723570810925) (lf 9298086838244058185752) (lf 68723570810925) (lf 68723570810925)) (node (lf 761941) (lf 1116988373153349678) (lf 761941) (lf 761941)) (node (lf 141303956250817) (lf 846751500763267080) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 31339370061833) (lf 8855121781696298680336) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412161093) (lf 7822239229252087496734) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 7600977392753112088630) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391803) (lf 81367216209940) (lf 3391803) (lf 3391803))) (node (node (lf 91277957943850287122137102) (lf 7379562399781945344016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 9297942731852075089960) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 8855392024062220468288) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 104457765847076) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 40134925950981) (lf 3473789) (lf 3221569574) (lf 40134925950981)) (node (lf 62126769446957) (lf 1143993478645809168) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 7379562412976084877352) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664330421) (lf 954873078608461896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422740499) (lf 95668786282536) (lf 1153051255569743914) (lf 3422740499)) (node (lf 35737953558581) (lf 9150395792063801491480) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630359) (lf 9371900847131911159852) (lf 1630359) (lf 1630359)) (node (lf 115457138711704186634616894) (lf 14160379946) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509813785) (lf 17046683706) (lf 1153049056546455608) (lf 6509813785)) (node (lf 34638576148511) (lf 7379454321087469649950) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 7527136372163099492404) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 76969035481100) (lf 3440925) (lf 3440925))) (node (node (lf 26941055131661) (lf 6641584550441164013584) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 8855301933377975222302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438094895) (lf 105559559241786) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162443) (lf 1153002877057646612) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033287691) (lf 95667175669776) (lf 104457765847078) (lf 5033287691)) (node (lf 11289920813158069854226) (lf 7600770210677578252312) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 114912858284177) (lf 8855392010868080934952) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528440393785) (lf 1144026463994642508) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 116560313385109) (lf 11543199788) (lf 134148203675696) (lf 116560313385109)) (node (lf 66524816023593) (lf 83569326637080) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368537) (lf 7527091332868290822190) (lf 14564368537) (lf 14564368537)) (node (lf 70927023841393) (lf 122608163455024) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10773348927599370633253) (lf 116554675683395) (lf 9003074061943710777406) (lf 10773348927599370633253)) (node (lf 140200551833759) (lf 9371720695450234617886) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642313) (lf 1080962874132398132) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 846753699786588172) (lf 3424553) (lf 3424553))) (node (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9371864810638310735902) (lf 1679437) (lf 1679437)) (node (lf 70926084186161) (lf 139646433230906) (lf 70926084186161) (lf 70926084186161)) (node (lf 3490133) (lf 127550328455204) (lf 3490133) (lf 3490133)))) (node (node (node (lf 43431850270727) (lf 92369177608216) (lf 3758489642) (lf 43431850270727)) (node (lf 64325255864357) (lf 774702702684110872) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 8855220876281263800364) (lf 64327403610181) (lf 64327403610181)) (node (lf 1121531563521933528) (lf 9298239993616737894484) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 116559910174766) (lf 1153049056546455600) (lf 84122774184073)) (node (lf 68723839311931) (lf 9150485864056349065240) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056403) (lf 9371810776238875213870) (lf 2056403) (lf 2056403)) (node (lf 70926621089857) (lf 1044909887320260616) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 31339370061863) (lf 139654889193596) (lf 31339370061863) (lf 31339370061863)) (node (lf 8657575985) (lf 7600869293167915466782) (lf 8657575985) (lf 8657575985)) (node (lf 7315742763) (lf 7379562420672666271798) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 846754799298166798) (lf 3391797) (lf 3391797))) (node (node (lf 61026184060967) (lf 7527091316375616405520) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 9298239963929923944478) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363537) (lf 918839883542921280) (lf 141303419363537) (lf 141303419363537)) (node (lf 3473761) (lf 114354578391076) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5435957263) (lf 95668115193886) (lf 127550328602666) (lf 5435957263)) (node (lf 34638441930803) (lf 7600842268271616311320) (lf 34638441930803) (lf 34638441930803)) (node (lf 974931) (lf 9371765739143089799212) (lf 974931) (lf 974931)) (node (lf 114852675792889672121417788) (lf 116007603879944) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998019837231116) (lf 139650057355316) (lf 1071961172301299762) (lf 10478164998019837231116)) (node (lf 139101174472885) (lf 9298113859841822457880) (lf 139101174472885) (lf 139101174472885)) (node (lf 14832804045) (lf 9298239972726016966702) (lf 14832804045) (lf 14832804045)) (node (lf 1157563659344281792) (lf 855758700152291336) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 89462576903014139050622984) (lf 6198817656675055681552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 116561924391109) (lf 9297978755151535980574) (lf 116561924391109) (lf 116561924391109)) (node (lf 139104396091565) (lf 954863183003811894) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 846758097832984596) (lf 3522875) (lf 3522875))) (node (node (lf 15973343374) (lf 9150449830861283524624) (lf 15973343374) (lf 15973343374)) (node (lf 100949364644900102929432590) (lf 7379508369780556333096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329415253) (lf 1080969471202164800) (lf 68727329415253) (lf 68727329415253)) (node (lf 3482023) (lf 134148203675684) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3408249) (lf 1062952873400696868) (lf 9518817189505810874372)) (node (lf 62125695688749) (lf 8855337954478412857360) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405532684431) (lf 9371756729744811786280) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306045013) (lf 9298239982621621616704) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3288473609) (lf 109961766567966) (lf 1044938474622779434) (lf 3288473609)) (node (lf 93694038668630720082395158) (lf 9297942723055982067736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 1116987273641410604) (lf 581655) (lf 581655)) (node (lf 141304224719037) (lf 116008409251860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999886538786652302) (lf 131953610063926) (lf 1153055653616320562) (lf 999886538786652302)) (node (lf 138551351550124) (lf 9150666008041444212760) (lf 138551351550124) (lf 138551351550124)) (node (lf 1040479) (lf 819754092120686644) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 9445579717244617195528) (lf 3350935) (lf 3350935))) (node (node (lf 15570641032) (lf 711647909854298128) (lf 15570641032) (lf 15570641032)) (node (lf 5302198343) (lf 927828389891883038) (lf 5302198343) (lf 5302198343)) (node (lf 131957301805228) (lf 1116992771199860790) (lf 131957301805228) (lf 131957301805228)) (node (lf 3473729) (lf 81367618945044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 3355836454) (lf 79791760605869319544422404)) (node (lf 62126769446929) (lf 9372062961325334003728) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 9150449844055423057960) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135043461982617780) (lf 1080973869248675912) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5704425491) (lf 109962437656616) (lf 114354578407472) (lf 5704425491)) (node (lf 35737953558553) (lf 7379517368183718068248) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 9150666019036560490540) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985919) (lf 116011630624810) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 532505) (lf 12885688384) (lf 9445588753031174275132) (lf 532505)) (node (lf 34638307647519) (lf 9297915704756752678942) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693605) (lf 9298023803242437673012) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 855760899175432204) (lf 3490079) (lf 3490079))) (node (node (lf 33538124898317) (lf 756683908678221840) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 7600959365160463040542) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654084813006) (lf 927851479636181050) (lf 139654084813006) (lf 139654084813006)) (node (lf 3440973) (lf 7674692292762348781588) (lf 3440973) (lf 3440973)))) (node (node (node (lf 3020038157) (lf 112159850332176) (lf 140746078748710) (lf 3020038157)) (node (lf 31339638579221) (lf 9297870665461944008728) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178546321) (lf 1134999473396383784) (lf 132505178546321) (lf 132505178546321)) (node (lf 113643749955258445950943320) (lf 9298113889528636407886) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175943) (lf 131952938975276) (lf 1044938474622779440) (lf 3691175943)) (node (lf 33539064487979) (lf 7379562404179991855128) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 927837185984905262) (lf 761883) (lf 761883)) (node (lf 70927023808577) (lf 140746078969912) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 30239724199943) (lf 16107044960) (lf 30239724199943) (lf 30239724199943)) (node (lf 1144019320927797406) (lf 7600842271570151194654) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108807456308923179341512744) (lf 9298239976024551850036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 9445777877827245113356) (lf 3326251) (lf 3326251))) (node (node (lf 15839232173) (lf 8855220860888101011472) (lf 15839232173) (lf 15839232173)) (node (lf 59928551710733) (lf 9371873817837565493278) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926083956785) (lf 1144050653250650170) (lf 70926083956785) (lf 70926083956785)) (node (lf 3473751) (lf 103358119886884) (lf 3473751) (lf 3473751)))) (node (node (node (lf 96217938927759) (lf 10201022488) (lf 129749620228138) (lf 96217938927759)) (node (lf 64324987297813) (lf 774702705234247704) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 7822230229749414133804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615723) (lf 1117024657037197408) (lf 8389615723) (lf 8389615723))) (node (node (lf 972861642219094152) (lf 138550143057966) (lf 114354578456626) (lf 972861642219094152)) (node (lf 68723570860077) (lf 8855355973274968883224) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956932425629850) (lf 9298086850338686091310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 855758700152143880) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241161) (lf 6715299469142098378768) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441922748) (lf 9297969747952281223198) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 8855301946572114755638) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 81367216193556) (lf 3424567) (lf 3424567))) (node (node (lf 61027123585067) (lf 9371765723749927010320) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132620) (lf 9150359772062875484200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011731837160) (lf 7822347334334842257472) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3309923) (lf 3758506020) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 1062953972912341028) (lf 4630618117)) (node (lf 35737416622097) (lf 8855355968876922372112) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 9371765736944066543656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 9372081002112122585152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 10603986974) (lf 1153024867290284074) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 7084360455804573614104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 9150485875051465343020) (lf 1777863) (lf 1777863)) (node (lf 9445872513900345131196) (lf 14965669924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 13690830906) (lf 1071960072789655608) (lf 8191210140077751713934)) (node (lf 35738356244527) (lf 9372062965723380514840) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 9371765743541136310324) (lf 1826975) (lf 1826975)) (node (lf 3424531) (lf 76969169682444) (lf 3424531) (lf 3424531))) (node (node (lf 32438747504683) (lf 7600770206279531741200) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 1116979577060016158) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 9298276005921082507318) (lf 62129856897071) (lf 62129856897071)) (node (lf 3195205) (lf 1153002877057630228) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 114354578391078) (lf 110512261243017)) (node (lf 91882494649641645491159056) (lf 6420178589958019465240) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750363153) (lf 7822320299542938452008) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 9150666034429723279432) (lf 8523800679) (lf 8523800679))) (node (node (lf 3556941829) (lf 131952670539816) (lf 140746078699568) (lf 3556941829)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967257) (lf 6715425586424339398702) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099734106334) (lf 130856044576810) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 794689) (lf 139650862661696) (lf 9002947960054632546364) (lf 794689)) (node (lf 106115691372719) (lf 6715389548831227346974) (lf 106115691372719) (lf 106115691372719)) (node (lf 7449927719) (lf 8855337974269622157364) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 76969572433932) (lf 3260709) (lf 3260709))) (node (node (lf 26941055082509) (lf 9371702673355143708688) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 9150485867354883948574) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139654017433774) (lf 112156629106746) (lf 139654017433774) (lf 139654017433774)) (node (lf 3408207) (lf 9445615752638705991700) (lf 3408207) (lf 3408207)))) (node (node (node (lf 112711552868493) (lf 79171280199696) (lf 1071960072789655590) (lf 112711552868493)) (node (lf 64325524299827) (lf 756688304174596120) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080978823225868432) (lf 9372026945722454507560) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 113643749955258445145505848) (lf 1135020364117311566) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100066162573463) (lf 98967723868206) (lf 1153024867290284080) (lf 100066162573463)) (node (lf 94905178124558541550665770) (lf 864774697781821464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827037) (lf 7527136368864564609070) (lf 1827037) (lf 1827037)) (node (lf 70926889590897) (lf 1153035862406750288) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10847144907794660253702) (lf 16912449632) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362592305) (lf 9150368773764572102686) (lf 4362592305) (lf 4362592305)) (node (lf 136904835670185) (lf 9372080995515052818484) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359023) (lf 78069083979790) (lf 3359023) (lf 3359023))) (node (node (lf 1433647) (lf 810727104206766096) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9298113863140357341214) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991730552880) (lf 7822320312737077985344) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3440987) (lf 129749620178980) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95668115996815) (lf 10201333784) (lf 103358119952426) (lf 95668115996815)) (node (lf 134702859460757) (lf 9371720692151699734552) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 9371756731943835041836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266875) (lf 1144050653250650208) (lf 8255266875) (lf 8255266875))) (node (node (lf 253979) (lf 105565196386356) (lf 140746078748722) (lf 253979)) (node (lf 4362575917) (lf 927825092565123096) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 9298113871936450363438) (lf 794717) (lf 794717)) (node (lf 141304224751857) (lf 846751500763217928) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 31338833158153) (lf 7526956208386795044880) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 7379517371482252951582) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 7527172402059630149686) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211577) (lf 1062930883167944724) (lf 3211577) (lf 3211577))) (node (node (lf 91276186993368266130636814) (lf 1116971880478621712) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806795) (lf 7600842277067709333544) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011597586640) (lf 9298086860234290741312) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3342697) (lf 134148203626532) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 1099008059235991588) (lf 2617368583)) (node (lf 26941055115281) (lf 1080943082923098128) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 1080956277062320168) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028053) (lf 7822347338732888768584) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114358941237388) (lf 138549069316126) (lf 1062963868517138474) (lf 114358941237388)) (node (lf 135252682399894) (lf 7822230218754297856024) (lf 135252682399894) (lf 135252682399894)) (node (lf 2023635) (lf 8855364991469339918380) (lf 2023635) (lf 2023635)) (node (lf 9445872510601273245884) (lf 116011093688358) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 794655) (lf 16107044922) (lf 1062953972912341048) (lf 794655)) (node (lf 69823350956079) (lf 6715371534432717832222) (lf 69823350956079) (lf 69823350956079)) (node (lf 843877) (lf 1135006070465839156) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 1062926485121433612) (lf 3490073) (lf 3490073))) (node (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7527136360068471586846) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 918839882200645690) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408201) (lf 936830091722637332) (lf 3408201) (lf 3408201)))) (node (node (node (lf 900812294652559497) (lf 86871082516496) (lf 103358119952422) (lf 900812294652559497)) (node (lf 32439284424723) (lf 7084261376612771282968) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595533) (lf 918826689403387944) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783927) (lf 1080976068271931468) (lf 17114783927) (lf 17114783927))) (node (node (lf 12080840853) (lf 95669054717996) (lf 127550328602672) (lf 12080840853)) (node (lf 31339638497305) (lf 900803493190123544) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901657) (lf 810743596881182766) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 6375751728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092305) (lf 13690994764) (lf 9445831947411052724284) (lf 6510092305)) (node (lf 140200686117039) (lf 774706003769131038) (lf 140200686117039) (lf 140200686117039)) (node (lf 66528037642343) (lf 954862083492184116) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 1152998479011119116) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416781) (lf 774698307187736592) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 8855355976573503766558) (lf 5302231115) (lf 5302231115)) (node (lf 70926084202577) (lf 131948912312378) (lf 70926084202577) (lf 70926084202577)) (node (lf 3391829) (lf 3758407716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161729937549) (lf 139647641436176) (lf 1153035862406725670) (lf 112161729937549)) (node (lf 33538930286629) (lf 6420241640352802766872) (lf 33538930286629) (lf 33538930286629)) (node (lf 679955) (lf 783720897055146028) (lf 679955) (lf 679955)) (node (lf 136905641238745) (lf 1135023662652194900) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759285257) (lf 109962840309806) (lf 1044942872669356080) (lf 31337759285257)) (node (lf 1548349) (lf 9371810764144247308312) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 8855301942174068244526) (lf 1810587) (lf 1810587)) (node (lf 70926889525313) (lf 74770012209160) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 31338833174565) (lf 139654083887216) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575997) (lf 810734798238023710) (lf 8657575997) (lf 8657575997)) (node (lf 136355079848104) (lf 1116992771199549494) (lf 136355079848104) (lf 136355079848104)) (node (lf 3244337) (lf 1152999578522697742) (lf 3244337) (lf 3244337))) (node (node (lf 61026184060971) (lf 819734300911386640) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871693) (lf 1134993975838244894) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107217) (lf 9298059838636526469184) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375457) (lf 3758489636) (lf 3375457) (lf 3375457)))) (node (node (node (lf 113261375897743) (lf 139648178307096) (lf 103358120001578) (lf 113261375897743)) (node (lf 16376045716) (lf 7084333434206809341976) (lf 16376045716) (lf 16376045716)) (node (lf 974937) (lf 819749696624312364) (lf 974937) (lf 974937)) (node (lf 114852675792889672658419804) (lf 9372081028500401651824) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 172045) (lf 131953475846196) (lf 1098981670956531762) (lf 172045)) (node (lf 8389107765) (lf 9371873814539030609944) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1135002771931267118) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124410608) (lf 855758700152225800) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 57728186064937) (lf 9150269686876188377104) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 819742000042917918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824881924623630630956) (lf 918834385984782390) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440955) (lf 81367082024980) (lf 3440955) (lf 3440955))) (node (node (lf 131404458745999) (lf 7527136352371890192400) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 9371729708147047514152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867123) (lf 9150539929242110165056) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375473) (lf 114354578456612) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 40134926016521) (lf 3506557) (lf 3758440486) (lf 40134926016521)) (node (lf 62125695672337) (lf 9150666003643397701648) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 7527136365566029725736) (lf 62128917192783) (lf 62128917192783)) (node (lf 138555110105300) (lf 8855392028460266979400) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 3422773267) (lf 98967321215016) (lf 1153055653616320554) (lf 3422773267)) (node (lf 31339772813353) (lf 9297969744653746339864) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023575) (lf 1080958476085887020) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186097745982) (lf 14160429098) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4362330129) (lf 109964048269376) (lf 1153051255569743928) (lf 4362330129)) (node (lf 69823216705591) (lf 7527028273677414498334) (lf 69823216705591) (lf 69823216705591)) (node (lf 13060808272824844976194) (lf 7600923348458071916596) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490077) (lf 76969035513868) (lf 3490077) (lf 3490077))) (node (node (lf 59926672416811) (lf 6715371526736136437776) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 9150449838557864919070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735759) (lf 1080969471201902650) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244363) (lf 936830091722686484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 98965710602256) (lf 114354578456614) (lf 5033517067)) (node (lf 11289920815357093109778) (lf 7822131139562495524888) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 132505178595473) (lf 9298113868637915480104) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926621122665) (lf 9372026965513663807564) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 105564659515436) (lf 140746078748720) (lf 1237015)) (node (lf 66524279021593) (lf 1080947480969297944) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 7600878309163263246382) (lf 16711885001) (lf 16711885001)) (node (lf 70927023841377) (lf 104459175182384) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10773348923201055662084) (lf 131955623329876) (lf 9445804926912800079934) (lf 10773348923201055662084)) (node (lf 140200551768223) (lf 6641611579735509680158) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642281) (lf 1116991671688233012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 1062926485121597452) (lf 3457321) (lf 3457321))) (node (node (lf 59927477723149) (lf 6715398548333900709904) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388921925) (lf 7822347315643144585246) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722499121) (lf 1117024657037197370) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539285) (lf 140746078601252) (lf 3539285) (lf 3539285)))) (node (node (node (lf 25840603750411) (lf 94568200896536) (lf 103358119936042) (lf 25840603750411)) (node (lf 64325255864341) (lf 7379472332187444281368) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 9150368781461153497132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315186392) (lf 9372026969911710318676) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307280490633) (lf 11677728814) (lf 1099008059235991600) (lf 119307280490633)) (node (lf 33539064504365) (lf 9298059816646293913624) (lf 33539064504365) (lf 33539064504365)) (node (lf 1728667) (lf 900815589428756526) (lf 1728667) (lf 1728667)) (node (lf 70926620958785) (lf 74769609572360) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 26940786663433) (lf 5829855753602429288464) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 7822230222052832739358) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960523) (lf 7527136373262611120182) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 846754799298215950) (lf 3424565) (lf 3424565))) (node (node (lf 61026184060943) (lf 7600878292670588829712) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 9372026940224896368670) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419347177) (lf 8855355995265201438784) (lf 141303419347177) (lf 141303419347177)) (node (lf 3490145) (lf 127550328537124) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1140957193) (lf 98966650126366) (lf 129749620293674) (lf 1140957193)) (node (lf 31339772796967) (lf 7822203197156533583896) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 900814488306401324) (lf 679959) (lf 679959)) (node (lf 114852565098911132447113276) (lf 116007872315404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 12214288438) (lf 1153029265336860722) (lf 1302559)) (node (lf 139101174472877) (lf 1080947480969609240) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353237) (lf 9372026949020989390894) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 1044909887320424456) (lf 3227907) (lf 3227907))) (node (node (lf 89464347826477860678582308) (lf 6346391609265000529936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13691846853) (lf 9371765731446508404766) (lf 13691846853) (lf 13691846853)) (node (lf 132507057627309) (lf 9150539923744552026166) (lf 132507057627309) (lf 132507057627309)) (node (lf 3350935) (lf 936830091722571796) (lf 3350935) (lf 3350935))) (node (node (lf 130854635823246) (lf 9298023783451228373008) (lf 130854635823246) (lf 130854635823246)) (node (lf 100949364644899552838074382) (lf 810740298346299432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 64329148440629) (lf 1116998268757999680) (lf 64329148440629) (lf 64329148440629)) (node (lf 3359091) (lf 140746078748708) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p35435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1634283eaa50703041475281893e039293fc50b0716128293ec01b0cba14d41cf519d86e6159c1f547bd8c1e46723dcc02b08c303248ad43d5894e114c27d856f06ea49f423087bd0f721f84405881f0f4e19f407d83d4a4fb13ec07c80f70cfa0f5440f87ab8fc21eaa8cec45309f60bdc8ce527ba482207a8cec67b016646728cbd197073149e6156862d0c9547a631586bb0cca13ec17b8605244219ea40bc8070c8d1ede31586bb0cca12a4301864b100e20643db881723d149de05a9212a49f106c9275275a2be0d7a939c42d0b9d49c60a2902aa4df46141af526d89ae139434a479990161e62390c78b0e4149ae064802b01c548ce338833f246549a645f9267825e2312932c1452051498e32788051047209428388230d39498631a86190cb5497e11990a2a31b19ac283831f0c621a723bad18d0ee94976335831f23cd496e30c8658a4b314342cf86af0d66126c31b834100d6103a8e8c50f071610f48e85257855a4956316864e88d712f423547358a1e0cf439a52538a1e167c03486af0936103a8a7c50f00da453a928c45308c1323629f85431919493e1c3839ca3bb12ec8ee524d8dc6492e319865aa4930dd41cc4703800e1f54381446b8c3a11aa923c02b088e0262922c4530146118a8eac38b23a9490e0158059013549063f087bc8f5b20943d649b9844608844dc523d8a0e18ac91e523f8652489a76fc0211dbd48f62c985cf0d4246b43fb52338a1a48ca91dc7630f01477622c91dca47311e423b828ea46f114c25480b30c1613d4231446788b2119a3a0c4590e8148d60979228a4671b942d086b28ff71ff43fd52318926127c32d522f8a1a1b8c31986b0a3bb185c8ee522d8dde17aa915c209205b05148165229824e299a235c45909fe11aa913c145051d489641587518ffa1d42911c45908d548863258295852a205a90fd20b0c9548763798364852b206440342938526127c14a521b8e3e1f8440f52198cd2181490bc2e30cf548563768366a3df18dc8f752138196484625e80e4a3df143437391eea41f114c3018462a397100c03a51b780b6472a267c4d7099e46da906c02b22b5482e8ab8806a4131bcc1b652078c564642902c0f32401480e3349201851647fe16891fd8eca47ee40c8774a3f319948d24763904a1d8a8fbd1ad100947d61c387c1904a1f0424547898f161e228f9c82b0f671ff43d951f18af611141f351ef8ce21ac28a4c62d054645228f6c2fd06d947ae25491e989f6114c301867b01f2118a11fc289051e027411f51e7846603aa235c0b508d54796259853d0c9d46f6283832d2379478e256842d0a2947860349150881f10fc20751df8c6a196a8bdd17b10450f9622984a50a2a1184209837307c9477627f846aa3b701ac8a851d986760a5a8ebc2631fe11d9e40587668e2b202c38a5185a30a208a8eac59f0811474e28683390d62139408451d180d2102a8e7c45909fa11aa8e6c45908d5119e1bd8466a397010404a51c988b2119a3efc7e10fbd471e286833f0b421ad28e2c66905ba19ea8e1c33906cd470611990f0a37f130c07251bd8b261a7a8ddc2a1051546e62878331236f033408451b5898646223b5c78b0ed546ce25f85490cbd46c68c687b6a35f1f5c8d6c825104546ae2a485eea35314042bd8692a2ff0bc48bf51a78a0e18c418a869ca34b141c318832b0d39468e3188315232146861c583b0a33f206440b519d9036464c231519b8f7219ec405881aa33308cc13551978f6e20643cb51958986462a8c9c80b0f71464628386650d8245fc34e918f902e463640c8826a31703240725155a2aa205a8c4c0cb01c91c9e3f087268e37206438d51878fbe1f844075185904a1e028c1c0cb230318dc14b517f8d8245f6332867aa2f7209438c51798c6645de30d91758976196a3a1c013027d1d0627e837b08d11cd631b86b08e2f1f8438b46418d16162a308c4c301cd158632086108a3715840f4803b0329146600b81e30a32053c28b851b027a1d048ba45198e6a1cdc40888130e521d0c09e851922eb00ec0f18194a2e712fc2a7865c8e831d0439447938faa1e4a8b8c3d707be139a8b7c4b9094145b623280ba8cc3174c2aa46598cb212443304003829e000c0ca423b84fe08ea3a9c73510221d4c1144105820a01ba8b5c3dd07051d6e408875aa2d31aa41a1469789c20f9a347c68f09aa1a5a400c7f510011fc640887348fd31fc42bc47078a3e1c1c3f4422b8456459e39a88110ea5459640987428fcb1aa437d474190221d02269c49305350fae1f584d307c91e4640187908e5b200c39647018e021f9428f51638af245863a088110fe13bde0e185888e4720943914ef1802a14b40a74be797ce15046474ee7989a312c3018c3c9dbf3b9c76f8eeb03b23bc2773cef71dce074c7704ef783c2074477b515f9012202c3c24b25964a2c745d7853f17591e6e3fe879a964b457c592853d1645457e2a0854317b50ece285914e875b0ecc24783aca2bb1304073515b898203a28acc7d922af20643db515590321f628a9c3b707a14546285838b077610d4205514f8716103a8a6c4c301d103ae07882e105a10386075849301c115de2ae8576a2970a74186914984660a2a8a3c23305b209aa8a2c4b7055e192a153d145054e35a41508d24a28b2b4c557829d15390a9e15982a71a19) (ReplayFast.packedGroup 6 0x37243628dba9e4b1aec3688dbc834f069c792938320be06e478f4f25833206bc0d68f24a70706840d18f30834f4e0c7ec8f0d034e3f029c1d3831e1606cc7e35089833206c40d69088a70b06840d290c8a70706740cd8f12997332e4196832316d532e65a0832519714e069be831f06562d0a9bfc53d0fcd4df6193831b06522e4a57cc4af15f14dee2be81c6a6f301ac04c53778c622aba947c387251d4dd68fb864ea35f1a848d78514a6e71b0c6db4af9895212dc57c53718b4e07f29b7c4e908c5466616f9198a6db129425584a715b12bee57d84b11ca9482e9058462a6d74d7c6a686c91a894da611989e0a6cf1b6c5ef474383321d0a9a4c1a1035a41aa8ebd34926ce475c87c5367849e094c8065349a0364d2489b53658af64d8e2be8054a6c318c4411c8230a294d7e9af86db0d8a35229afcd3d0d86350a9aec50f0a1a0d1a9adc62b0c5a279a9acc37524a14d5e93d917ca6ab1814943c665250e1a729a9c7df0a294d46325934fa30e14529a6c62b0c5a2aca9a5c62b0c5a362a9a4c24b220d1dae3b5882e8ec349043b05347863e45229a2c2e323312bf6305860515f94d0e8fb918ca683488490c533f81820a2e119831f0c6249748fe828aa2cb45943aa5161805e032c8ad45798af245840ca533d8b421ad299dc665064a3bc48c7869c8d67168435953398c6a4c7a411c8230fad4cde38f877aa66b4b441fe53338c06192a998c32f06c94cbe2c986a08b1f157c2c787caa65b19943de532b8cd60c8c34e5329886e17aa993c7c522894c9621b840c991310a42178c88a6471afc655532186e60f8a98fc6f523654c762cf8408a637183c90b512986ea44a298cc32325694c5e315864aa4971bac92552178cd2485a98ac54f0cbd299698a8a650962326298ac4ab094a299a989c0b31f551ea627891530f52117a983d20b0c8d0e763cc87a3073a02fc9835311818a47e431887a310514c3e168930d8efa2082985c57b06fd4c26151864aa60f006c0745305887a4c0e1c58408a603032c07452ff89920f4a97ec02f01c14bee01580e0a5f3167c35752f7876e1dfa97ac57b088a17ba979c4c325024bba978c38710254bbe26192ed8a96197a975c02903194a5627484a508460dd494a52e98a961962973c54324ad4b960348098a57b4af434a47e98a3e1fa2971c55b0efd4b8637486330cbd4b7e01480e0a5bb1b8c33892db8c661aba96cc0a30036038296bc02901d11c163189290800f1c1400352d58a9a0632932c20b24c94b4e24f80e8a5a31ecc3ee52cf819203a2966c41710254ab62bd844106f64ab2965c33d02114b2690f8462a58f49ec33b52c5893e0422961c4f3015a183c23152c1819a4afe31b833d052d4af627083e8a57718dc19e86b6a573153c1bf52b78d9e1994957c62b255d49162fa9244a56b164c34f52b38cca1a6a958c4890c954abe2c8869aa55b01441f552ab89921a6a954c827233e3bc2953c4b7057647a2952c6650c561a6a951c66b0c561b1434e5255855e4952950c38b08154a7e1c383f8a50b119c1bd9284a2b3456422f529d805a12fc2a79288a53747cc1fb47a98f521eea94cc763229148f6274860b24794a5e19f922ea52b49448ab87d90a29465e2788375232e49428dbc3f9236e0f4a949c62b2523199434e528f8f4620a435152598bea159c33f52538b2a0ff291fc4e90da2180c91ec51522b2118a8eac6710d651c0e38187caa2ff19ac34e51478c6e1ac2778c4fb0cd20ba433d4825904a191a4dcc53d073d20962428398903319c43574813876e0fda408c5350319202e1bf91c89013132433e48038776102a3ffc59306521a823fec59107ed1fd633291bc8fe718d432e43e58a060f923f7d25324b11f9e361923c8fc718c491f47e1853a451a3eac43b23a91f4e10a89b8881f142c20747438a561d0a3e8c4fb22fd1e2e0b38ef086ef0dbc1bb437986de0de21fcc50507f1118e229846288bf114c22f45158a06145234ec5070d39040628481008d3f141c34f469b8a0e1a6a351c5070d450ffe28283fe87fb14141fe43f78a0a0fda1fdc50507f51df63c5877c8f8f1f843e347a18fc21e8238fc7e10e3d1bfe40186fe8f1f204c3c7472b90261caa3e7c8130fe51ea63fe87a88e971ff43a5473f8ffa1cfa3d1c80b0f45028640580a08e7b202c39e47c5901620223afc80b0ebd1f0e40c87c28f4b20643d2475d90321d722f9c8250be51dfe41287c48ee720943b9474f904a1d3a382c77f0e091f363bf87ee8f3f1f543cf470d8faa1c32384c7d50e111dc63fa87708a3f204428f43b990220ee22f9c7ff0be5147e3f1851e8f971f9c28f44cd8fa613323e4c7cf09991f1e3e884cc8f8b1f2c26647c38f9a1332245c7c709151e8e3e2848a8f431f24245479d8f86122a1dcc79d07711e7e3d083b88e1f1e7c1dc47058f460ee2050c70f0141001e38280068dff1bfc003528d8a5a05428f1c50323c5119e25c84fd08cd4a2e06481088d43141c35051458c5a4512935c4c124d511be22c846e88d31164234446d88b211b2205c50b08151036285840c8813142c20444118a16104235bc50d0d6d1abe28686ae8d671434359410d8a1e0432083c50f020d042628781088d63143435846b58a1a1ad2917c671245d47be19991ee821f143c0875289871610f41d8410b8a1e042a943d1f70c95)) (q (ReplayFast.packedGroup 6 0xb3e36091a6859b0b3c26582cc8cf319e42628680a47f12bc91f54a9825228b29a1c11712fd3a8e35c836c9d2712dc9a192549d1f0e041f04e8d9d1e3a4c75181ad1d193a4e0cd8e92a94f3af459b54a582522cdaa51c1171d7b04445334e9b8caa155a747cebd1d1e068474d54a1824225aaa4fc117173952763618bd29747045c5d1549b825a257aa33d46718a952667338e73292f1afc73a4e9383323a4aa4ac11517b1524e093812f1481524665186cd1959523e137865aa91b012c31fc4b30c7d522e2ec8184a91339dc3668e68a90f04a45235485822e2c0aa41cbd729030444581547f874e00caa3ec117171d51ee1978362a8ef51dc5cd54798222045c56754498d22512434a5477825228daa2cd459174551d61928d50a8e7159c0e441958aba0652a38c12915a951be67f86bf0d7a33caa36c129145d51ae35d8cf4a8d3335435f8cdca8cf519c35f86bb1889519e62886c5188d158e2b18565271a19faa32cc450d7e314aa31c30b06c551862568dcea8bf04bc0958990a8bb0cac18f8b80a8b72e7c08b8dfea8b30c746d2545780820722a2ac12d1735514e37086cb0dae39c2a28c01502a1513e36f86d31ce1513618f8325162d512e06c8022a89315f437d54479636308c09089a2a88b04444c45443872227d2a20cb1b022e308aa1fc6c51cd1039e30d80e69843308c6108417183d50f63e6873aa87704a45155439822e2c628b2c03b03aa45941145437801a04eaa1ac53f041a0ab485b54338986197a144c11716710a1e1448489050d31e663c82ad194d04fe0cc8009027d459e006813ea2cb45940ca422d802e14b40ed822d22ce053aa18c2a1267d4e8619a93a0a85f06ac33f50e78b3a1a7a7f5c38708360fe27cfc62b0d861a6a717c4af095a38ba7b6cf6d1f3e3fdc12890e69c6b02340294e1b9c36385420d8e349f2f096c1238fd49edb3db47cb825b1fd53db612282471ed938462138e109c27106420e8e129c23107c2168e109c37105c2118e1aa85b12ec27f861723914a4e35d9292874b0e941c040e7898602d48e780e708d950ae256841b0a294c6625684ed0a29331e3359318997f32fc8c68cc6a8530334198810c8c9b18b42a1864ca5a3107c2c884750d3611dc242851525a20fda23ac82b105a1ecc3ef83f708ea1452a13c4ad085a208aa12cf311fb206f4864423b8be208ea073c635019619740739423874a0dfaa10c53f0a7a30c2a0fc145065240f2a0ec1291465506e0948a48a83304a452151999dfe41968cc8bd49dff045c774c12914893b861508d869dbb3b847fc8fbd02c63b72770cee102ae05bc7744ee19dfe05648204ed78ff61f7276ac4ff0a020e0a5fec50100b118fe211863e82f3300429e8bfc82cf059c0b6816102f23b520b3c16702e6056c770416782ce3b5a7e6cfcd210e40140cc90c69f9b41940cd81ad1f9941967ef81a120c9414e63b812914b5323618d814520a52f9e44d8c8d17ce329aa0bcc83282b04a452e5413895e109ca06541182b605847ec540f934e0494528540d8db64d42a05c117171150260d18fd6a80f42bc85f82451fc9501685090b305924172a01c12d137d4ef60c793bca02f3f4480b819f1fc5500609c82b91ffd4ffe9ff93a5a74a2ab29ffc12d0252259a808d09521aa066480853fd840e41829a7d34f0c9d4fee4e7811316c14fe608b93f7825a261a9fac9eb02262e2a0b3c1671f694ef61008fc0a15304e41008fb4a0e72d949de8b7a9fdb34fc6dc82331b0d3f0e7e19073215206647f65073833e06947ea4fc3a0e6416c0d88fc2a7e704a453953f1918a4fbe094885ea7db316c0948a56a7d727140928a80a7d304b44d853e78dce0daa9f2c139053e3f9a9f0d3e127ca3fbc12f8f66a7cb097412d8f9aa7c343b47c882671fcd3c3e9f08f0f03323cb29f1c11716754f860d1819d1fa93c86790905b035e3f0a9efd39d00d216aa9bbc4f9009603f29a6c699269a4dda9eecac10c0a2b0a6a5cd4b0d7e35328bfc62b22fd4f6e2758514a7b313ac2138514a7af17d423353d596ca18b45aa53d3816e4f4631091cca79f13241fb53cd821a138c24e8410a79702dc8e653c9809e072a3a0c4b90e81470e37691c2a53716741c383b725361a8a9d9d3b3051d4f1e334867a8f5310ec2cf85ec8f4f00b404c463f86ea0e1c27487a922a61e9c3d287990fb20e6431f85148f2f0e1c8cb83990f2e1e9407b9152a78b19ac41143af892612741d753c383623f229e0c2df21e54d1e8c6876b268d4efe35f8b0ea77b08cc5c753bb888e026a9dcc0f305c619a49cf5391863a03149c880f30ed21c9c08053b78c960a54340519982222c023b0c4630ec246629dac12514314ece0ee86a2a7632c040968976a75f08cc5bb5389a46e02cc170823327114eb6558823315851fb62a380250e121fb29d5d25d0eea46329d4c40308954e9e1db83faa74b049409489e0a747285c3618a1c8ffb10941db83870ff94e86033810a87ab10941ea539f84660c748ff939099e339242ca8cf0a73b0cd4033810ca737124424991d2a7330ce43585397866a04328fac50523e94e56334856f0cf94e4e036810aa723031418e9148a71f1b442769340a71b1f1c40f538b8636063c84a53898ec209aa870d0e1035e406a385c72d0e154e1e2ba867ca68318149a053838c0a180c69b4f259e4a) (q (ReplayFast.packedGroup 6 0x314193922697f7346c5fd92e71a1156963029308900710e440155a380b6025a70fc53d0a8630926d9c129156936ae15182b91819369e6d3842d083636ca6d3cda7083e36aa70bce17085a106c7214e179c3e107c70b55a18666544aacfc7c50c8d5676014809aa6431f7c920851508be104c990464985721922acdc4231b9d566694991b1241d565e8aa942aab2b0ccc1b55253870e494aac9c2e70cf9436622190d8ab2304e47f9558f903e56363ef91e2a66712a4999558b888e0eaa973c4b325cd5626222809aab0f187c13b558587020f8aac1c0290305471630191c4ab03111404b557f8f8e1dea8ced19d0cf153a61dd843907cd1f4e2b78ab8843b1f4ca74821d1351050e3948142aafb00b404d557b8082025a978c41525e155e6051920f89e6483a324c5430c9155de20e85ceaaeb49d4324557384220d7aab8c04f013555be25e945ca6a313b42579350a56311e4958471d8ebe1c72ab6c4470bdd556623c95588f7710943dd43ad86e60eb2aaec2b92ab951d61959474aad714fc29e8c1ca9e30dd4a7855699aba0ab460e55679ace0ab461247bb89e20dd429e87baa9e312a4278845ea70753c49c18d40aacb159c2f555639cb211ac6a155618442310aaafc2bd055230323ddc4b30f751fbe37287eea76f18b49db54e7871610f4a73515d805e4572a78c2412706182c72b5249a9e2191a412c42524911eee22f87bb22ae1e6c4038824aabb14fc324555b8f320e62aacc7c52561555e0cc900c8c9718b4154864aaaab00b42a85479876e51e2a7dc4f729f5554eaa98cf304462fc2aa9c2090422310aaa8c6030cf5553e5f88203113553fe33484f729fd553610090be876710f41d9554b8a7a10942e75549876e1eb43bf954788f6204aaa2c09b08060252aa1d30f242d323644f88cf11da323447555418aa20612a9fc2ad1a154b2625492c8aa7b362c1938cf8a9ef0e14a7b553ba77235f299ec337267954e601593ba8f931e8c3e455378ae61742a9ac43d26f154ce016818aaa63156488a53758c56538429f9374aa5f54bc192831d1b1554be6de832b1aa91a4e3738692aa5b12442498298aa570db41b183330ded54a62d8853f02f10e861d0837ea41f12a49075527aa4e2a841578d0eaa4f0aec1518ab28cef199433b51478666451aa92c62d0c56303a6c6c62d1b19548e334866518355436a868a9905722942a90c6370d69547e33486651b7919de33b9292aa3b2a641718abcaa3712a42598e1caa330edc20b859d08ea1a8282bc14520ad545e20b93daa5ab00b496a55158dda0db2a89c6ed06d554462b381caaa1f543c192832d1991543e6de832119f14d563159354aa1b0aec15f8bfea64f4c9c40d550b887e1032a84c7c5228a17d413a5507a11e41ac0d68fd28d2719c434955058b4601ac206516f8a160e2c8b751f9902a46b48fc5503895e13ac3059158a5f31bb497c54ffa9f60b9c0c794feaa030c8c41154fb8cd253ea269c49109a553fe98682d2a9fb0c948bf521586664852a7dc2e7270d36363158d8ca6a7108c9a954f9867201a408554f780b61042984c62d26114566211837522b21452503c423140d53d619b93e6a9e7063c16954f18ace17d434a54ef852a1922a76c53d0a7e2692a75c2ed0c0a19ea9d3c595274d53a63e9821b11350876111821d11354bfe26292fea9ab18142b78678a5033f8465c9066a1bf18b43158d6ca137426c30286031a41426e693860b1bf106262a88188a02f13ac8f14359a02e0d640d8819921350d6686f81a520d10d56248928086a7032ca6a80e8869f0d3c1a98359219d0d3e85f835522250d2e1a58353069a0d64860434b869642cc1aa910886970d3c1a590b0a9cf0e0c1d554e5904e47ec168547988a613c43e14651816a4b7a324c64908ee1942a2ec0cb25ad3b762548edca73f032c14d52a180d610f49505359819a0cec086413789e24d62091c137023e048c4b94137948204dc4af464d855a1932116c16104594b4636492d0a72b13dc9ca538581e64e7a91ec4af2479465e2539196a7030454a3c5255862a517270dce111c35384e20f8e128fff0bec1b4423b849208ea0b5c6310ffd04fe0b5813e997306649c24afb95f22bea3faccb90d324e022f9c6bd0fe9115e25b92548143115c050445588aa17ca3cfc3710f3d0ee61b883b88e1f0dc438754e38d8e538aa6dc2fd29b5469e27491a6859f199416752cb819a4b2a961c4ab25851f5628687d4a9c719ac18894e18c561a72a6fd1e3085a1f743fd85d0a2df11648b7521f8c06487c22f43f788360e1c1fb52218c5648848be4feb876e3faaa6ec2dd2729536e37894d98c321a3aa6bc6f506d953562488298a9a700a42aa54d1a6a6207a8cdc4a509e6180c368919b08c519de413919f0ced533e413919f22f9533617d836ca9970c2c1b554c98c661baca1954c78dd6531619b836a9dbb180c76e54c38986492a06ec0dd094153069f08fa3048a3dc2646c53f191952fe31682a3282713aca0943af875e456aa5ec2ff06d952ee85c907f0362417285cc199034a42e2a5cc72101f952de01584c1075511a625d8468a96b0ccc8c154b3897e4c52a58c61909864932a57d10f04fe413aa56c571031e52ae1039066a58f1ba496d51a7894a145276ec4f3258e118a340cfdf216e095c863416782ce3b72232c4650701) (ReplayFast.packedGroup 6 0x1943868744828314840a0474782ae0502001c73b0e8e000ab40c6c12c39490e1d79242a7270cd49c953e786724f9ab3fc7d7235a331ab3ec18f040e417a99bd33701f959ee01980e0acf359e44b9812b159d59e6096812f12d552866e7812f1c393e767ce825b04a243ba7cecfa5048a3e729b4c9eb26d2273a091c123146e528456749c7938e08841128cd6938f271c11189c2ac2b5854b3c86cb0dc239bab3cce670d9a39d2b3bd6711c121b146fe56718d8e1b7436f8e6aac2b58546ff55b58466051481b558ba9721efa625cc4b0db61b446265391822e2f32625cc4b0daa3142145c0c50515475e5f186bf17c12c5e08b8b16875f475c01595b503060e0c01584c122b60ebc24e958b0aa5475e01581832ce24e44070846106a602d4b39967523ae0bfc08b888110f2225c441862d055a4e3ab3ac11710fd475e0e3857d0c42045c43c889702ce1b442ef91d6ace7045c44a56698da259a29c8d671248e016c015894b01c211841a980b5111e241447a9391122959c601581832ce222b42a98166ace300ac230802b0306154c0b3811710f159be27c84fb1c754d3e257934eacdb1b44302862d26a1535636782f70c0a5352b35c7c52bb159a630293509b0b1b443678d84accf1b6c5ee5665868e0daab31c11716f5553eaa78209042a316ab30c6d10d761b3c73551d38c5618b46874c8d91ea474cb2f88f906724f7c646565d825a4e7441f4c8d89220324074965d11ee5954064939d0052154c64653df8672544a8c3c4af0a7a478c8c38646a3a703248e986ed0672042427286b711ea4f7cb2e565f81921bac31991d2acbb04b441f565b84024072b2cc2ad2caf05141009028aa5304b44ea4d4f88b202ea697c6c50da2353a0bcd52902f2150c697565586620a4ab29c4ef284d488e07980c5063a04020dcc6710dca1cd20d9c1b90365444625e9222a1db316c08b8b2a84af44447f790f704ae43b2888d6532016091488856538486092c7fe53c184664f02b28c233053e40d2b27c29f028a08cc81a43fd8f5a46b41fe562186620d9a0fac14503e95096037840c9ed3130c32d44698c4a11a43104f43802e076c0a74f319fae3fe40b08fb6837f3da412a8ffc837306fc0dc81ad035e3d0a0dcc1bf1e6a06e4a1241bf837606f40d88f30836706ccb108f0d037e5092b10c1b52c4106ce7f08f170366401ab26c631051d536618094d8ac97141427592f6ac9313fc338868c9f633ec4890825b2035591e18b932e9a1318b41568d0887e311ec1f887c287fb0ff41fd84852555591624e8106a3e7168caff43ff8d4247cc1ff564381920432acfc6330dd24bba9c7c4af271d492629e92488cef13b4257862b0d9e4a4c4118677105216e4acf564199b61b5466b4d679ada1b246b3563f920258f6065963b8c6a0a62b14d151086a07dc14d5611ac221b64b14563989da1b54ac953a788324e9aa6ec6d729b91936259864c8d670cdc359536f894a4dbaafbc4a52bed546e257951a826f129c09b5637811a00ca1cec4b307390f9627483e48ac715742b1480b89fe202ab1ac029116558ce01488aca84f1b24a13540d895e503294dc4152535163e1b8858ea623141c98854dd89ee537299ec6330dd64cf2b18c61708cd58be25d86f10c2e477ab16c9fd0dc2287ab15d62b0d9a1b84511562b94021b244fd560fac1e2c42159c2b3054235aab14ce0b0d9a39e2b13c58d2bfd58968f18ac6ac471504a6f5621836e3c4ab0fc19f0cf95876332867cac371694aff56198a960612b0bce0b0daa3812b0ace0d0d923812b09d6131c1e1b5470456138d921afc70356119c1a1afc7054d49943e1b545124d479a8e353c36a8d489a8f1b2435f8d46ac1f1b2435f8b088fc70aac3f155e7961e1b245835497abce1b54a4b55e79ce61b2473c55c7abce571c6e955e7885a579a359c6ed0d6558362b8867cac1712ec8e756098a4a1c0a3e5c5fd0c1a1f2ab03c6f506c91826304870293730dd44dc560589da4862b01c4c124fd1fae2cf87ea93eb580c4fa84331ba5172629e85c8ac0710bc21689faac0313b48be55ff80d657f621c95fb8776103234ac5810d294c263059308abf3455433e55f789d2117aac9c6690ae2564a992c3bb086e0f9a3f5c3bb264910261ed83d708111e3e3c787eaaa6f087ca9b55f5831e57ce103906aabe315c410f85d0abdf180c3234435877610d498155ed87761f5298ec43f263956ce1c595b2a3e314048f855eb827208647ef55c7885a571aaf4c53d29bd5726ae48826a60f4c1c23155e7883e3732af2c0bb01c11eee30587baabc701ac0ff47e7841a1f9aaf0c2f326ed577e2a182b90c9d54662759518a41712bc274860b24165572aeec66b24c5576e17288beabb314fc92b55d78bea504aaeac2e501f9574e33886e5235157460558462ab9f010404d47ef8ce21fbaae6c02d2b69572e21684271b9557268fd82d2ab8f106c6f555c5884633320f9c75103e5570e05180daab8302340e255bfa4ea4792adec62d23c94b4e24892d2ab77032c14c52738a7a49caadcc04f012d498e3159262ab6f1404027858129d1026e04a809b00b6104c1fc5575844614fcaba55b5888655c2ad9c06b0b46103aad8c57f039956be3108466a9ab5574403919f29a956b615c91e8ab570e1c20a839aab53032c90655a7822a489e08b89269a13)))) (q (q (ReplayFast.packedGroup 6 0x32a46518ca50d7a327c35c8a650cb215249749231292222fc38b803719051c5e35c96fb117d00de5338c8b096a226c0108c7705560c7c38b8335273a00dc77e471791360aac0608c5b0fc61da438b95c304ed299675e8ca309f60474652866514ce524445f8ca90d7217d4a518125166e26dc1b5836d06160cd419882d719060c2462d8c7701e2186c137863114ca3264ae880ab0f6a1dcc8d682d32d8e1a8c0f48c9503ae01a47a44ebd9d7a22fc9148ebd117e04743669424a3bb02dc8ee4ebda94a09ec08e8ebd27de5c12a54c329063e315aa52d053294a5bbcb7394a8adf70cc41b554a5adde31dcb738b36a713045c59752678c160a8c9c4411d918a047493394a5117d5bbe08b88c4823b047446554a5a7ce5c4275ec6b923d921ee17e9208823b3af4339970310f65bec36896ef023a22fc35c939b86720daa43dcebd0db222fc31997030d7221ec32f939b1dbf045ca52487b9d7a1b6445f86d50c665c0cb8686b910be5c6c46388b710f646cc2a58339118200d476f889aae37045c75e56eda736197a75ed70314ce5bb435c836b06722cdcb818ebcae3341040b69028ae075c0c4625717894e118ab8ac1631dc95c4e08989b6ae075c4c3399702ae271b6445f965f2e23045c43d570f81464beab86c8c50daa1b6445f96df118d5c2e8158f5b03c6417ab84d01d20560b1c8135707a6161a32b82d32318d126ee09689baa487111c92152c586721acc8e384e5258947fe8ff8286ae07231446486d111955c06086810b093e13949cc56f3ade62322b7fc7772dfb1d9c143530388764c0ab7dca6714da1b4453556f9822e3282b7bc4b927955bd609289b6a3830c348e0520584664812991cca514ce31dca188c82995b028c9a24ca9995232b465286bb194532b636886c5195932a6650932319515bce46286c511995bc60948a6aaddf1b643698ca0a923524436c86c119495bb609388bea84b04d4537411d823a2cea032c24900c901d6a128074add7335c67986df0db21b3467d8cfd25ba33fab74cbf517da1b645f843a187b20e822fdc4bd23911516296854488ab00a48a642358c5a17ec11a8454a39b17d425d91ccadcf0cc4b72c6b906d55b8e37a836aa8e751cc33e55cf824a2a6295dd2cb09ca4aea9acc06726b1454e1c383b72b9e454ab70c02901295b7e19b9512a8ab51548d353618cd64d82b6ec6312db105f60a2817cadb71d9c91c52878c0618ac943538789f60be49c356d9a85616743eb87ad235a4aae95583f6adaf0c8ca7956d58976186c92556d389ea5742b05c61b2c150ec62a783b0ada31674351521ba43603f29cbc0c9272d5b3e30d9110ad9b0c8cb65c82723f653cab64c4bf24fd577627584172bb95b1e191859d0cd61a8a95ec5010b024af21d8c4bf07615b1620185acad871b0c3628c42a8971b2435e8c46a87b01fca254545829e50f42a256c18d8e18ac35056bf89fa0dec1f046b7a26a423c0f29050821f0cfc03686b709c21394208849d021d4b2630592c8a40f13cc3019206ad7b289c35f8a18ad7727e435f8a00ad7300bc8ad56b7834e071445f5617ac2e1b4436d8e06ad6b182c15d92c8a94b529451656b184660a8487156af85fa5566378836ca9d75ac4b5752998192041a263c6690c0a0bb415a82330c5a556426394eb2682205423c9298aab318b416892012ab21dda5bccb63171a08cc5bc421d843a22fcb5a8c25043e268ab5ac217043227eab59d6b116c95abeb578b66ad635ac45f0860f17995ac6302860b179d5abe3018b5ead5b06ac7e056aba136382c6fb860f1a495aa606580c906815a9e1ed8ef6992f164c2ce8c96a00f11141d04cb9a00e422465c905ea00f3f64803819f1f8d5a960349428a4f7180c778927b241d5a8e0239336ad43444c806815720a15a7e08989c4ad3b00bc230416382de058c7dc569b8d7a33da131c2631fcd093e12782569fd35a6c124825d1fd15a6e7f9825321c55a665a5811115014c562619314a2cf149c0de916690271eb48d68813090a1a6ab4bc6c90c56461ab4ac635052d583627d82f92c195a4e378925aad2302ec8da568fa31e4e52b46c32305ce1dd4995568b85f60d8ab44c33506c54f6e256842329f645568aa93daad0f0cc41b1539f8c6a4e7ab42c32f06d559de0649671817646faa72c23329ca4632b25c5f50ace09d4051945701f953ce07882e529e50b9e33482e729e5585633482e901e20b42b09d0bf06c242ca95ac665256957762ce83b708ea439aa6cc57d0dde5362aedc7352a871394965545f8bea09da9c7c62d271d4c3e334930f0cf50b8e334823305c6550aa2ac3fd0fad4d4687c900d048a444a8c2d1852319402e33286bd0d353fbe06681089f530c8caee4f93882e4f6cb2587d69ee30b6caed46b58c661ad2237c46f239a0f7425c837e9ecf584c6fe8e030d7a38024c4d6152ce259dc36d86c31c0509962bf83ea84c309841328cf50da63352132c6d90da23362130cd0119ee1b7c66d42558da24d42126c24d022a044c08b89f8849b517ca2a8988849709341308f9304c6092c7cd424d9ece093480582551fd1093612682651fdd3d9e7b38f6b049e3dc27c9c2611f26094c7d4426184ce098412890f6ad072c1458187458d762c02386c6d10d8a2c4228dc51b0d8a1b44514451b943a1aec50d40658be208f201dc03b0a36) (ReplayFast.packedGroup 6 0x159c9e44795a99a583462d44f184ea0cd419c8cf904ea0cd4664889d0662330c67b88d90d7250c48f68cb6891710541c3845309e20dd43ce87c109161e943ca87b31901236613a83351992227413a8331066a0c2c46c8cc319ee48a4b578cb691b319ac44e827506620cd41858cc319ea33dc318918d24520abc25b8829196e498c3e282fd0a6a0db43798cf323ca14fc66f953317e1227613a889d066a2a0213ac89d066a0ce418588d904ea295c0948a75151229c435f956494af09d446c8503113a0cd419c830b025229d45448a8714e219ac27780f124ba0b84ab2877b0d921b1438f8a83150a482417f91dd006e29fc22980b30f8e03f49bb83b5008247c453d427591b2227419a8339061609d41b082fd14f20bec09484ed05ae29d45448a570cd21afc38280f1104e47ec8cf88d785a619f40cf81a51fc909d646b889d066a29e446c889d066a0ce418584ed1d4604a453a8a890cd21c14413871b23f6467c07882e91de20b4c33e85f50ace09d405180fd008206ac0e58a5694f304a45434a4b94961b143688d049497340c35f8d0091af556444e83352412235c80f889d066a0ce452588d906da1ae444e8335061612bc31684ef025229d4541866b284e208c53c8413083e00b49728a7c91af4824aac88d6949704a454448d791b2227419a83390616407c5258c570d8a235a80fc1291509292e0948a4a98af12bc156812914ea2a24541866b26e9236644e8331066a4fca46bc6d10db6341443d8cfe913b315c46c80c9241a2274198833506720c2c47488d111a6235c318866b094e13d462f8823284e1afc471887b11cd31e635d928698af22741988335067223a446888d3119e31e447284a918ad31e644e8c6d88b659da62bcc57231a47dc984489d866a23740648331066a12f496b80e5016a2344469889d2646233a46dc7772326118a46ccc5f01920cd490688d911ae106c46d48d9882603249068331066a0ce41858069020e03b4271840b081a123c2c692d701ca028c47488d111a6235c46f86310cd6108c27786a311b2025c4138041009e1c6caea811c98bf0cd446f4c5d8afe17aa62cd431196d315e36288de918f019c0fc48c1828a40f245bc067066a07e208ed3f1113600dc064939d118e047437a88c1116e05147df88cd82d240ca460c89b006e411c0a288b6823b231c064939d113600dc90688b7028a233408e88c90a862302466c2ad1191047608e901f208e40a42ec81d72085231e62b80c9273a226c01b88c7241a15645f388cd18ba316c62f8c5909da10b43168c6b855a4d3a466c89b028a09ec8208c79041a40c2463cc570192597c9ce88cd2952032490686310cca231446388c109da509a62bc0c9273a226c01b88cb27ce2334ae194a918ae1bc49068c6d18d61554717854118fe55946314e2fa202447413f905898db1554b494c57913600dc13d8c6d08d648345f38c57193e31746428ca718f238bc7d44c57a95218c401b8c570cd6463441487c52b563284b298c8eab57546c92b4c579906315c6438c7f085a1f9a636d4a9006e56ac63684af055a31ac29f95d924c6201433591ad02d6315a635c03718d655946424c6d806e321cab28c6cac17032422a55c3ab86232c93488cd006e582ca54964302522974ab2887b14b1590ea5488cb10f656aab05c8cb0de61c5aae8c12914b1570e46592690de6233406491ed273a22e4a5480372aca22f2ad5c037190631a4ab2c0f10cd60b84a7255218de65bea99ac59528560e1c99a5455883e1644a2a5519863e48a2a52c54b0bdd48a63189229231952461949518a84b20ac3d992f0a79f14f493153b78c2e1a429c6c387083a16449e78f9ea5db02a427a96b4a16f055c85b522d8c6a4bb2914c76b2377030411991baa29b02d423650b5867e41f60339642a07f02d4b0543b189360ec2817c0c9005e4532803d38d27293fde0648109020e019c1a14ca38952180c9db4c81ab56006c8a94c6f8c620ca494d4c61819a18d48ec444f867a548208ed07d216e074482040378d72047401b88c5089e40bc261903f1ed248c431a8ff7190231bc63e926925ae226c14f8efd028a31849ce8ca899033fdc81780370d7240fc918865909864b5c9068555216a40bc01b86b9207e3da431a8659098648c47fb88c50d9a22fc96b889b241a328c1b5830b24523204a16930b200e48b445d88bd0b1a3eea640cc7519024c8e14f82332ca23f9c0aa90a0a4531ae401b902f207e48c48df844f08b602ea85ac44f11713fde7fb883aa08b04b44254c89825a20ea4d9cc89136a108c4d950358a9240d281fcca3205e185c2fa844f006e047446688c3117202ec8ca8037118a40bc059936f0f6a1dcc08b8b3124ba58f45975035898650cc24d86590752185c1c1502f823a5bca7fbc12d1189113e7fb9268874f0e9c2274ff78d7247b46514fbb8c6219ac92e87750d453d26b898b369dfb41147db82532069328e65188c49de713ccb8b4ed98b1a559275ecebd216a40fc0aa8ff69d7b3af47ee815d1f753af60ab8169205d328e65188ca9953045c59e4ca3823a1afc4664a6d825a26f2532c75d04d500de01b8ebd023a04a453247e381821f8a532ca6f0d7e29b23b4cef31dc6055476c4717866a0daa01bcebd023a299ca48803718d2044459b8717264500de533803702222cda01bc11d1d7a)) (q (ReplayFast.packedGroup 6 0x3a62040c459074a0e0473e838f002a0202013c7330f9a1cc4384815708b20a0c75481d91d560e941c08e7d071e002400a80d9004d0a0e22c83d90705076622c916b1d5a14b42dc8547071e0e020a0c15708b205043a3813d002600347538e7f22d63ab40d88e988283055c22c81d88003055c22c8f3500021cdc395814103b314ac2938ea71d5a45ac73f9437035e3a620a0c0010e721dc439b872b1e6a3a94141815708b21d1c0088e85069a0b0406880b880033cd4752828302ae11640ec875b0e52000494681511d56145c3a3801300123a9c1d28e7c8003055c22c8001002a1d1c0a08e7d0a563aac1d28ea69e6b091474e41d99d4a0a0c0ab8f3503b2053279acea50506055c28e8e9d047a00140a581d983b23a62794c5df1e2f3c2c78b8f3520623f8278bcf0d20625ab2786cf1f034a3c32785cf0b035e06dc0ce8fce9e17385478b81991e5138560cf81b11e15236621784331c29096631d88d904ae1b1435d8e0084af236436686c70d8239b2127c24f1fd2095a127c24f04b102060408024aca35944107822719e559464e28211142d591eb218acf024a27e2b21c1272cf11e563ca96431fae06747e25643835e068c82e54f1a35a4a92263c60329e100ee0f4803a89031b4c26343f189020fc233bc6650ced461e36d9186937310944dc520b8db6482aabac6dd2ae9487e279921ea7c313ec9f052af8d864aba7ddc31f1f754b1637692c4ac0b0ce4b8056018da258129c7c2a3271d43ae365964689d713ac87555ef89565b4a952c6bb254957a6277966eabbf083c10288be86a70d4c05e5321894a4c824dcc4a913714c1e2549306aaeb0af4aba55498a0a552290fc4a9243d202e25e880aaa6f12ccaef442b885654daaeac6db2bd156c602795b0a8eb1afcb00531b89e64c6a18cc31928e93b5e2e78ed7234d573e2de867eab872cfc08b8cb6a95311048d5c6f5235542de08b8d42a0cf0bf447e5031837a068c8334fb7824a3eda7efcfdf142e049457f4fdf9fbe04b44ba4fdf826652a27decb09025239a253cca7919ed3ede0948a1a9e6304a44db49659e62273c09489649e6304b4ae741778caa05960bb90b71e6205740b28fde82ef05dcb8c816902e240c20bbcfb71f6a05dc7de50b782aa056c85b55ab8c62509aab2c125025228324b7cae5025a25baa80ca67298304b44b054a98252285aa49c9af134e1afc4d6547797922f5c3018bd4973f2e845cc8603173d4e069c0949328ed4ad636b83172569043e2d2810ea89f130c9675409894a1ef29c6c7b110524e329f9c59d062e1a828d1c7d70a29204e17891a288eb13ac1db847510261a6c3eb84770a294b4627583b70cca4b429f8c5910c621a6a955c59125554f861789680a7931afc1fe5375a31e19f29aac62b25314c2629a9262a5cb03249ce52a98cd60c7c4115299895e19ac3629500a50f063c927525986724a2a927c1452cb5471e8429063035a3f2a470d6c311c147168e391c4a453180c40b51c7852a4cca803c6690a0a0edc803517b80ce4a62132c445009e09928acc4bd259d446620a83b7070e4bc488c83f8a29b0ab48a2c60326660a54778511983da077c0f4901ca20302ac93d48178cf6467c40b50eb894a4562836c2fd29ad3e46375939a9c1f0a841198f90837f383c9f0824904a606fa82cc22f06d5415619b8364990332047ed8fc9033a3c52821d05504fe446281ec033259d098e1a3836284b3095c12c82631fd1096612b82591fd1407e37a92ee8d6b1bac35a4ffd9fce42840cc906c9e670ba49ca4f2f854a088c1af4f238cd6164434f4f1d8c661ba48e34f118c363c4215fc2bf043242c2788c4bd2299383e9f094c1048e09447fe4df18d7e4eaa26cc4dd09b21282681c4ad249d320664081af03464182640cf3303323c9a62fc12d1445316608b8be298af04b45134a7f9be2165466e4a57825a280246cc8d92c2239ba470cc4f0db6312246cd44f1c1e1b4470142c9a0fe0b2487548d78bea09ca44ec4a70a7a57ba3cacf2f1e220664791478b81fa45ec94947598d764d5239dc6bb2526180c9544713816a4842117c22f18bd19d632c92e90bcf152401944f1825a258a117c12d066a08bc41e448b9e3a3cbc0ab8f0c84eb196492c85e6845f0cc419a8339061609d444e84f11986332467c8795045e33d462c8cc90e761bd431885070cd60304a66836d0cea1e2c38988270d4616343ac86590bda186c223843f088a33a466f8ce519c212ac24547598182152c2a48bf119be0aac01084b501b6028c055875904ed1e2e07884fb05ae316c38d91fb233e0b4c33f85f525d22fc41558277014603f40ce94088ceb316c3188cc90cd6159c33a857519c211142f785eb0a92163466f86a3096a209c8ab96d306b21d6630d8ce88e771bd43359229231a32dc41391fb233e53341b68c5b05ae13ec07888d6845f1e5419c833504ea33e4664866b113a0cc466180c111c213c418584b7055e1aeca70926326aa209c4148cb723f6467c3e287150ece4514b2686010bee14b427d82e901e219f416985670aba1c1c39d87590f16036c051822f06c25422117c535055e16c403c83492ada0db466f961325ce08ba3cac33504ea33cc13a833519920cc4661833919f213c435e918d104e467c44e830b245232dc335879506c213ec174960d272a19f462d8ce10f3b) (q (ReplayFast.packedGroup 6 0xc140a5834d05d20504272856104665ac487182a315a515869c092cb154a04a46b2445d8ac2135433881dd014612f42dc830502960d340a0845d049a516c2e295a71735184e0e388be8b8b181417481170da258049c781d910362db402087c528ba2c6c324955d172a54e45ce445d85d21394965928b0d4e1aac19f845d12561b449c786b7197511766b28cd5046611722b0c5b90ce20c140a5834d05d2050427286632d56189c2e292cb25161a9c87b91370ac208cc3688d648b8b516cad38b99173602cc8cd45b9828223ba2b0cd25046635a22a3c6cf24310d360a0834d121914ce0948abe8a6304445c5434d869a245224cc12513d5125608989ea869b052c1a68533025214c417b84fb09ca198c30286d1093219ec92c84948a63045c2984533822e04a4441965f10cd14c62728ac124b22e3a1a6c4e5069a2a3492c8b57022e344a28ec1171229136eac78b8289a3044455e449985ee13ec27286630c0a04a4257867b022e206c51a87c5259656945514495a96a206c3e2947d095e5694246c11716d509d640a8274889f032c31b829888071bac1b542dd85424d12001c70700050ace965938083af165487e415184660a8c872414b89ca0acc20192590566100c06484e5029605440a086711b460b84182840305ba113c6b5823321ea123419f81d719b51236201814d0565100e2018671129d117687a81d7a146075c8374451825a265a201c671071f045c44b42b3871e04a4159838f0ce20f360888bd685670e3c0a881410ce20f341828da305c219c46d184e5259635ac159808a879b054416e838f025219c4272866306721ad46dd8e6d05c203c415d83cd27424b2c0848a791b1202fc18d83d9846618b490043cd8ce23eda1c7c2dd02a2050433884e515862b541e68a4706721ad45818b0d07b22ac41c78765025a04244bc80bf2742452418d8a86871f19c456183cd148e2c0c272866323f60e3c8f343d98ce20f34aa18a46879b19c4a4243a3822e291a1c7c31b150e4e841c1c12d12f10bb6b1e890885bb1aac16e86a506d50b7616e86ab028219c42728ad505da4a2c5d042ed828219c408b8e0085bb04a435286ab028219c41b58e00854f013c2c2428380d258120a8c67109ca0a0c0a88b6725162a7c0948d40850719c40a08d2706722d9c0a8c671022e35020a0c671028205440978d4082a313941c182a702a21a9c94541518ce20d24182814105e20b740a882a7050604bc65b8d131a160cfc186912685071b5c36c86d31a7a32dc78e8d3e82a30e0c16e814105e219c41a48305071e0a0c272928b05da054435386b6871f1b4c36c86d702820b741c182f10ce20d241828d3d1a1634fcacf8bff028a082481543838282049c0978a98869b04a468942ed861e0c4c68342dd89ca4b2c153c141050704bc08a8b6084b3071411dc1a7006d056e42e854b10e105063388349060a05040ad823b0506139496582ed0cc604bc12c82a725161aac19f8cf51b72361c7f6829d23ce43d406b96fe854f0d2415390e3024e2b041198aae84b30bb436982b506961a9c889423b828219c41a48305050603fc11d8258850704bc08a823b1715096609384e525960bb4097812b1aaa2af44f5829d2516582c19f8c151992095e0a2903a84770504176867106920c14272823d2596049c097823b23824a2c556423b825e0bb4353823b09ca4b2c1198904847b04bc447423ba1f20d7485141dd897a4f420ecc4fb01e2486c778416182522dda0adc30b0ce20d24182834a829b13949454141828205320a8c6ab0d4a449a0a6c671025e04545eb4141828219c40978dba828304bc27292cb0ce20bac1a48305028208cc6c4414189ca4b2c33881411b11052e3538108828319c4331829d061a479c87887770d560cfc3b390f5050e33dc06bc1e520dd027e3b98780813b0a7416e808b8466438a040c0bd262501fe33480f12afe0b4a013c161004d01960c28165113500060008e8a804f14b47a140258a42056c29685468047024c0e440178bc21552000c0011d3d001612c82572c2237fa000ce951e6a055c22c81410e621c24000852b0a4e14a42908ea71d5a3ac4755916b074a39fc73e800d002a01fc0128023071e035c2328e848003000413f8e9c8003019473f8141004e3a9c00987310e121ca43ad87f10002055c0408017000a39f400a9451029614bc757808b1d06076c74c408b9cfa3a9c0458e991cfa137c0c1809d2396100c2ed85ad2596021c4cf409d9cfa3a9c24a848d1d520eac1c980891349022e03c808f004a0e4c7544005802e3a6400281db011602347414005829a052c28e8005047a3a72045c4970932076c0ee8e831d5e01cc20182991d52022c4204017839e05340a5852f002e3abc0fb8e828103125c24c8299030a2282032c141004e3a9c00987310e5e2004394875b0fe200040ab80fb0f263a840328eb1010203dc742408184de353a032cea1061639ec228849709320a6474e827f00ca17c411d809d000a027c0a8814b0a5e14cc0e780810a623abc22e87a10ef60b4c33485611d660d848b4408186f20f141e686150c2619a431e86450f91009e3988709004e39fc22c808103b239f41d1838083b300340ab8015287902060138e7f001a055c7548e7f0e661f34398870909b6116426880811d5614b40ec838f2b0a0df20ecc5470b8a) (ReplayFast.packedGroup 6 0x13b428191950146228c17480f1114222ac18f918d0c62114c2528827105a208c38d9157233e1f0c3ef80fd0cfa0ed41e180410ace0f944544c339816228c45a88a11be2227a616c8a11732302c2578c2d18664e3c44f4c3398122fe460d8c2f854647a2616d5231146549445080c90e261b4461684c10f720394051927b208930b66168603115530b617484af0da213b47788817102a207c8d687df2482463428a8c411a4a30d2605cb99197622b460588a30192597c19c810d116232349c788a09817597c45888a301921c4c33482e918160394051919b1155302e06487130ce6597c62584fb067204342608c2f1de230b440f862d0fbe302c8f18906985f19cc62586031dce30bc8f187d9233e58e4b45889a985b0ba433484af09f63bc440b812d103e1f7c9208515185a30f46198d25872257da616d18729da107c0348c2c99774f7c5ccc85d10f12c6e059846295f71df43df4af9a3f6585251fc2fb20a9217608b88ac90030b9c2b88773102a19fa3f8c43d0b551f3607882e28ccf01a404b41338cce4b8c33e4131845e4a2a091d2d91371046e122824920350466091811b026204cc08c8b9a8263048c098811a8f4309cc05e47938f261e847e481ab1e291e860de81a51e4d1e4e7a2900f034642423b8c7710f2642b41228fe28f2709741248fd48ee342f47eb8253214104d6104835e8237048ca22813502362642292c525001e0dda1f3c50107cd1cce3998cd519e61b7467a47658dae33da3a3c6e111bd1ce625d84a08e6f041425047338e66335c36f8cfa8e671b6c3708cd88e6312fc1d5472fac821b643708cfc8e532bec57c84a509562c022e2c6d50b890d360e38cb9006d052e0a594c701ad0136026815b009a035c0a584e5069a04a408b885927421c2e0968834869b013443780a9069a035c02680b702960cdc149870a84eb0444437414b81ae052c0b0c3330525052e026814b02b70584431414b809a02dc0ad814b069a09d443780a90e17383c482427581e213ec33184d5025209d4438886110ca21b436a831b271e0b8c8e6887284eb04a430780b328124dbc36a87b51506241c3b982748e1304445bb45bb8b762902353c31b169516f6094811117a511a608e905282b7035c376939b02b509d618d91e682c304a447a415b88d201341a6814b02b6058413a81110252223a13ac275148229149c78a3284eb466408b93b91559058602686a482b7058406b8469009a0d340a584bb0d4a4cf417480f104ea04440ad4275a67a18cc376865f0a9616f4440415b82b64b820b0c0d708d21bb4026814b069a0ba407884fb0cc602f4353933d0d4a1c240b08a3f146628bc0ad80b304660c6c8f38f950ee61aac13a41618152383c0b0470982224cf417480f102b61bb433886250cb1056e2d8866302b621844328707853e1ade119863c8d4f19c431381bf0d4b218c088887e8c6f04442ddc117022625ca234d5a101ad0ace0928990809b11a402641dd825a2652026c14b069a035c2729259009a077415981170b764e3c31b88948c7b0c6c0a291fe8c6f1bb427292590c664cf497785bd90f2593c43e45bb822e139492c888088d3035cad0804c83bb23d406b804d09aa139492c834d029619c423480a3016616ec0ee95a10d4916ee3768633267a4bbc13688df2c9e22b2234c0d709ca4964447804d01ae052c1a682e90cc611a49c2831d23ce1ddc3af894b0dda18cca6192ef0bea4d1414f88ac88d3035c02686ed2b2a24121d0d4ef1de109b6b1e8904809b035c0a5834d0cc60acc31e89470d4e1baca6185f5296a1adc1368637009909b6a5a86b70ce2530c2fa94c909aa198c13680a308d2241405182e901e213ec119831d01ee0b443b988150cfe16ec2de8f6d07423cb235bc4e524b2223a136d4c30bea198c026c90500730ba407884fb04660c7408982d10eee1dec3b9875f0e3e1c9c40a826d04d603f4911867f001a06f414f80390ade459c385804c8d4f052c1a680d7056618f44a384d509ca496417480f109f619c433194b50d4e077405186b70d9e3fb46c38bd5063a044c1688a190eee1dec3af87670e3e1c9c07e92230082016cb708c45053e0a1c134814502aa33d419b90a48d6f028c17480f109f61adc7f68d8717aa0c7408982d114321dec3b9871f0e4e205407e92232b26010402d8ca12dc20ebc62285591c520a7c2a090e88d6f13ec302854710361d7c35b8b7705464d1235bd3b912091a9e31386a50c1e02cc35386cf24f51a9e17480f11fda361c5ea90f7063a044c18482d114320ebc3bb8e2923263bca352ce552a762f2231ec4e501ae496408b889302960d3406b82b3022e139492c863d296a22049c788948c8b478c5b7463d82961b541a680d70566045c27292590cc61baca6185f5296a3bc440a87731102532c8f3463781463e747ff82471fe117162139155272916e608b8b5888bb04b44c142b381ae23d408b84e524b221fa0a6c11716c50506733890727722f4a06bc45d05660504b1f85b9056619c4182814b069a0ba40a082330b8a0534355833f21ea40dc06b88d48b8b05042b0d22711090ace2b0814109ca17141598aa48b8b15840a084e5270204a49658d648ac30d342b08671060a052c17481410b8a185609488688b8b5ac456745618282171222ec14108ba15842e2ca8f0252348a2b0c45d0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4ca0e8b7684bf18ac07881a5289a2c84096897d28760b5cad48b1d1e2e010412f4f6d85262dea7b2c42d269d3c663788b8f0d120d847b2829316d60a8c78c4f658d0e1dc27b1c12914693cde46986890dce1bc41b086f30d0e1ae416b8f171e6e03c47b18f65169a3e145ed4f659ec603c49d580411d522d3c5a08b4b0c5604b44c0825f168a56a4a36425f89de10b429e91e3230e4d3c3ec825f0e3603f27b1c1171de6399c7548cf49e6f220c08b950f03393c2ea878b8a91a71a2437883610de61a1c17f8f0b11a63a860288f1691a722dc4698f6306523a8479b8207033e36fc15190789ec70a4c47f4f0b86c21a2437986870d723c2c7b1832303393d8e9d5829311a13c2e9d58f0b1e870a4c4834f0ba7560a4c4638771043e2102779c0f3064a0532753d4bb1de650123bad4bb1e323f5a0d7c18f064641820d2c2b9027208647eb414d8cd605343ba917e829b3d0c169410981a61bcc17e81a5029a04240d2cf6d01a60bf45b0832506c21a240cecea70349042606982fd0d4a3c2c7b6811709de067454b866b0d92042418583231e8a570c5aa95a906d606bc37891e316ca1f5c31587ad235a1a6c955858d2bc62d72084c2fd01a6067454b86c91eda19ac27781170d4a3c2c07882d702121bc45b2862b095e3dbca1388232b8606bc20f802b2a6a2d720cec11701a60bf47b691ef29ea2d54ae1818f040e416c82e827f2039042608b80d305fa3db43648109198e4634ae1968516a904263648f6d0cd613bc08b80d305fa1a9478580f105ae209c416871b23f61f7ca7982d323c6570c0d7802b01c254d4051810926ee03f420f8b5b033a4362785d3fb08bb045c22e4ed38d924f62686cb5f022e34da54bd0b716d116e65ad81171a6506be2dc8d2c821334d408b8b5c81a73db416b82fd27ce04240698ed3066a2a5c0d781291a7d06be7b680f105ae0bf49f3810901a63b4c19a8a97045e063c198830b23a606bc7b78f0b1a1a0abc82e41afa7ce0bf40d74f0ba3a603c43358f6f29e634343bb91fb01820abc3b3882727653b4e769810905fa231c4b24ed381a604249f38f6d05fa0b5c54b8ed31e1604a465b4f0b831e0c8c8308207025234f4784c6f306d53b4e16b82fd1eda042406993e7035e2a5e54c8aa114e22a74078862b0d8a3dba0d7c1291a85034e0d782fd02123d9405e93e71eda0b5c47c830b045e0cc40c780d31542063c05e8965152e034e76980d301aa3bb2769ced301b23dea54bc66b0a0e2a6454b8a8b01e213bca7984530c621dec8fd8f6f0f8e209c36483b50d465b1c54d858d152a343e034950a835f0bf408493e7035e350c0948aa0835f3db433581091eca1bc417e82d706d60c2c1178d0f031e02f469b8a9901e253cc27a80ab0ef63ddc7b1871f035e03f2687c2fd05fe04243788f65017a0dac1178f6d031e343c3648f091eee144c4b29063012603dc78f4f0985fa0bfc08486f11eca02f41b5822f1eda063c6878f0b1ec6144c4b28f7f035e024c7844f0b8de20dac117820105fa0bfc0848f65017a3db40c78d0f1e1601440498f730362144c7e54f0b8de20bf43ca8f0b01aa1a2c54d92e914993dce04980590a2641ec84b80d50af62a6a687d0811fa641ac7c181af0362081c06a8f2b213a2a6c2bd805882134f9c7b682fd05ae04243789195289e028c47c830b045e0cc40c78d0f0cd63e2c7b98fd320d6342c0d780f109de4cdca794d0f9a86343ca948029249e301a7c5c8f9066208bc8ca86f10176185c47a88eb0d92493c47b92e9113d23e6378836a82130bf408488f927ce419a47cc8f90d8a23d2686cd0b1a1e1b146864109a7ce3db417e82d7021208bc1988f731a1e34347c3c0f11f0b18ac7b74f73845e0d847b94f8181e23dba7b9c18f2102409413f9074821303249f38f6d05fa0b5c08480ed11fa23d447c862b1ede59744674f6f8cd6063c19195c926553db617e88ec9ecb0bf48ee4f45863e0cac5ab4f439d42067c79bd0fb222e092489e4f358332067c80c4f2d833206bc79541a39fca41ac0d18f369e1b174c2d441bd9e1a06f4b564caf9e5a32c418f8cae9e5b0c8c1948d06834b06947ed4f19a9763bca78acf19033a3f42779cfc5033e3fea74ac19903623a52773c55f000d3ace0178eb18a9e0632757cf651d5b3dbc0cf8f6284b73ab412d8f8704a2428212dc25b048a3e12756cfd71f2e3d920d2d0d1034a4182755cf1b1fca06747e94e8b83323a2a133cfb104ce097412f8f7284cf3e941338ffe9d53063c19193fc9d433a848594ea79d4e403c0cc90909d4f067c9e14ea5a166445c0d88ff49d43434c12490a49d3f0c948084e9d831e081c7bb4e998986477a74ad07f048a3f0a745ce8b04b63ddc0d28f8a9d1742e482e4e859f023ddc0d88f629d070c7c39d4e7f8c5a461a73ec6eb0ffe052a73dc0b501c1349636a960e99771af44544c4b86461cea470c8e1116130f629480110e0530ce33294cf29c11a5628086949817302c619897c983710cca68412182422c9a5f5c0f1261d2fa660d8be917d60c7c5fb4c1b98360c8c18d8c0e983730241948c1a829718cc0a586b0986704b45904c2d8daa3152605c113022e269a355c4e10d561042455c4fd097647223f4c4430b020faa291c5230fd122a68c683e585d25a3a1e1cc2d1816548c5cc8c33116a22c435f80c90e26) (ReplayFast.packedGroup 6 0x22e436486bf1cb93d7e18d94f29e9f15eca6d494192821b444a14f09865e3c22790c6f52d093c5697290449e1f018c9294ef98d9205aa779c57b0a023a3e2228e8e9d2b10b49bf4e8b828a0ab48234e0f842e383a742c2011c1f0ab48584d4f966a349e096884b088600acab84d11822e2f3c3688bcc9973045c5e84c67822e2f3a632c1171795318e2ce92a487fb107c1fe49098b3a107c9e448cd919a1afc3628e6091f723ec36a86d11cb523ee72e86db1cc1233673186d11cc922e672f86d51cc920e6118904490430cc447c480b8432537a3f6c60526751f3e0c782cc8ee300a4967475585f6071a3a1c3251e451a3e347891b05e22432347c2e905b624b22ecc839114e10bc45644478bb2111a320c1a7038a226a2ecc2f105b6345a223cd1105d2349a0aed07703c63d7a0adc1c30b46167c223815d00d2176424e80cd1a9e138c08583430462190405b86210496056a320c06902ba176424e8d4f09c603340e185a30b3e042ca6b83428bb310fc03481c30b46167c223815d020e138c8e88d4f093604342ec82990686522c1b645d9806a0262223c15d00d203240e18107021a138c6a7848f088e08c496b836d0dea17643108165049e227a223c4e31a9e126c2d1859f05320d0a0aec40f02b9097e458825f088d15de61586bf1845149e2ec8f9c88cb07440ea8f4e881f167c0e1415d8386168c0ae8069081e12740668d4f09c60d0c085440f8386168c0348107021a138c1a18d4f09360a620aec1c30b3e05720e1c069087e103420784e32c8905762c6843f00d2025c02080992d4a057416b84650192491c0148107021a0c2407684e306160d840e1804f1a9e17bc247849b0aae03947b480a30bea57a407e87190e421dcc41085770c82149c47d88f528ea23f2320c91b123a51d448a45779212242ca3a89048a4f3eec119961512b9119605b96a502ba11940ad852710de219c43b8df110c9149e29381291229149e0548e0f02522412232c875121223ec48d80a91c1d111e6138c230d8a30aa12fc6df0d8e3122123c1ad02aa05647d841a1822e2d920cdd1c70336068465c419b8336400a118d20902bb1bcc11882ff02ba149c22386f325ea15ec11891ed1f86034c123877504920d64232825f285a02ea293c6f304620bfc293815d00b23c5a0aed583006e0dac185889b02ba15dc46696128aef05740b48f968a4f0bfc3208231048e1bcc40591ed088e028c270803704ba0bfc01b8f8b18ca319c94a8c6284bb046c8778ff104ba441a270c2ff0c8201643b880d2888f111c2bd82ff0c8213840df80d289c3111c17f86f323da15ec320803704ce0bfc45c444784624b7c37982ff1d2a094e01b8f9d1135091e12982470af652a422386f323da46a434784e12d7d094e11887b90a4e08c4a9c8247009e1bcc223857b0bd656a497a854d248e01dca7a81f704a6034c7e1819d0aee54bc9d78b8a8aef15dc09c8ef30a263f2c7ee819f202515dea1c8233162d149e11882470de656a492391f300d257b4b324253ae222312123c231088e091c3799034848f490c118cf431d161bcc1a485b100f219cc9048247006e1fb412981bb02a641d47f890af04621d5c3aa872d0f9e149c3a1813f0aee43fc77c9103005a4c2a293c5270a52440c883857b0c811fb617e95d11f15094ea0b823320a5046e08d8fff04a644823b8c7950ee214b67878f20848f482406982fd1eda4824069868b1f8614b43ba82471d091dc63b8824504923c52296d20905fa02da004c009002a14b43f64fb19dea06847754f7d9f1206647be4f9d82ba233485f8f9782aa411a466c157119905767ff8fe502ba3efa0cdd1c703363f7265cd08503324312234d50708d2555c8674469a692066c7f241bb88d23cd20d4ccb9037606a40cd81b51f9d06a67f081a91f8106ee65c908903764a027c5c2fd1f153e56a978b7717160c7c5ec4f8b81a631a27c2c23321dd3e0e7d98fb503363ee20d6c1ad2042066481541ad835a068480e4f7f97a21b145e6468f8de615ec311868e9ef7044454c4f0b817209c2757cf0b2a1e2d2c1918bd89d5b1414a3c4e958eea3a540694e8b9e12482417f86f323da0cc479a80d3016e3dec7564e859d0a3a2c7574f7b8de647b490482ff016e3c241988f3501a61a2c0df4f7783b640827b9ca5102222c8274ace9504b53db605b81be9d5b096c3ba8e959f863a541238eac9e871bcca5e4f3798d2045c5964f359dbe529a78cc11728353bce7e98f351fc9353e21f840a962b13445c5495b960a1c260888bd881bf50c438440d385fa037c069425fab06155a06fc11711e9037606f8d4f01b9053658a811717fd034e17e80d310fd04260a6811702121b9c4a8414d82121a2437386f106c2053412f895a9d4f02cc27a958b246d3a96094887684bf097c15188d38526242a12fcea71239053608486e705fa034c5b4410982121a2437883610d0e1ae40a6825f11a64eac08b82931b0d234e35c836104be045c6dc425f85ae3bcc12f832b05463a9212fc117052635520a6c8d306c21bcc35c814d171a4eac7a1414d9e6e234c34486f106c21a1c35c82d71e324eac33580f11eda053412f8f7305262ddc096898525be028c7bb92af1f3e2dcc2c695e29eef12bc27786b9104e20b438d91570fbe578407e923723c614545b8804116ea2dbc20992849ee7)) (q (ReplayFast.packedGroup 6 0xba435e88a916ea56a45d48e4317911eae1fc886d1cba24d408b8e570d7a22a46be947b01960cbc7e996951ca90fe672f8c6517120fe472e89350e9a2f245e88b49084e47bc3738b750e9252f459a474d822e24ea3a4c04b05ca15cc0c7820703821d243a687730f564bfc7af4b8998ce397c1fc8cb918ca2e244368e5d126a343435c86eb1cb62f245e78bcd1d970ba4764c4af0b89396ea5a81171cae33a47648d7d1caa0ba4334856f1e6653fc40a881d19321c8c3b987fb075e488c1698cf11c3a07a42e44d0d90da2e2472e89351a1a3c54aca84f91cae33a47648d7d05d219a42b786cf1caa130c92585f50cfe200472d4d0dab2a2e2472e89351d96045c5e78b7516920ba4334831b29fe4e5459a88150ee653348f38d0c9d97395c6748ec91afa0ba433494ff272a396e64c88150ee6479c7f143f987f253d465cccb91cb10fe61fc8c67909604b472d43f998ce21b472e83f91d9a01ac49a8e5f09f20ba47658c649d9b00aca9a4ecb9ca60cdc2d281fe9d932f2418e8d7c9ca7396471288b91c87563c9ca4cf1884e109470e43f987f2390408b8bbe87f30fe4633cc671cad0fe65c4893507f200ac67886b91cbe394c27c82e918ca0edc2b79395200e205440f847b0f5a1eac8db4cf180562e2449a8cf11cbe13e41748c651c8615bc1db9395200e205423d8ecb1da21eb4b53809a87f324d45c4844919e21ae472f89351ca613e41748c65076e15bc9ca9007102a11ec7648ecd0f5a3bdcad183f899e3394c5c48cf11cbf502c6da4e53882e10647294cf185d213e46788c6598ca394a678ccf11c871b5449d4cf19d9e401a675ccf119d6390c2c98ce299e333c472f4ceb8b3a16446755011904e20ac3e187b32a8d388617488a9272a463c710500f85f65a1a5c4c0ef01e22e227fdc63129213fd6026914690db21b449d4ff1a6b25a94a148ce91c82016c9d34fed840e063c82d4fe585d213ec07896a305cd200633488009fc7533469b4fe1866a48727eec4fb05ee181440b4fdba21a06c47f94fd5845e0d8a7e9c62b1cae13ec16b866b064a53f499d88272706467c17d867d1932159c0ce4fcb8c6a033419882969f9303c427d8fb09f830cbcb4a4fbfad9a331a7d9c31f064a2dd27cbc04f03893d3e37b836c9cc31bac1b64e5d877a0e9449d4e5b82262f22723d19f2a2219f2722c62b095e19ac4118e2386160a4a710cd83198e330216ccfc11691027e18682d90466027c1af4e178ace515a6bfc3312dc5027e04f82d09a9f0cec06496948d270cf40649180874b0e943494d278afe30fe02781c88d2704bc49243c38c623dba1d2c86d122624d41d2888d0672460c0648339021a4f9cb2f83c30d2603c4277812d10964b940348c3f193612bc676866911861ee470b85150fae1f643b9919f2b26241c7af8cea99db360472e88cb19de0c6c0c793fc993735fc72d8c9b1cc233b418d8fb0987f032419c810d025a212c03492e500b64f9cb2f84ef1a4e385c4a084af0a2a1f5c3ec87ad233e2f2cb00968b19192f2e72e8cef1c8e494c71149419c2e396c6768e45266a38821e1c6ed273622321d2c935122621b434983a5078622348229655128a4b942778839095e23e441687df0a2a104c4a087b91c2d250603485a92bf523e68c68fc9198120e633584ef1afe396c18f8631284e1ee471043c3a08a0f0cb2a888c8787244c1188fc5126a21b41d28693107225144818231088a1a4c07884ef063e4634413871b23f6467c1e180a312860ba433e82d301fa159c02081ab2b3a072408e43c38d26463441487c5104e467c9d5823109de4b7c93588f905d219ec1e185f504ee34e49738d2a91f3398471192e7187d20e608b8fc501e213bc5ba8bcd179e2f4418f918d05d2209c414871b23f6467c3e282d30cfa20e405180fd008206ac5e58b3490732dd496f92fb07864b9c5d443a5a08a58f441c83a50d2603c427788f925ca582c4a08fc5009e25144a182e912062f2e8c68827233e51ca4a0c94512060474172918d0c62209c7b7919f19de564c67548f9822e3f142778bcf17962f445ba831f231a18c44139427233e2ea4ac98d4e907322342f7cfd523290e96822811729ae0b5cb7186f52c7a20e47e2869309de23e4117944f2c160e94481811d031e493c7e943a5888a15fc13283a50bdd23e61858445068e2f445e78b7523e61c145df8827105a467c3ef867d2856159c8d58ba88d2723e44a0869311f64f9c08b8bcb0db62f32349c94111f2597cb1e86931e2b045c7df4d118056534a349d65f29621a4c01b94f5022e34345a48bcb16ea063c103823320b5250647c8f151a224f9c4a04d119e2a20e46884f1591f2597c446c117111923e67a78f1511723e5c08b8fb5066a23e278acf151072045c7d94f4f9e9e3f5c7e547cf85fe1dcc3e780369faf3e5c8ca88b91fab5abc05d4f4f9e9e20e44664f7f8ee6479a7a7cf7f1e9e58f426180c9025a144c425844525ae3af47e9c3c3187d3d3e8ca8f4f01753dfe7e881171efd3f46b1e83472dc53f3e37896849f97045c7da4fc9998e4cac3158e5a9f8b19ac3348e649f832f446638bca9f7f2f2c36a8bce9f6b2f2c3648bd090db04a44364fb397a21afc5e74fb1ab264c341734f979f2e1b6c3648e629f2f397c3628e5a9f17235c9e34f6d828a083481546938a020bfc2c086929173) (q (ReplayFast.packedGroup 6 0x310605980ab15352f2e5e58c4098cb4eac4834c41825e251a5e5c12b01ae2f2c36586e112a130feb488b7697a30b6c1758d1297972f2c16d8bcf825e24525e5c7fd01ae04bc08a8951109a58f444784c320fa4b3c1859633122a2f265af8904975304bca4a493f860209ca3e8c62f0a450bc69228270854b0a9410490ba859f0b3c06b8ba905e22efc097893f025e0d2437c8e990bea2f243e88115102a46b495a812b1322353c4e24bc982562872178cba901ae0b3c5df8af905e204bc49f42f1825e0bc427a83490256093450e89eb13c20324078918d237e209c051871b233e03f49f095930082159c0e489b6977f04ac0978a1a97530d24167964296bf461479742cf859e2d26097894e883b4eac6a042cf8e06035c57c83490df210740978115059e2d7c5a442cf85e224545c482cf128d2e26064963a859f2414188960b059e20bc3c48f2f11591c0e06b865b825e254220ec0d709ea0d2437c8af9024e04bc9c0870316062bfc5828abd17122ab431a935915024ad41088593104e20ac8cf87fb0fa24e542fa8ae50cb2196c29a848f097e173c3f08ad9083a2bba5c4c12f024e0b3c454882715ca467c9f095930ace30fc91a433b86763fba5bac5550cbd2d7e06591b5241a028c27a83490df22be45eb8bd917563a6417884a70bea2cd25a4c2f1098613d45bb8bd3059e204c18a882f0bea1e2491880e91e5e00a459043b1a2e600b41d84b35a6ae118a57cd45329121b643608e6a928b0e2ca5b454d8a9a55b2446c11717b51366180902a893f0c049bd41ef80b607ba06bc0d7025e252a11ec41d1e1d043e19f810f00da127c08640d7911a1ff411e845b0dd20d2406b92c70b42052cb549670847b045411e86e9098618cc8d994b12b3e0d2434784d9071a167c0e1903c89b30324374863328663da426184d9258e174c072826f069a0d3a4a1c12f10dd250605c8276911b04bc446493f8256285a489c2a5053a2ffa446c88d120704ac42648fb85b60bc46dd4223844e088c4d3488d825e251c097888c91f30d24175844691bb107c5b948cdac16130c319865f11871ee42aa488d8ffa2234461883886832c845a58b8b061e0d241a0922b16ed230eb0586930f72237c48288ad1262155415281450a82410245cc115169522363fe90b510db04bc41cc115111d202616d82eb1519163e3cf858e9007369c6db8da71b52369c20e8db08ffb04bc093886e8ff301a4afe47e180d2200a381c2db05e22b0a1fbc59507ed182648386e10dae3622262c47f051d10661db841909f2164c28380f1198e19ac80840c3801a0a1c166866d0cde030c06392b1015e05240c8860884d3051491c95d8801b0b6c07883130466452c8f382690fc20a1c16680c3018e1314336866f0a5205240c880fd001a1c0a3fbc7f7025e24ea3fbc2d912491eae20c8f330b2a1eaa3f3c06d22a10fee2e687f70ff21eb48cf880907f51eaeaa488148e9b055480145f38056539a224c53f0fcd0fe62a182ad24c50b6648982d9089208c41fc444981e2112416c93df0be624ec3d5886d232a397449a80bb2dc60c2ca6b82d70dea1c5c46e8943299a1d3435f89448f5724ec2f9886d05b211249ef8e5d126a04b442592e5248620e446684f90f561ff46778cc11be232d241cc839025a212c97288cd1f8a03c427c88dd111a0c2c1b0894512064634413871b23f6467c7af88b912860ba40788ef12c9619f245cc0f10e9a0ba4465488da5ca2374466836305ae0bec4a283230e9920e646680f109f20dac1b6830b045e0b5c3a694cd0f561ff64818631275634e4695842325311eae7328d831cc64e3c69d474d8e9a1eac1e188c28f573604a7f8c748e9b3994a7f8c9c8be7595422445ef95f2209a2e4c43f2a091126446893a85b324fc48982d907f3212c096893a85b321b416c80c9273a0fe42f984490d861b2472a8ce910425abc2c98d7d1f7634da224c86d0be60fe416c80c9273a397449a85c9084e17bc22488f9107220b425787df1da51126335869901924e7449a95a906625a9467585ad089211d489c832319c5172633580c9273a33a43dc83230b26331c6788e1d104e20a441591fb0f8a1ecc3fd94f31fe21ff464c8d7d1c820bfca5e863100d21bc40838e5509ae1394a8d92490b9117ce1fc886d05b2397449a96550be61af43648e568be71a64064939d1c42250a1fcc2d910da0fe49f38e591fae397449a886d07f20b649f38e590bde398c25793d90fae1f6c3d687c50be6360caec9583188117cead494292d4a389402d8feb1c910fe616c886d07f217ccb2f88b91cb117ce47d8e550d9e395a1fcc86d05b2397449a84f907f2597c3dc8e6505d2394a1fcc86d05b2595472e893512760fe419c8e651d96398a1fcc42701924e7427c810d00b601a41fc83af128212bc9ec87d70fb21eb48cf8f3317950fe607884f919363b2c67642d998ce319472f886d0be60fe434c8e5d126a13e4335874d17923ed421387ab16920b6419195dd105a2efc3ef8ed3202e12bc5d493912b5210f4378834722751eae5e487ab27223f3cb578b7527562d7a3d5cbc90cd612bc31588231c8a3eca2f9cc651cbe0fe472e893509f219ac3d585f3179e2d24174856f0d7a19f48c78cc68be7397449a81170cd613e46748e570be60ba42b786bd26e91eae43683f91cba24d427c87ab179e) (ReplayFast.packedGroup 6 0x31c143866f0cda064407b80af014a05241e8960907a520ce05d918a890300a4687840f097a462c05190a3060a15f42a69649126224e449b85f514ca4462108c12f11be149c0978d3b2052241409781451159030e09788df025e24145e7830f1b4e03244a4802901e2149c0978d3b17a218b424080c318d234f4108835f0f021e0c3c287ad0e361f148f28d2d24d657340518d3309f203f4020809500b601a49d38d348187149c69d8bd1061e251c41980c32ae512060978bcf0902385447a40c38f021e0c3c287630ee61c6c3ae87c50185385611986e5215e40e40e890748903241447a85270902253a4a4c12f11be4834293812f1a762f441878e151c2e554c1af87810f061e143b187730e361d743e28905061e149c316894904d247946184e178a4e04bc69d86e5217e08244564e158692149c69d8bd1060a385410490b09c2b311c5ff84811819369e09789029b0713f48884d818dba1b4c73449499292030c69e4d4f8cde064c1694d3b856a0aa46854d3989f64862110c221138a083c10489a69a6f1994b064d2b95023e0455e40c7828e031a1fec59107f9030e29382b5061e0b6c31682332292030c8f34d0f809e5622063c0c7051d343627a84f9126933c62548603166904d615e813499df1b74aec915f1e5d192e15492750c9533b6594945d16fd33ae4be91611309338e27a80b325910c5e10890eb062e49ba651d16112f911d620b847498db13cc65149c18cd631b23f4c9c12d6506f602787e8836f06f40db8e1498f312a463c4af995f23d9a3f7c2310fdd14961e7852499830234028409d8c76027265cc41522a532d618e9204996313a49904ca38da6471264ec4f3194531d6377903498db0c7ca72489d8d9e22724e0c63b29d507b681b8f5d03da43d2240c30d090124ee2a1911491f317d4302911113051ff63a0826f08cd1e762ab81648e030c3418989c08d6f03243894527825e02744a54345876e31b2158ce170cf9035e0c78ca0813b027406b87fd10da04bc095893b109a149c34c8345179604bc1a4960b2c7a0ac45e88343251603b447a8905122a237c456866b0d6d149e097812b109a0d145e5812f2c1658f41588bd112a21fcc47a894f122a237c45680f10cd21adc4824345825e04ac426812f26b224141a48bcb00ce491c8bd84d709ca1824182812f068a2f44293841d1b7635041ae925e8c13185ca1686ef2e0d149e3608526868b3c744a8409d81ae0272167d30d2c29027609787fd12760274436409fa7562e2a04ed63d025e2414097809d1796027c0648455128e04bc48a86cb062a4eac5ff409f825e04ac4f08a17139e1b2c1a2409dac7a04bc04e8951179604bc15883490fe623e41828701216a0b3c04f89071b12330c6aa860909f619a4078830f06be3ec43c18c77233e537433e879d1aed027e85a82cf17960d243f9830511f224540788c750cd2027c6798d3d0d6e310a63accf71a8256d4623409f861a03c427d86d70cd20d7c04f8783196e467c7e494dd0cfa31a43ce8d328e0304bc158812b13c2285c4e789eb177e31d411180f10cd2027a04ecbcb025e04ac1a4960b143a27844e787f313d62efc182809c862b0c543658700993706ac07e4beb89f62faa63aca1b0dae285a5e5c4c30c3602d481f8f1101c20d545e54c6d882a4a7a308c61b0c21319e2ca95768c2348c43084a6594ca1eba61fd3ab1531107620e8dba844f089cab046118c3602d4788903f0c22508c32c4bcba84619725e4c9071a7a4cfc6db4ba9804236a25afc59d284a439a489c58d1a1d22e691d9238902736f467c818f194920266838cb1028a2fe23f9c4bb0c2e4932381c63522ed1c0616d8b5e8ab746b494845058a0a4bda1adc4d709ca5122178c11317a90a961788272832b0c0485841158b1a070a06bc12f129621b408a80d70ffa065409582a48563244c60682b11a150c4618b831519850a9663686ef09864984188812f05490c46377834929b249a492d845b025e21342a480c900ce149c083835b09c61e547798058832b04bc09587fd032a035cb1e82a581920d241a1810d054a01a442642a5854a01ca0cac7030ffa0454097894f2c7a04ac360866511f6073c28380c90b6213d4229891501e20c448df80a30a4e27848c68813104e183438d91fb233e1f0c07e82d327c2156c01f81ab032a0f1c8b1452789864b3c033963303fa149c0b242218442083c5f842a5ac16254448288df115a24e42d7859d05491bfe1e380fc87130334b1d4341862e0c4466442eb8dfe1c0406383890f4504560978115128d0b3eb28960b2aa5045606b8809059e1fcc45c8ba9025e116c08a8b6105d630fc18b86cb04220d0245cc7f3179604bc45c47f3859e31b4404434b939e27841a2d3ab13d50d060b5829d24dd0b3e097880917960b3c06b84f5069204541a5824d068a560c9cf8340869704ac26189510d9618641a480c9237e028c46f83170422164c5e489eb01e20b6c3358cc7104e1c6c8fd80fd29e601044db83010696432c0e483431e1a1fca5e4c4c3259e1b2cb1e891505b62f24b19480997960b3c06b845b18ce02f4093812f10122c145408a99157a1b2c18b8211016619ac6638827105e47ec3c480eb06be09247c68f8f0d0e3e22633cbcb059e035c30c8127025e2c1454086cb062e2af43358cc7104e47eca79893f2469)))) (q (q (ReplayFast.packedGroup 6 0x18ac97643578cca19a46e34313870a0e1c3f08de885b7016c189421186462d7a075c21101d6085416d83178de252f20fac20d03e903ae1088317042a0c3459b8bd906ae0bfca3d8bd906ae2f5431582ff16c22d2c5c58eaf0cd64cac413882923f61f140758f4317a60c445d5916106822c821adc2b922150d5e5b0809f813e2dda1a8c33105fe0d8a057cca5190603c4057434f9cde36e469f93ab1b0d09a6156826886833fa4aae43178422002c5678a4114ce0bfcb4381ee862b18ac99591b1246d0c4e2ce83fe862312cc8f2853d0492191a16dcca5166e320c0789655015d084616d8210861f032c7e0430dacaa050a177c0cd2d290b6e10a888f066a0a4c0a142cb9b7a350c15ec6690f790ad619a8292851f0a3c6898d0b1a7e0c7c154c60302910a3e27d80b319e2361c9d58db8847f36f46a18d8b24ce39ba11cc335272601b49e6421b89f645f2108c1430422032c10a965516c22f5c5ec8eaf032658ec5ea42158016249a108c00b159e2c1455e8b03153229045408323019a0cc40c996951601080e996931b08ee156c40a4143920a050c4a841ef960a2ab461f8abc832b359470193ab1b39064e302814882ff19a494d417d86460ca46a8408181020b620a4c4fb1865049e1518ce28017049c005412faa9634ca005c12f001504d62fa86030291038e07a84e6813b18ac99791f72bb10036adb8e50801720e4097800b1286038c00693591205003629389032b06557c4819583120641f4185800d05de149c363891529c620bc3c4835f042a22b2006c1351206149c00688c5013a0aa4482409d920a45ec26b907d0616019c29386c70d3202741a489150cd6538c41487c502fe05f4180846b06b617d498b84a90fed05fe83e830b0ee2128c98492ea82fb149ca7188290f8a1b1c0be8c47062a4b9c73492471c5505f6293862b09f61edc8c885f5029344443fb4143922a4eac47a412b883a3622071c00b01c6237c17785270c561b1c7c0891481c7149c00586c7128605240a1834102561ee493b951b2b06038c6648cdf17e219ac2a182bd24c5038e1a492690a4e038c15e88ac81c7149c071813585b62452071c7b90c561b1c18b80e3104e20bc8ab8789026a58cc61d8c311886038468780a3026e30da095c00b128604ac0a481430682149c36380c9138a26dc4f582db29c6209c41791570f1204d44d392772d72212ca8d84f5240e0a941808a1a8287237c095884d2b060d2434c83430a4e557c188814305b63554a0f8c14828718ac36381428293237c006812b109a149c0a482b511e905265e883410a4e18ac363831701c620a43e281490052517425188110c9d052629386c706822f443158143862e038c4178789026a22b2071c62b0d8e538cb6093f31b6e16340e18db0815f31dc63489c11905003648a88f50a4e1b1c9d58904801704bc0058951128642d4481400b825e002c00689511286560c05740c7a2b21fda057d2c1018e149caaf81972a9e40a405788de818f149caaf81972a9e4172057c18f1aaa051460a400d8256149c50e800d138a27ac187818f20c20cf44f082a920b902966608182801b080c10d89c48017250c00592c10cb5002e0978951014a560c052800b001a0d240579269025e554c293955f01e20b6c35b87f7095213d40638cc3181a241c18786dd0a7e55d41af85f50c061e0c3c287871b121c6c8ab87c50f321fec33883010c9e1a542428d77104a35c493580a301fa49441e783cb0ba1031e18688ad095233bc4a340af825e149c052800d081e02bc63b8c0d1af61adc6be8d2709ea35dc06187b91ae102be052812f001600344628527081e04bcaaf80f105b61adc6938d0d018e02bc5f88ce919c2339406187b919bd031e1ae81950a4e1b4c5a440c38952150c1ba84150f2d02be316840f015e082461d8c6d188e0c04372834e815f0c341af87810f061e143e280af06021b9486740af8ec61d3c18680af188e395c71d8e4f028a4b9c75682871c560b2c0f79246815f1d8c186862d0cd231b461d89351c8205142628504814b002c16d800d025604bc064852713c21c044db862d05520294b5c8713140a212c6368bbf093e594450b86dd2b7d0296293812b025e278415489c505b6269c0a280a5142e1b7467788b91e5d0296095812f138a27844d381450442149c154862d136e0b6c06485b1014a212c6368bbf060240ea052c1450a4e0aa4316812b025e213c07882db097a11ac05a8bbf01c613ec3698669003604d431e87810f061e1411b82390ec61dcc38d919f0e7a031c14782d3278e19f40c0817d090611fc0c881930a721f0c61e86ff0a45002e095812f13d6560c0978cc91aaa0c4c29382a90c5a320c0068241182a08240a280a51b6e1b7429f86b71b6a12a427a8cef2bb203e44028807101a4c1c3b191570e7e181c2fc823f24a206040bf875b0016050a052c12f1992355460a81450412149c35b8db5014a1b4c1ab84d91b7502966648d55182a05141048313014a1b9481940a58a4e12a447d8dbb0c06192a006c12f11be030c29386dd025e251c09788f51b4e2f3c06186b90a4e1b4c01b835d04220d4409789050052343c2078527025e34ec5e883490c5a499c11984811cae390449e8d0d126a15f41db854d2942105441984911032163497887af0f621c6c3ae91fb0f4a1d9c8f382cd001a) (ReplayFast.packedGroup 6 0x4ac50c89eb0c563e041e589c48257044c09540af815e04ae15a83d12c7a04ac10a83d10de200341868197062201440238f3b1e82091478d43d1842a050c4a8800d2caa2f543158b8b1f022d2c1e5c32f05250d6e0898a1a861b0c3410a434b81e20f0a095c2b5025625441ad963d06950d6e089884d042a00341ad830d861a2d821adc047032e0c24028835a825708544a8800d079639b431581971b760c240958f8128f633da1e5c21512a200340cb83cb1a7e18ac1848d1301e25a3465b947b02850f2e4a881431296388c0c9437b86521c1215ac9730226290415a82151f9607ba15acb0112a218ac10a800d03de0ad4695435b9e263cf41228f388597183c57e8b0c852f28c49968a46851f03c44e0425d9a3a0dd468d423f832e0c0a097c6f10c2e0972045c197061100360458111001a050cb1e886e82470cbc14b40eb9f3a2e62057c1130621006602784fd29d1003610a808b001a32946348a67194218ac64180af29fa032c413882922ae1f1491b82d9097a044c4db95a925ae322ca9b889a801b085404580ef01d60b6427a8019001a2c0469f8e6f1b7202cc33583250406044c7368a1905fe0ebc118947b1c52399c67a84a7237a209c38d915701fa4944231813700820dcc2fa92bd1c7100360068a991a86344c192873b29fa3504413882910560bfc8ab87990f66044c4e783af046251ec6968d3d196e08f469a95b71a6600ee0918136801b12a427a80b3246e182c08987b5235a00ec006862b265a53f49838abd1b760ebc1188da90a7a36da006d2370f6a1eb42548b0505960ebc7388e2d05fe08c4a3d8e6b19f21eec11e800d1c7900ee4f594fd1439006610a80eb05b213d4229808b01de142400581ef2a5e08fc1a7828f0c5612a41ad8d0b1a263504062866b231a209c414882b105a044c8fd87c30f8a1e8c3fd872706220b4c91183af0462159400c83f31a5a34f401d8d3525ce56dc8b2812e86b70d6c1d7934b09ea02cc093860b260e362c6b881490a7a3624118890686bf044c50c435b824e0cee08989e081d70854075808a86230d2c50e40eb90de23d40a184bd01d60bfc188811314320ebca2e823128f638a42ac88b11cce0d7c67a431181d60bfc19d8143097a03bc07f921328f6028c7578311075e51741188559068253f4413871b038a010402780fd09f224da1a0cda9182a150c1ad4311822618ac17f80ef01fe27ac33594fd104e20a48fd87c505a23d0c50b8311140a45841a08c0a81d7252c19d8143097a18ac089837b075e5174075832529fa064c4148e2b032a311a1bdc62b14361fb44f540eb9b7630540758da88677050c25e8dbd06760bfc089930128f62874015802919f208c47168559189239ac1afc541041a431a19dce6f097a39c43028d3910361f140899301143a00ac0148e2d0c923122189c113143906f60279580832b1f14a9b40eb896656b2045c0eb07a206540458b6118d2350c1a882ff1a160c4c0de80d1222647741578d3e8627342c06082ff0de234fc1578d1301e219ac18f918d2212209c414822f216247ec3b382d303a25932045c0eb07a20654068808b166e0bfc04f8313010258bc5ea82bb22250c4e5ec86f117aa0d7c16c82bb096e1bcc04f82ff171619ac15990b105262f4c5ec830b065e498c29a853f0a7a16d45908bab221e12e401692890b59027e04f8bd8811703ac1e8819501a2022c652831306620cec1bd91272dea4d642408c8286f703ac1e8819501163294189833b06621bc465082bb2212320c191837a86770cc406680d11042133c65084b705760d7c16c833b2df50dee62d93592de90cee315810d19061bcc3438c9f2dee322c29e91e51f521f1462d938d00da3252189c0eb07a20654057808b86a20bfc068808b0de24774040408b85b60bfc88982db01160bfc3798bc9024a0d2c1b190b1045e0cd42c9910f0b5a01a4232907685b70aec770408b9cde0aec6c582ff011636f20dec0d1079506560058d23001622fc1e880eb173612440058e03015203440ca80bd1be60d7c6ff81bd056e0a846118d65062637a4adb929d1bba0df46e88d9d06ea0b6c7d786ef1bf90c4e00582a11aca380c6f9835f1bfe318466a8d9d01e219ac19190e7104e47ec8ab82d1049257ba0dec00b1c0606546f9835f1bfe034405e80a91f4a3a243778d9d1bfa54646b280cd0c6a06f4adb8ddd05b65b246e842db801604dc3da9359235a331c66a41bd8c6a03340058dfd1c0637a42c88fa123b216b20cac00b032a0aec1508dff071235920cac195019a58ec0058e030a0e02a46ff84b70c5606f46ee84f91b3a03c433582db1ba20c4c9ac8cd52656209c414871b0f861c5407e847f1d8e010406d86fb00364eea189c3b5076e47446f442db8cd603c427c862b096e02a4005935919aa0c8c9958fa92536209c29e8de90e3637f403480fd087e55ea0dec4ff0016160402795b71bd2367416d8dd106f606f216dc62b096e0334005831307ce0ed4271833b19aa041c19182da87cf47c41f383e91bfa104c1b9938d0a7a556a0cac00b0329124607580d12c8d121624285930b223342242cdeb0b3a335a1e8c3d111e9107637a92e887a30f4410a841d111d120e37a922c89030c8c9f6441d9f96050a1ffc583038d0f4e15b82a118190f46075894f12a24a9c4a543cb85b202f40558faa86bf)) (q (ReplayFast.packedGroup 6 0x11060d8857f1c6905660d881fd048e07ec01b81a702b258dc02a8441086a17b40388549067e0012123c57b0afa00dc0d38159011a01520acc159048e3ee23aec8ad0dbe22c237fd6eb0e661bfc96e875d0dc21b2c67c478f82522a0a309c12d13f90d3631a866e83630db41a69133219e002c80681b10c251e260ea878484a3428c1288fd88f0f045c4c947858016335a115c00b13f5009e0ed822b004d07560ea970a8f070ce45cc4765a8ce519436887648f03021c4d147658d76312234bc19700a118f604985132189153631e854c89ab135434b475d99ba1b2466a475b9c7e377c3668e368e9f378c6ee86d11bc11c064fe8a010d8a27e236bc00b19aa04b44e14577801637f223fc70108fd0e4e2bb83928d83002c6128c230db6309a29cc6d70a7117e60058c2518461b2461544dd8bf21372273c6c109cd1cf6b4f8b4a8e7304b408b89808b5f12fc8d085ae8e5f144c0058cd48e2b239c46a86d911bd1c06a258c2d18911bfe397876519a91b5e37f86d70dc2311a37fcc230daa30a2369cb0915fe1b4458346c39a4a2c0c35e8b048d831b04a4b8e6f0d7a39b2360c6c30db61b3c73846ab8d561b6c3678a1a8d57352450c463d8c7a33d436a8d008c7b1b6c3678cf68bf318f42fc8dff0dae39b22fcc6dd0bf11a1e825908503ca44b22bbc5770dae1b844a74577924e1b544964397928e24a4366895682c70564b8a903a82b30e5c0ac81631fe50e5e76d81571df50e4e4aa89470db224a20bdc17b072507ae77786871e0905c60f581712216055c8024393872e3c020bdc39107263c0a0aec15d207500261cb800882e71aac2bb86d90d8231220b8d41103d505be0b790051db605ec7f9416f82e605bc0b88f028d8f2fb45fb86cd17e11abe47488df0d9a23520b9d10b02e63bea265c4cb14a51aae6238c550d9a30a2343c1e51dc919be22c873883cf19bc0f3904f03c2422a337d08322460794824411989820462336d637087601ca0f5d04d1f7205c481d41e783d6079c8104545a822151232dd0b1205609fc851425184a23e22325c093030d191e1b689888c7f42140e8904a8c7b1b84b0b4607a1e6400c1288fa68bf31b3c70045ef9396272435f89c4893f25ec4bc86bf12e5120601b835d093e0814240449fad7627fa248c49f092107560ea8f5303a23d420eac1d51eed14e66128c430db2313226ec53909ba399c36c8e7286ef0ddc611837718521b4461345d19446288435f8a168b7752bc87a44dd8dbe360224bc49709ba1aba2dac6c517c9160e0628cb48acb51bc67e447f989a11fc621455b8c060b6228dc51b2d7a2892262c4c51619153667d8cf30da233f229cd6171bf914ae7008e0b1bf2375c6f7863f1bc5149e5258cf928d633da282ca17143e1b1451144e7a9325984a1f8e7689b3288450b86d1143d0dde1bb8c450db23142265ca510d7e2952262d3bf1601127e24f8a250dbe286a24fc6d30db22862248c9ff13fa1b444fc4481a8d2336a23fc6bf189d0dde36986df188d00967ec902b02ae42c2009c52b00260ddc3c78024874f17841d34465812651fa113c22708522362113c227084e281a113ca0f085a280a111c223044e37f41128c228447285c11189f887e7148400443e98b3e1aac35743e7a19e0d061a082d287a3384c70c84251c650d4e6de8d8b063633e21a7c98b132a14f44c9434183a2414206bcdb901ae33d2188c4f72c3906560ca85ba861b2ba451d94fd15710b6e5c8918d16f90ace315866524510ac627a920f0f7e464c390881b01fa132caa8428f81e213ec8c688270e36467c15880fc847f463463d94fd165d07be33284a7190e3214315853d2451064e0058b9d11522e5a057d18d063e17ba04fcd9b1b42180c6d1400d801a02bc045809f1a860344352800b1a465a1c1b18d0b0c62002c691822f1f02344a08dd6271781027e05780a9001a022c06880b71efa3daa045c00d0016027c04580d31a45027e05780d1001a064c04f808b021207bc05e80af01520444068800d2df6046c0ca8fcf04625a645e982071f1d07be0c9808b001a042404f962f023702bc068800d02225bec5c58bd517b218ac7c096852d31027e0c980af01520344006811b017a022c084812506220444118809f1f4a0a84483836b1f1e081c117411b801a02bc0c980d10116477416d810921de04247ff811b0d16447c0d890be832b0444159408b811600320c9c23f001902be05788f48287065c0698308815f07bc057963d028502be05781ef051e064ca2e92df005212f41a94193815e08540f7828f061a51ecad48951001a59547578193188a33d409c82011fb1064e3158193069e08c42ac834122fe3e044148cdf032a2fc21a7cdbb1f0233da147c30d03de02bc4a8800d069e560c6d59591051d0c3605781ef2b0602bc10a81ef028656a400681970612042411889510ab20dac197830d1cce38a462285412bd50c363159401182a3e045f8428f982a0a3c60641ef815e08544a8800d03de0c3458083d12d0e2904a3d8abd064a19ac54094f323f6209c66394d715fd0f4655e866b03de065c18482311f9e208457f8a811d5e2904b6591bc861b2af433580f10c5634ac9ac832f14820c94a7e8e9f0326209c58191fb02120b4c860819920010ad6a3d8a80825702340c140af82560ad4b1e80ae825700344a88215015e) (q (ReplayFast.packedGroup 6 0x271c012411980260db402a92970499015602a810386da00040b880f4814b07545f98bf10dc22fb202ac1b100260db40008259245e19c400280a5020602340fb8055023245aa081c36d03aa040c0ac874711a9040e000836d00264a5c08181631a224e02052c093014a058c94b810282333b549db41038016510207ac8a5115e1b8445640a58fe21982000c36d00020e4a018c00b1c0900061bf8259036200c42c080a5000205ec0c38cc102b10006018850104b2004c28686710362160401b800506da0294000917106fe066c2d5869107ae03d4203812b0446154439981992bbe40ac82f81e121821ab40828103023249fa111c50d0c6648bc32b873681eb00142d580130ce21404348836d22a2075420581590aa2127424d85c70c3242c414c88d511a20a7446740a584b200c40d88581014a00c412c80130a1a19c40d88581006e00048b881f9067e03d20acc36d0f1100c60ac836d04b20dfc018822302f6061c04687888447001401885ab04b20db41bf822302560752111c7330f0a4a7495c942d0e8e33546678ccd19a6572c894403180620014009837f06da4a5c91781f7044602621bfc1b104b20f6c1b68013000a0dfc22593a90b4a075446a874711c50dfe12c80930305094670d8e271c6e105472542218c7e4312104c12915a5066623281990db658b20ccc9f90dba286202ac6610b56101c3984031830a55540c140138026061402a401386da09640188055030600a4049825100262be40d8800500aa06642c0854f06fe50b478680310b4e01ac0cb8153072e3c2c05b820906ba171c30388ee80630db401841e783ce1742018c25900262be40d880310b02014a018c1b100aa004c0c2858707b6060c0098251006e088402a854f03360e5c018821f086210ccb1e865b1ae109460098646841340ac7ad8fd920be094428c41eba6be35146a686c91a7d01561b68055002600140d885f915f205c478685a704b201ac1044055802601541b685f882f705ec2e385c1218d015602a817082f743142e1912a82e738441e8405582e6004c0d880050cc2169c21e836d0bf20e5c02a874c82e70db400985f902e206c400280130b4e19848a882210bf2058c1d3874d03d601562e3802480270db420481b1000a004c02a8441038901562be84968027124420481b1000a175c2e98173006e16c412c8fcd033602349b2805509020ef41ee902b1fb2430c1c8801282e706c40028491006e174c0b785d71f9a066c0c3817304be15ec2d7837f02f6307461a86cd1861124620484d9036212442bf8e3504b113660d884910afa001424bc5d302de062c0b94491881212446608258892300dc0d880050ba605bc2d185d70336061c0b9857b024110a62e98184881306c400285d3030a06c400285d302e205cc2be80370af6175c0cd81d50d8e168c09042618aa605c4360422380524e02110c5052c5627e43658a1c841f1af46a141eb8eb610a42bb41e78aca1b24110411f8a96179a03ac6ab09b101c60058700800b047c12c800500e2079c1b6807483cf152c32585ec80e30db40028259023e01c403ac12b041d01c6002825900e2023c03a95b1033300dc0cd800b0a26249a03ac0750016249c49586d1125902266e884151bd101d612c81b10afa0162038c1d503fa1ec2002c36d000a01c496e8089072501c6044800504b206c4038819902b20f5c1ed81eb03aa079c19c807483d706c412c83db0a9a160401b819b0b6e238a038c089000a125c28682590362083c26e91d50ce2206424d815922e21024081807081130db40444199866e07ea044c005023e02242a5959f030e07ac0cc80310f5201ca0ccc1d5033107ae0fe8f1d00621ea403840898362088c044857b0afe098424895df0f2d02261118259023e06c49b182610922075471a8797030e07ac2f080890d0d088e08f81b104b207f40c18e350afe029210ec223043900161b68159000a2be412c81b10b020f6c01b819b072e16de2db85c7219505660298258800b0db408f81592c3200122b2ca290daa088229cc5650a721b24b4d453999f21b546824505ac56285a232c9fb143e1b7c50b4199a5ba1c52000ce911d760664000411f86da047a1bbce971d22055c7624247824a2c1211dd5e70db61b1458542238a0a1b2436d8a268443287450b86bd143508769d18a18823f047c10e85390bf24b74360421d84b2047c1078163011a0e4c0b881b10aa64b74104420f83aa07f437f420982e2058c232874d004a088c10e85c72c5610a42c0875a823f047c104820f2dd21e5c1ae88a4841f047c1048641041e06c42bd857d006e08ec96e86c703aa023c2f68221033508ee3ae88a48443097c00585491846307c2118c1c841f08ecb74837703aa1e5c2ec86870cda07ac3c0820f04421b644d64209823e058c3d782470e2a07543cb808d04125ada123c1b1023e091c0ea86af25ba1ec646f88d50dbe23923d7c11f02b21c543cb8209041621123cbd02b20be07948654159836215ec2be803700aa069a08fc1b103fa0564320811f00d6023c3cb88b3114a1b6445647978af615f401b819b0243002c610411f82b207ec3cb8173067e511c09089a7023e2c82090c6d9024226b22ecc4130bda15242ec479782b2190411dd365036105660fe816302b25704046823a8e9b43143a6904a82b305640e2816303fa) (ReplayFast.packedGroup 6 0xa0c07f8337298a1ae4a5a829d120e0c7419f82d9016a194497d8b990ab2389c156893a867f18b416b927b0442028c15692df18850a7617d829d05b202d432892fb06332e64164c55902c90a762b8927b01464bec96f94211732156410c858521b50a0e08b849501aa044c03a8a1705060b244e242838cd2044c50b960d102a1c8c19b94b5063227820b7c4f7200d035606a816f05f6217a0b7c12901aa0bec46240d581aa21d406a816f05060a7419f93df14690cfe437829d2dbe0cfc9ef8a44867f19a407886ed09f60b5c368951306160ccc19c8a2f06d253fc3bd877314761f7c40a8445010e19f416c85670ffa17ac51c859f285628f214ec11710dd0a0e06a887102de035414186b9053a21bc19f836105ae21cc257886709f619a4b1c85c5102a207c3b987df0a2a107c149886b06ba0da41bbc0690fc212740864369945e3d7c519435d95523d7c53d433f85ae0d7419f887086bb12bc439433f89f6219cb1c85c5103e1f7c28a841f116e28ecb0d8a3c853b045c14e4319a446016c0fc429d81aa21ba141c0d502de0b5c18c833f298a0a0c5608b07148a2a1414e83392bb64e2c557428389f61b441418abf146a29d42b89605040e016c0348abb0b2a107c1fd42838da20a0c5218a830672576c9c58906850712bc36884fb2c72207c3ef8515083e0a0ca658fc8850728bc1418a7c867f2af457f8b0114821b3c19c95db2c0a2ab4033938b15010c6606a8117298a2af457f8b0115021b3c164c3211f91035606a8129129d07ce08893df17ad035609480d50222544c19c888e81ab245417d8319077a16240b7866901aa0cfc73381f323310356078857505ae1ae41b094fb103e1c7c9bb80d50592445a19fc0f105f60ef42c4857505ae0cfca7d881f0e3e4ddc06a911e867f1b3c2de83392bb658146c280670a9a063c18d90908633245418c894a83e7576cb028d8700b6019c0348cf501ae39341038f5f063616540f98778863324dc18c86b922020b643fe83108633044418c94c5128e03c427d836b06160ce47d88b4a86331b3c4a343118aa2550414ac165115905be17d816f062254020b7c16f276205bc17d8295077a015c18c835d0dda012c27c83690a0612bc368812d1d0225a4078866929f64f6c7c9881512da0cfc4b843698dda012c55e8195258a576c19c8a8106d22ab218cc16f06320d761c18b02863305bc14a82d7063225d44b98ec912d10c6618c816f852a012c17d83bd00ae05bc09286ed0252065496295db13d60ce44e2836913c105be14a804b05f60ef402b82d70b12049403a8fdf02523edc2b789eb01e253ec40f8f3f0e3e05ba14ac2fb052a540417d8311052b0a54376835d06ee25e44b9897712d21b4431b895f06724b14aed89632716259a1bbc35d052a04b402386ed05f62af40ca8339258a576c5408aad00a20da60c7831b1e4d0d7614a812502521bb450c89eb032a0ce496295db138a27840c782af063641e219fc239076a1f5214ac29505f6540417d8311824a3cc214acfdf052a0b5c188831900ea25e44b9897712d213ec2b884af2c7219a440f881d0fbe1d2c28a811723c6107c4af896d12e21ff43f383a512c6466c103818f01ee070218cc12d10dd0c46094812510990aa6af782d8853b1b3c36a8b00852b55944b741278c5a049a130c9071aba14f46b4425f8b163c5a01cc669007109667bf87b4847319a4078877e82071af4081422d8c625b1a114c00b1c15088e0058dee8443180c2799333052a4f1a108c6bb029107a694987051ad107866f2918d1abd04165c78105179906c62b88575176d066e34f86a10cca19ac3188d58833319ac16941878e261fda0bdc00b13d105c60178a0a82df03549bb41638cd608420afc48514fd05668c7961c82430484a2c8d6c82430c64090414f95921ff4563413f8b1a08e2095c66b1f7d048692a8b6c823318b4941410589e6564a081c56f062103d62798b34814b27fc154884a81132b5c56a82a91599021e279955080bb373c6ec8dd51bae13cc30184a92441009e25482b2802b000478390cf20a2057c1b6800b114a00048678f07010e00040a990cf1e0e4144013908f002a000400581d1045201743ab85170e5a04fc806405d8ea6053a013c00108d1009612f82310ec9004e8048f4d03d23f1a004c0890846105c6e6400595422a7c35f8a988003004c00280010b3e1684012800900e5009600281b10002174c0b880130b4200242cf85d70b620754012899b17e22fbc21090c51ec244ac801819b2096017429080270dbe1512012c1b1000210a400240098026001400085a10362174c012800904b202340b881d517e218f41b6835d17d90026012807900260014000859f0b4206c42eb85d30b6205bc05280f52dd2088408180371f9a144c611954f20563f6477a85210011040e2bf812081eb05bc2d8857b0afa00dc7e6819b1842144c1ae8c37187240ac7ec8ef5082a0fca052c013000a00040d880250ba605bc3c18368804b004c00280010b4206c42eb85d306da0964052808d005a075401280370e5e066a012c1d500f216c40cb857f004a002c02a40a58ba6062a02acccf2b8a3352012d0c51ec244ac116904a800300041b68392800300041b68261020601540d8801306da00049178633000a198425f81190b560094082927f06ee03d2012c0a503aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c6b1860323365544051881f24d61f7c9208d5d2bee131c8f183731abe09944834421825a1082214c62d0cd21b4427684af1096180c8cd82212aa2205c05182ad103e03844d187df248200bc8d394432bed108631680c90cd21b4416b8713108a24948cd822101460ab496f88a4881704b40bd4409825a21121fdd3271de10fce09689d887d3111462e43db88a613cc3e143d189da58e420f94d0874f065c0038306872f17d46c18b9e872714d4975437f8aea012c27d85150fb21e948cf92ff270d0c462548603233a117a003c2fb01aa001c18888ca80c717d4301806286230bec464831105f600dc1bf86ed118a0e4c9ef95a1298a22ec59595831d16226a1c9d3df025a25fa1bfc31109f60bec01b88c506fe52d445d8391069e22f21c8c62d006e4bec96f8be7113604741568b391eca2cca1bfc2fb19110c4617d96f901fe0bec1bf86ed06225684a62958321da045c44d80371d1631da1bfc311296a045c17d8037190631dc18e834f25f64b7c44d855917ce0ab488e836122290d3e05180b524f60b62188c11705f65c4a158c11708a1001e003891b01aa0ac40038311069e560c473835d80c222ca1a7c0d50562001c85a8896867f04b451042b1800e0ac409688548623045c158c94f000f0ac4003894b27be59ca0eec11703b90ac60038919000e0354158833f0622045c4a984fb2c72207c3ef91e3112a1ee4499433f8562001c096885286231b544a942b1800e252a14ec2ad2a9904d605180b523360b62087c4ed183658e202fc0a3016a3b7416c400781aa001c02f86ed021e04d49ef95a1298a2e2c36882b1016a0a7416c42b196862dac96f8e8b16310a7630182d7014609bc87082b0826b4f7c9fc8b8a821f017c376800709f60354078810f27be5684a8994c5061604d4368829d05b21944075429d895e1b4433482d70c06466caa880a3102a206c96f87730f8a2e641739279168104d6a62866916ee2d2c7af87770f8a464c09a82d90ca20a0e0308b98826b2ddc301920f01464bec96f8bab0c9a2e62087c66901e2017c00380d505ae56849ef810f0da204b44c296df0e723d7c18d94ff0ee6263440a8ef1010e17d4031cd8305b1017e06a806300be245409a8339019204343dc871300d20b644018283247d04d6003806301aa017c48a86d109f60b5c5c68571296a2dac316813505b202d432892fb16322c944058b82826b1b443018679230e207c5c192412af24bea02fc0d505ae19a409a805f01921c4c16c919b0507028cac3405f826a12bc368866901aa018c00384fb05ae017c14182d9016a12f432892fb17322c9414e862d24ae205c40385f5233e473c0d8867c853b241c5b7857104325752141c4af0da20b5c301919b2aa2028c40f881b25f64b7c3ef87c5173249e43228906826b03c406a806309f60b5c0879259216a113c26b813511be251c482815786362002087c007111d018e031891500eb04b44214063800e13ec06a82fb05ae19a403185030da212bca5a810f05b2114c301955100ea04b440a881f0ee608e43ef9241076a145422f83bf02ae3d7c41e4157930a277492c805109ae32c2087c2d7095e1b4427d8713019204b44c996390b8a207c4c687df0ffa478c4c540b1825a261203ac4af0da2140c33484fb08a6180c8cd9551025a028c40a881f103608e43ef92410f8a0ed428a845f08260dcc03a862d24f2205c05892590192043c02884d701ca0f8c2608e1a81630d3c97e897c80eb241c4c2841f021e277a031c00701aa0bec02f807500c60b6438980c9050602c2031c063014602c40ab828397a62d2c367821f86363f22058c90713c2330c028821f008e063c78f407581aa001c02f84fb066e02c416c80b50e260d54064807517a626445bb9593103620743e287fb05062c8497e8bab0a7a10c4af84283a5ce14fc5d5842b0ffa2ed2058c33701aa001c02f866909f60b5c482862d00c6028c1aa80752aa2088440d82ad0f8a02c40abc0c901ca130418840b197a62c8444e92fd175501d635c86cf0d622f4c272925880c703c427d82d724f6483c03a87bf008e52e202fd4b501a9001e06a8283000e045c02f951306165b7cad08d551992031405880a3016a018c16c40b19992355496f96591829018e07782d7241e1ed43df87230e4204049bb805b00c636bc3f58db080bf045c24a4007822e0a0c07f80d5000e5b7c02f86511732029e46f8061831e08049de905d02ae407202fc28301aa001ca89830b2dbe568433480ef0a1203fc27d82d705b2114c254860300be0314316806101464bec96f8b99014e337c326880504721f048fa83b5070a4c7467240a79ebe47f468440618c0619a427d920f0f6a1efc8c987730e42206c169942f01f9017e16c86030cd2330c0c794f30eee464c90780a325be2e64100861f20d1001e33482830dda0354ad096df0676001c16c80b50e260d5424e8113138a3d7c3bd87272446016c0318a1307d20daa003c31d0cd2142427d82d708a6180c089884f138a063c7af807f0eee1dec3b991930e4e205490792230cfe029c058806100c6017c2ba856b000d0a0e28e81170cd2035414180ff06ba0dfca5a829d120e33cc19f8f5f05b21ddc32887671a122e6214ec29d01a90dfe33486b90d9e1534aca89071ebe1ddc8c987671a12310c96f86510146483c16c435d81aa) (ReplayFast.packedGroup 6 0x22dc67d42219616313c73a80c91b1a0ab4389822105b1055e0ab918d104e20a48cf87c52c72226c08e89bb095e57620abc157095e0a0c5369639025a206cb3589ae850712bc334811d116e58e440a881b0ee61f147af95d917ed055e2768c5319562c3c62b82190ae21ee4b118e30811313b416b808902ae18c48c68827233e0a0a1d3c6b705b10e460968a1e85070b5c17d866906d608bc0c3955105b21adc7c08a68830f3e0465341578cd22c2c73a813525be317a044c2fb0cd213b416b8089063e18c48c69427104e467c8be9639272a030c4dd84af104610cc4b080631369030e17d82d70186554416c86b714c21ff452f40c3991e1ee453540898112315c257871714da13b4061810f23c625ecb4e8a0a811319a407f836b061608bc04495f509da29bc09a839081133f24655405d8252001c0ab805d0062382456895670f6e061a02ec157025219a400384e709da0b5c228831f0c624634a138827105a467c3ef9395074e0a0c04487b91baa55a435b805c8113001c16b8ad3029e0222228c2d71c1a30ac56b862d055a08840c3c6b70fed055e094800702ae00c47048ad1063e032439d818682af0c1c0948669000e139c37b84ed05ae24bc18f918d104e20b48cf87df0cfa4e541d385bf0506055c1a190d4874f13b428a91a7095e37dc35b8ad28507001c27382d7086627d44fe89f70ffa02920abc06702ae128c257877115a5055e31884ed1046104c3d38097009e572a06ac12d13cd030e33487d70fb21dcc8d6919f231a58e47af8cfe814f582c461400780160a0c48a80d501860bec00394c30506531c375861105b209bc31980a702ae407c98f967a82af597cb1e94c30bea3d2427a80f102ae0d6c07882d70676044c18e8a17100227120abc2d717ae2f4c5bb81571695029e06a80c305f6001ca618283298e09bcb2f86eb25be2e6405382528507030c00380d52cbe0bec1d382830843045c4414283a67a18cc80f965f0dd6094c08b828310f90e9e061800701aa597c1d393f9074e0354061800729861bac30882d9298e17d4b2f836b01e213a417d82d706161ce40968117132625fc4008996874f0354061800729861bac137863309864b7c97d8b748447045c09688368187249c06180d5044618cc3748f6904de465412a40c38186249a1d1c20704322fb2061c0c304ab045c4424209894a51820c6c1171701030e960892701aa030c0648633098646fc137865d031a230c204418d81aa582c20440c381aa030c16b8dff1c1635a470296171b42063466c831b0d6e37dc22984a50b8a0954613820d025a27f43dc8dd50a82082212ac12d2b0627f20c6d0b50c250356232816108ca09549ef83a308ca035412a933d27be0bec0c68f35074e2e642108aad250e2a02210c3a71732035499e8633263e5a640c7820101b3417406c80351dd50e9e06a933d02522e6408b8a2f250e28ca12ac255074e0e8e1328b1484ab095423283a705f6529c24882fb0b0a114212ac46501aa1bacaca846505f612541d38f3502520e8c2108254874f0e9c232449b948628f424bc6d507a112562328491a98e0352240d59b0749119630a892688bf016c0fa4403885a107c2018ac6888304b428a896b083e100e8f08aca8623107c2ca8ed6841303c433484ed0a0610b48f194df0fae1f643ee856d0ad21dcc11c919f0ff6585416993c718ce173c2f881910b1d06360c682090666100c06a4223818624aa104d381258206360c686b904120c4406a82230882117a111c0d505f6088c22fc275111d11462288b0315fe52b45404451ad32063c2de83cd0ae252aa111c54b0d7245e416c8633006e4e6419c84e50d6a161411185ab29f2237c48a884d120a21bc4a7831b01563f92188c9270413063410480d52c320c42225c1292935110631996ec84cb04a41324311862204a41d184218daa103e08b8a428623035419c86b50c661ae49cc84e505f600dc2c282230b5653e418888710daa21d2188cfdf0daa3eda111c633273213949d08ea0841308240c6812915aa1b54b0c8ad08413030c104418d831a088c06a894f081e2c5418885f50dd645e416c84f305ae4f1c40f924110de1bac8bc82a8881f0c442fa86eb22f20b64279863329664db416b93990cc619ec40f924108c61bac8bc82d9015621ba111c927031b063411180d5081e3cd4210842b82520e8a210c12904ca1baca62961904a9103e11183a79f220352188c6eb22f22502132c1171469095608b8a2f1486087c5194223860e063617d86148187002c31d80070186249a00fc2ad25ce150c00f880d0e7e060207bc0f10cd213ec3d540c3801618ec1d3818d1196001c2778117025204b45d08ad513fe1adc6fc87b91bae09542899617081e349c111852b0e9e0e1c07b80c3232e0e4c61442558c76001c08b8ba102522b5409689ff0f72375c2278d6b0c5a1adc1d388cb09de0954703842d0a7a4d3c1569583185109566eb8df9025a27fc08b8ba1081e349c2958de301ee4a520c6c00b031a18ec0038560831b18ec00382651b6618ec00383a7117e1b4427682d7025a27a422786b71aa2027c6cd862d04aa304401492df031a028c29a930684ab18b436884ed095e0ab493c8c9d243e095440384130792455c8cf8d97009e0c42132c63b000e0e9c45f812910d204b433486d109da0b5c21086b7108a)) (q (ReplayFast.packedGroup 6 0x4c1451e42378b8a126c110d1db147504c602e8389013d043eb3f91e2813f002c02e8007015e1bdc087813124ee027c16c8221022e59545c7409fa4ee032c2768da1013e04b4b4b89e9241a3652098c00b0cca1afc27682d71b660bec09896fb1e6a15c4b0e821f902a46b4a6594e0826304a4560410f8016001c37b80af00ba04c410f82fb24ee0b642529655021e088630194cb0ced043e35f84ed27c658e4087881f022e26543ef95a923c62eba10fc131015e0174495927701961afc3fb927b0e76028c18581ef86aa0a6a098c0070dee02bc33286bf00ba0b5c09882fb02525bec79a91992c7212bc40a85c5021e46b4a7e8cc71f3e0c3424d895f2c4e28ba098c0af00ba13b416b812915a6045c2578a370b8a2b24096896b26b2100c9aa8a76815f002c02e8007011259540a74089800e24ba02ec00b000e017404480af026206c636a86bf1b8504c609880c302ae0bec1328bcb05b21294246866509da18c408b8b311a6e205440f91ad0fbe4fc434d91e327b22e1c2c68b83086a2e12098c91d122e04c447f419382522a8a098c2fb09da0484064944f232a2f2c05182d9094a22f469b8815103e46b43ef92411df2469c9ec9251045e04c42098373021a135c2718cc107c6243a090c6310cca13b4a0a8d37025a205440f91ad0fbe4fc477c869b23c604a455d858d156e25a421e81ee815f2434044c05d011204840578193022e224a0d5c1172831064e05786bf05f613b416b819317960b6425285c5001e4e24b1c83d1102a207c8d687df198e478c08b80b116de2dc45b991db1681003e27686bf231a209c8cf961d0ad258e418f8669094a18c4411841f0866509c2e28503022e003c599970f12fd064e0c981172839064e35f918d104e467cb1c8f34815f1afc17d84ed05ae02bc483918d063e209c416871b23f6455c8cf87df2c3a06348ca8bcb01460b6425291a724a2104c1b983c90ace03c40cc80fd008206ac1f58c92831b04a443840af85f60b5c0c691951796028c16c84a50b8a02bc16c84a5232a028ca2780c909861afc276812d117634dc09583d1103e08bc09887df2482043426b84e323c614549288cc108260dcc1f18d6f1aea17cc4ee40af894a171435f866909da140c318918d063e208c413841f233e58742b4800fa31a209c8ab925106de47ec38d8829063e18c459a860d0bfa114c33480f1015e0f6c07e8199046e00fc00782eb0e1d063616b82fb02e204a443241718d7e19a42768631231a0c7ca138827233e45f4b1c93950bea04a40968a6114be258422183b10239048609080070daa255a090c0070242053e08b88988243001c4ab80071216001c09082fb025a130c42b92e50ee223a410f811c8243001c752408980ba001c37c8af9011204845d1938102e2053ca4f4171822e2db20a7c66909da0b5c318918d284e209c8cf917d0bea48c408b8b95241a0932044c00715f21be402e8929125e022448040d58f3e1f2a044c0f10cd213b416b8631231a0c7c09488a9104e20b4a1391fb0fbe066404484a5074a18440a7408989da467cb0e855d22ae1c6ca1385031046107c02f861101920e948df83db014600fc38780fd24a21e44292405f95921104563405d80ba017c04480d502af045c5c640d5800e139c061947d05f60b5c09481170cca13b45988a3527ee34dc09a92fb09b5030e08b8b928113017c02e818c80bf017400384e709da0b5c04482fb00be030c06a8907231a209c094919f081e45f4b0e80630512045c0d840d5895e0bec33484ed05ae171406a938907a258e440a881f235a1f7ca7e8f9f23c62dc45b9858d086a2dba06ac4af0c5619a4276918d063e209c41486771046467c3e286032c72576416c8f351136194405a806325fa089a061d3e32cc64634413919f2c72223202fcc5900be045c5ef405f85f605c46548669018615c406a805f02ad05c608b8b7e82af12bc2768ca92c72043c40f881b0fbe1f148f195d901c22e6496f817081ab045c52440c381a23c62044c00700ba048427384ed05ae4e045d181e9104e467c8be95a716da0e5c0c9405d800e139c02e8089122e0bec27682d70252030c33280d50c5612bc0ab85712c3a205440f91ad0fbe1a6c8f185150b1a104c2d982b305b21adc95b859303df2aec53a914f156d055e33284ed14ba032409a871301ca0b6426081ef18fd03565608c871aae34dc096881513de46b49728ef91995030e2768d5b1b8e2b14316812d019227cc389920d05b236b430191868113243402ec1290cd2001c27386f709da0b5c02e890701120bec06180d502ae061c31584af0b8a4fa40878967133e277429f8063102d055e17d866905ae22dc0ab862b095e1714110963907a220548d68cc70d3632fc65e858d0ff1088617d84ed14b631cc3dc80632d2e31c20abcc7b0256331206ac4ed156631f46c88c0f01aa1ee42b882192baa35ca061c2fb120e0b5c0ab80c3030e18ac25793e9021e1c5c7c089be830f04b44f140c38cd213b416b836b045e331c413882d233e1f7cb1c939523c6030a0abc6691566364406a813525bd022627682d7154a35b46b484af07e61ee435b826105661fda02ec1290cd2001c27386f709da0b5c02e82fb0112055c1108631231a209c8cf81872aa20b6414186b71fbd0a0e31882fb05ae047445b86b71f021e3a0c3c391030e) (q (ReplayFast.packedGroup 6 0x740cb805d030e4b94177c3350e2e097e02881fb83f6175478b41878d7e007402e82d72caa0bbc186825f06de0de42fa9475102a46b48c692a3030d0de635f830d0d6e0b6416b836b045e063c84f906b0c0608141a589e286df0c7c191940284bf017400e82ef061a595406481970d6e0d8494584d709c6015cb5c805104be0cfeac285e31e2d015e00e8361032e0174003833f00ae320478b8be90693177c0b2433f86c24a2c27184df09ae032435b819700ba001c19f843700a2561431c9602867f0d84064807302190c3606491bf0dea513c137867485df007435b86bf00ba560c176861f0cd20b5c13bc0c9241a09dc2ab813502ca22c2176c0c905ae46fc37a96e304de3da411786291f010bae5d9841b178d0b0637a841d01d50ace094812d12f502be525822f2dc50076094801d000e21da00ec197060e017400e80af02520acc08b86bf09da0b5c519831f231a209c416919f0fbe5874a7d8567147604b44af91f3147a50ac51c94a90ffa291439d82d8856703c408b86bf05ae04a451983c3145d02be00e82d7015e04a4126c237116e1c2a11bc6bf269a3e0443040af803a017416b86f50e2e1bd435f8669025203c4057812d12ce0f0c4b1421f863e0c8c53940af81e20dac185822f2dae0f0c8fd88270336439c2c681c31555007602e9655015e09ec10f832f0252087c078811706921afc33484ed05ae090442d8a450c5612bc096895f046e0b6414d8a3d049a1f5c3ec87db235a467c3cc92a528ea5874a7d858d07e2166c2cb85f70c02159c51d851f088a1ff43b6878d0bd228e429a841b269e340c1cc82c1003a0de214dc5a32bc50936a8b942b14761ff451c4237895e1afc276850308a6021c40a881f235a1dfc3ef92a5076a14542e483ef1479087e08b86bf05ae04a40ffca2f1f0e2912091c62b2d1902be16b86f52df61c0c16c8f21094a04a408b86f50d7e19a427680af145e5b5c3bd91fb0ee61f7c41388150a2a1a7cb0e84131db102be18596e280bb01744a780af000e01744a840af80ba02bc09195a700162e6a091c123049904fe97d920d04de48c2079c0c508a603cc25383870f461f2439283f52445048e17d80af0cca017400386bd046e1bdc09f8123190636e410f8d3682471af417d82d702462cdc650832529fa08444138063233e07fa091c6bd0cca04ac69b8815235a463414d832529fa1a7467a8d870c52032c091429b8d7a34dc40a91ad231a206c3e284fb17aa2ddc1a780cb053649dc16c429b8c561af416b8027113a14fc5d5915d16410a0e8d694fd233108de35e82fb015e017409f82370506320c5c58d5523f234da141cbcb05b20bec46286bd0cca34dc40a91ad231a0a0c5bb83250e86044c34f8d7b13c2163403583b32bfe35c41ea8d76827f02bc02e8b1505f602bc09f8f3483ff040c648413f80ba02bc07882fb027e1af43328d37102a1c8c8d6918d03fe0174192888e83ff1a7c34e8f230b1a1224144832f032a07fc02d806b02022f02144cb7702222ab209fcf350d7a04acb4c40af80ba251c057805d042902be057805d000e0bec35b82d9027e1bdc38b86bd0512320c6648db91a6e164ca788814851313cc35e866505ae0a24ac9955119410a2635e8815235a331c46f413f815e0bec02e9655027e0a24972833500a209b44628585063e1e4a09fc6bd1906355469b918f027d0a26b2a86b705b213cc17d86bd0506209c8cf959311890a0e663918d198502be02e8215015e093602e8946815f02bc126413f8d7a1994318816b27e2402c664813f1b61093602e8914815f0bec02e8007015e1bdc12688c4815f0bec02e88c5015e093635e824c815f01741b080af0d7a34dc40a91ad231a0bbc9d240af8d7a04ac02e88b711bd0176057805d001624b2057c0af00ba0e3a057c0af00ba0bec465800705061bdc27382891cee37240968a2925ca57d46824289800e0a0c27380af00ba0bec46582d70512370473980f10c563dbc67e92e5067d0a26064871305b20bec48d88cb019204ac096822f021a016ca2a828920fa01a46734289939201b450a428380ba001c48d828905062572144c05d12a90a0e364805d05f6232c09582fb015e513c064822f021a330402e88cb05da0c7c64040af80ba02bc7de426185ae46e49ac80ed1ede29e2057c05d0856017417d88cb000e027c09886c9015e0936095905884573edc1c140af80ba001c098809f05f60d840578875118e3eda057c0af119504c60948b10815f3aa453c409f82522b0a02ec24d0262027c057805d025a08dc11595a704c2002c5ce4261806249dc9ac878504c2002c6cf426180160c8c39d8df4849b04c404f80af00ba0b5c11b965524ee0b6425286bf09da045c0968b8d17b6264c1a782b32b524b7c5924131813e04c4094800b15a104c604f8533000e027c7ef805d03564d64b5285ad05f61e3c19880af0d7e0c8c098913f212a063c64b413180ba027c0d58331000e0bbc37b409f80ba027c11b813100ba02bc126800b1b65093617d86650d7e04a408b812d14ba28d44b4960d28524d64b52881500b629d44848aba8263017404f8131046f001c8da939f04de3a641b086f8826302bc16b813127020bec79a84ed0d7e58e440f87df23c620548d68cc70cca140c08b80f1025204b45178a3912be08dc23884770efe1a6c1da858d0b22) (ReplayFast.packedGroup 6 0x152406c8201181a08b461c40f3803a21ba077c0c50c62114c28380f3251d026602e80ef0016007449382fb29460262077c197060e045400e805d01de134408880ff155a18c499d85f5058103be08a80ff00ba007458a832501de03fc37a866505ae5a14b4c818f2dae3e043bd91fb09121c9c41381010d3e077c835429b887e199a10dc0351a1d026617d8a67166e5bd437a82fb09f60b5c04c96fb193231dc25580ab023a2cd409ac5f50839045600e805d032e0c1c08a8195026a052624c8abc826b35fc37a80f105ae4e9438b83c327d5045600e805d032e0c1c44786f50cca0b5c1b596fb061608bc02b8abd1aaa1c144138829233e1d9c10d87e30bea107460a405785ae03c4b6b83c323f6209c873869f022a35ea00ec007003a015c061800b00ae007409a811716620bec5c041358292015c00e805d022e199435f84ed05ae2e049fc82eb171e18ac257813525be4beca1c8b830a86205c0318b8508460dfa02bc057000e007448e42778556595a02bc00b00ae1adc0a4c01d00eb04a4433405780ae007403a405780ae007448682d709da007435f82d9116e04a40a487b92caa560c14d866504ee0c2c1b08705104e467c0438f9d116109deac187b9003a0b5c1b582771d360594451429b9aae354c0138c0882932b0453a829b0c065a940a4832915450a6e3328ac114ea2aec0438089a31e318a02bc05d0d7e022402b81e9003a102a0f4c2fb0dea07ec14d40a5825a04a44b440898d7e007402b890d2c16017437a8f9d1145015e02e801d1b661bd41b596fb06161bd435f82d702522a8c3828827233e51d42fa841d1f3a293a00ec00b003a0294044401d8016029408b888505ce007405288bf00ba0b5c096833f00ae07a44ec89fd0d6e10a20f4c05700ba0294173801d117e0cfc06486bf09da1ee41aa907d22f6019c18584e3037a07a438985c9105a08243ef85150902002439d8de086ab0b9c3dc805d003a029445f8057067e032433480070d6e0d0c6938209021a0d540348d6329420e946698c6f1bcd015e02e80a505ce007445f833f025a1afc16b92770722388c02b439185ce49dc02e80a5003a22fc19f84ed1a4e1ee49ac820906aa334c24093551bed0d5635f866909da0d5428a87d922ae467c8f5892a86ab0154191873b12550cfe09680c90d7e19a416b8bcb237e028c5c4833f051e276219fc6bf0cd20b5c69387b9051e357c6ae92951ac50b9e00580a50c2908fe28183db0782469a04cc2fb0131029600e82fb00ba001c05282e719520bec01b866905ae0d541c493e3026a0cfc11f8827233e517ca3a433f8cd204d401b927723120b642608087067e205440f91ad0fbe53f48d3842f12fd0e2617d803705d50d5617d80370cd213b416b82eb27c618ac257813525be4bec44d833f0a86517c40b433f822e2cca175c6f506a90b9e05282fb003a017400382e714da0bec003965518fa560c08e42e785f60b5c0d7829b05ce26ec35b82d9019200dc3348135010e039440a881f098246b43ef918d234e26c42178c7085cf0a6c17d866905ae0cc48dc84cf09c601444dd86b705b2032401b81350c06021c072881f09821f7c65889b3234d0a6e17d86f503f2152c12941af85f65954ac1811d1175009e2a18026814b007417d93ee8133186c20e825280af02944fe401d832e0c1c04c8007035e076c02b81af0132001c00e8c57032e1b440fdc0510345007600e805d00ae06bca27811f03f106be02b81af01320074334800705ae07ec14d82e707124b7a173c01d035e015c0fd829b0132001c1c881fb1732015c7ce429b80ba0dac0038347036e07e41aa802917320a6c2898ebc853702442ed81fc83f7001c00e809900ae0dac1179583072d015e04c80070536076c14d8361032e017402881fb003a1adc16c845306c24a2c27180ed09ae065c14d80c900a2017437a86b9035e026433484ed0a06001c16b80572d720cfc4748c57010e180c40a881f0ee61dfc3ef924105ce469cafb831b077e35e202bc29b00ba1bd40d7805685370d8402e86f50d7206bc04c801d0cd213b400382d707320e2496f92fb17320ec414d811717c62ecc5bf82eb0c5a150c63543b1822e2d4c9438b7e87330d84003907d2b0623a41cbc061116906be04c80072caa06bc0ed43918da231620d7c01d2caa58f404c8669000e0b5c1c4801d035e0dac96f832f07210e2609a8c5883b7045c0968998835f0d8404c827b000e234a0c3d18d2546598a04cc1af0d7e0d840d1801d030e076c0d78197013201421aac1f90a9603aa0fcd4330cb209bc1aa409986c21afc16b838903f202621c4c1b703f300a407541b789864b4ca4780e0835f076c0c381af0d2e320418f8325016106be02e801d035e0dac37a81db030e065c16b829b013200ac0fc86bf09da32040db831f064a58745b7959716e507e666081f881331afc33484ed1cf6038416c8135094a598c318831f231a208c41684130e4e026402d92231129076e1e581af8712061c02e81af0e720d8403786bf031e3d5c83581db204906be1b5806f072e1ce40ce818f035e17547aa81df21250e5e191873887130074ac183888347068c7968eaa871300741c48187000e0d1c1c8d63d019619a416b829906aa04d4458806111c90e2602e801d030e0a4c3fa958306f32e641b5834903390dbe269945c830f)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3e28301117e11ac1048dd31aba373410395d906220e4c60e402789de063c0188d691baa009c18d842d23c637843eb87730f5a53cc26483f71bda01a421c83bb021a1034354909881af262437d8343021a016c03485ad01ae03cc6d2938b1ad903ce242817d227d035e3c28cdd19a651546684071815e001c18082fd05ae035c0dc80f314ae1b5c45f812d02f601c47c389fc81e7001c06b81b9013202bc17e80c5125e001c17e80f30d8a24aa079c7b9000e0bf418088bf05ae243406cc4ef0a06063c335832301e23e040cc847d0c561dec8fd8dd50fbe1f1c413942b076a1a7c4898dec81af026422780af018a001c17e86fb13120c0445f82d701ae063c06c800705fa0c0445f95f31c1103667c0812b0c56381206bc00705fa2432062c00705fa2352057c0070602026406482fd098652c49678b890686043466088d5015e0314377811f24b5031645f879519023c5c296868904fa359c0d140af800e0bf418088bf121a582c0c7963f249e229204cc00b0039009e2138748803b04a400382fd10d1001e003801d129d001e0038027003a2572013c00b004e045c00e8896804f0264013801d1259009e01380c9003a017417d8335273a1c5c12f88ca8133026400e80af125a031400e891a818b007417d88cb05ae239c06286c512b103160788f81078618ac6c740af8132009c00e805d2caa336c1838da3045213bc9aa812d13fe1ee46938dd70846378a04cc01d1236007404c88cb05f624b204cc027019246fc137801d00ba001c0cb8307083a0bb41ae80ae804f002c00e94710132009c00e9471003a10ac02e801d05f6232c094809f95862ac4543821f0cd618c47af91fb104e5b1c3518af50b1a04b40e18978804f009c00e94710133007421588b7003a08aa013c01d004e0264a38801d0856007417d88cb013e1b1431582d7015609847db40ab9f022a1a04cc01d02522c32013c01d004e232c17d9470804f0074215819700ba35fc183401d804e001c00e895080ff091c50e4027804e02aa023c1130a35009e01386bb003a02644a5402785f6007401380471e92011c013801d27ea011c0138099003a015c03f862b05ae3e0439e80c501e64a4c108882700c6467ca7d80d702262ed206bc62b141a2644031933a818b0cbc065834f03dd01fe00e8027008e065202bc35f17a9011e17d801d122a231402e801d0132009c17d82ef00ae1adc16c82fb05ae011c315873b1f020c2c18f82931985011e07882d701ae33d450c83230786011c6c3833100a23c9a02bc2fb00ae5bd453340578292015c19a836b066a0bec12f405781e20b5c01e862b1ede4faa01ed3b51601009e17d8099003a01740628057004e320c59b8ca1064a53f41a7873b10524bec96f82d90f8a322c44d927725ce31da013c05d003a026406280570cca001c16b803d1b722e2c03f80272a5e4a4c108882700c6467c9c38dae804f13ec16b95a924ee0cbc6d482d906de009a03fc01d000e0b5c757807f0ab6084201ec05d003a0264062803d00ae0b5c1e580f312960d3c06ad45f042100f602e801d0132031402b82fb000e3abc03f803d05b101fe00e80071d5e017493b8651068e0de201ec0f109f6199428382d708a61cec4a680d719ea2f5403f81991f0253fc3bd91fb0ee612243178727104e2054080869f21ce3bc401e859901a9015e16b88b72caa1ee435b958305b213cc0d780571b7236a4013c0271829015e332805719ea3a0c66140c585f6031479a80c50132007402e80d9162a0f2c079866505ae13ec078811505062054a7d867d23320444a7e873b15ca2ab441382d923e61ff48fd8aef15b206641c384b3033e4c4476083611d7d045607884fb01e6199416b8bd514822ddc94982af104e584c8fd919f2c3e0662079c31f064a2dda06ccb1505ae03c4832862b1ede5a62062c2fb003a231400e891500ba007445b96550cca237c02bc32300ad026604c80ab803a085204cc01d122a017404c80c5003a02ac18682fb0dea07e41c4854b173201444268217008e122a055cbcb05b21bd409f92e504da02ac035c06b0b4607f2055c88f126224e425380aa818b0bec04c805d003a0364062803703d1031602e801d013203640628bcb05b213cc229963d0dea1994283800705ae0c3475780ef0c62044c5a5818f2dae3f9403f91fb01460ed441396c70d462f042c681b725e64c0c01940ef86762dda062cbcb05b213cc229963d0cca141c16b89c513c25b5c191818f0c621ddc3bd91fb00fe1c9c41383b52d8e1a8c509858d26062814253830d1322031491194f70f45036602e86f505f658f4003958306d60d1c117825300c222b2055c3250cca13cc07740998016007449380990d72007402e82fb006e02ac06c8665032a4e9438b863127d60ca4079812513d65b5c3bb91930ece1f8c4d3841d0bea186c15440f38cca0b5c55e8973031e5b5c02382050ef247ec3a5882703825b1c35185670aea2bbc2c6932915c9036605580990d720074b7d8194815700740798111111e03cc02e96e30616026417d80370d72199400e96fb045e02ac16c861b22ee107431480d92dae01848fd88270d465b1c2c681c3187102ae27d86650156245206ccd55083a09dc60a40ab81565b8c11796fb05ae03c40c796d70eee1dec8fd91930e3e209caf780fd0bea010420e86590536) (ReplayFast.packedGroup 6 0x46340808827037609be38d919f02410986008825f800e535a129c09105f200da128c3391cf900461168010847306eca60422d8672035a10bc9ef231a278a102c4fb0471057e2d8815e83f316c43614025804a23820fac45b059507be33596d683d31b24a2a4119855e04620b9c17304a1050e00381428117001c04541e18d7a34da0efc361216107660038f0a839b001c90a41c3800e581a0e0c00704f106de0038272835f001c18441ad800e0c0a0d1c0070609017602e952a8327001ca844191800e0a920c7c00704e105f61748bea82f713fc3044171835a3e0a008c13f002103ce07988ca827f0cd406b413d9b861b146df413b882e2bc2080c0f105ca3dba05cc9f305ca26f2008c011000e09c405c861d04e503de2c081c681b30ca404e40c5a69a164c5608aa3095e0ca48d7841f084e10b455d8ab923c22ada052c5f50ace49b2033c22f01ad00460528fbd014a0044033812901b2241c0038b0b1506031435f86650e0a209c8fd80f7157d019e09486b9014a019c277813c814b023c05280110dee04040948a87042625e2080c4ef000e5a1c1b1830b045e08340948b1115622b0c52986310cd6509c09d8ade814b029404740f781e20ba41a040a582521bdc05286d50022019c27780072d0e3f5406b820d061603cc0808ac514aa19a4174813f15da171407b84ad15ee4a74570413f8daa013cae681cd15c2159cafc91e282031b542778101104e20b438d919f0fbe478c0908a4f02762ada090c00701e20ba4090401180223ef40088007027e04a458586bf219e0ba455f413f8022019c27786b9025204f60038b0b14d2403c1b1890706161c1455f882701e20ba438d919f024345f4b25961c8023019c00888cb299a019c00886f70456232c80784ef000e0d8c185822f0252001c5588b11158618c4335942715be048409dc02d1d6104865588a53028a5c22008c1290022029602580a4822b48940fa40a5814a13c417486d509de001c09682b312ce05ac413919f1f15004604780670dee012c09480108203164c0cd401181e6001c7ea863b0daa13bc28180d70616040400882e9158a05ac33286310b2620ac41694270ff61f7c55b81210a2a045420f80691575048636a84a50a220b642e6861b08ce1f4a08ac51527b2104cadc8ab88023001c7ea800b048242c408a8ac50242054c1628fd90ede1caca1b813d027614a400881d8824349c452a4115800e05ac413919f11ae45f2080c00b000e09045518ab301e219a41748cc70b263ae4858882721960b0c8fd919f0f8616b43b6801d1a9e040c1f68191077103ce52d8a6f14ba0ba40b840d9800e588206bc00706c5031658583291505000600090ce815f2afc1a58b0a814f04a40cb80991f9204ac098406780ce026e37b808f800e0db2033c04b00ce001c047836d032e14cc35c812901332b0c0908ac4811f0b9404780918d720002047c2e501e2023c3c783c302522c2a047c08f02560c6c7e48130811f0b940cb812900d72a1c0b88a8880cf064c02fc129120e1b0c559812b14e5012e0039686803b0c8c0cc4007800e0bf400e8214804f24a436d892a803b009c00e886c804f001c17e8255003b002c00382fd025a21140038027009648cc00e84ef05fa1ee4035805f123e01c4033892b0d8a24ba033d07d0616001c17e846b0f7208249ac80670a2a1f5c8d6892f25462432038c41b1245019e6f68da11c1a35a420d936080bf45ec27284d700ce1ee400386192c161bbc0fc81fd0cc21a32025c12d000e0bf4422801d000e11ac277802705fa42d43dc907d26b20824185804b1312017c86f891f011e01c4486408fa16a24ba038c00705fa19aca13892880bf36847028e0d1baa35a421693608097009c00e917b09c603b426b80c926b2019c3dc90b5000e11ac17e8301117e0b5c48691bf0146247c494804b0d72029c92d404b89de478c3eb87d9235a1c6c9bb80fd03c20104ac2843926e100c69ec805e804f002c00382fd04aa001c17e8409000e0bf44868007013211ac06480af0f72009c01880c506020bf445f82d701ae0364025810709ae138c038808f124a03cc48f4071800e15ec747404b813201c4003846b015e1ee401380c505ae0bf418088bf0062035c06c818f0096144c047809101362494079d48d1241026e00382fd088a2404838907b04fe408a048c0070f720452047c0070fde03ca025c0070dca1fbc17e8301117e063c2778101009604fc20d8387285642643eb8445011e02443b987ad1abe026c2648f5e827f001c08ac2fd123d012e02584171e56023c84c40d9800e0bf449740d78d8a0362013c0990f7201c4057800705fa0c0445f846b018a13bc3fb802708a6367c6d08d95040e14f436d95d5062215cc6cc8d9700d20eec08a4027813202bc038800705fa009c01886db125100c600382fd1255009e003846b0fee114c27780c505fa0c0445f80c901ae1ee4013803100d2041c271891f1252045628182070a7a10b48f195d50fb61f742b987fb24e6163420684110872123c1c28d5f0c5a0e72018c45309de001c17e8301117e063c23587b904120b5cae391a70fae1f643ed87dd0ee6455c3e287fb0062040408a8907063618b497382cd23ea309414092df0052193c77680a3072a494208ac2070b2a49ca080c00701e70bf449140318f72001c17e95c7234e)) (q (ReplayFast.packedGroup 6 0x478c2528ac7159a58c48b78ac908322b2a053c0cd0016017c56b80ab00222a3c2878ad50cca50245668ab5014e0d340dd40a780be002c0088a8f15aa0bdc37c8ad115ae29dc2c980ab09de2ad40d18cc7226a20b42d684050fbe4744b12405f825222dc076805f0022029c54d8b0b120e2a0c55f925d1f7602bc3bb858d0b3a08ec8c98af100d20ecc56d91dd05b2310409b95fd15cd029e05386c910ed029e076805f002213bc0538ab31542031403481030de22c3ca93862d024e0b6427f810b04e6454425c8aed2bae4f2a085c42d0a7a4d3a081c01100be03b40538ac515420b845598233013e43e417f9407040e29ba062cac515422acc119809f063613bc2d68af70b2a107c88286f1161e12bca93862d024e14549a7940d05b21f5c29e85f50ec61eb4139914908ce121c9668aec814f0044076809f09de029c0348103269a031410f866b284e09cc2d483b28207029c00880ed013e017c378810310ce03c410f812b198e19ac9d582e114b6209c17f91fb07cd040e3788011013e13bc5458a8d195e18c4095866b284e296413995b7087a4a745498a4d084e415a053c01101da027c02f84ef0216040c06293ab1556029c557410b8b5a027c37881d70256042ca5e8a5883af164c2778abb1546107c7fd863122822ae4b6c844304e5042e2c993ab02560b8452d82ff226903b609491b901da4d64b5285ad00be208419880110476042c54d8b0b15062afc5788b0705c20c8c2ce862b1ede448c17f8a68821750a402d935910425a9419884ef10ee075c1018593227e0c8c0854203a852016c41096a526b20044277810304060b84085cac102162aea101c4ef26b25a94410942900b6075c1308351040509862c982070212432a101ca5d14c6029cb7841d794fa2a14085c41f07fa12bc8d1410394e22a3454a8a9d014f107c9aa406b8c620ca4b68405f8252080c008806b116e017a035cb0b120e2c2435f80ae80bf080c02f801109de07e404f806b16222b145598aa101e603c41198669271e029c17196150e0e2c3c2fa877b14aa1f7c8f186590a9e09ca035c011040607e404f84ef00d6042c31893ab014e3be456188270cca0bdc8cf9409284e040c33d82d904e64f5c55c410b813e2a8c10f810a813f027c539406b83f200442778a8b14e22a3454f81d7195e18c42c98ef900d632ec33594271056296454982730ea2013c22195cd012e117c526420380be5bea04cc60505ee0c8c108405f825222dc00886f71f961ae404c830b045e042c057805f01e6075c9d582f71585075e54682e9153d017e00886b90dee017c7e58099061608bc08584ef03ae2c445628aa10cd203c438391e714aa1dec3b987df102a478c79982732b9a2bb20ebc0110d721bdc7e58099061608bc08583610b2616ec2d6806903a9042e2778ab11546241c5598a8b198e080c413882d05b2467c3ef8f331de2478c55485f508ce2a9a079cb1105ee2a82053c32906362b1204cc0110dee3f2c35c8099014e02be54d8b0b27562afa053c011013e13bc053806902160434271849d23a21f8413991e30fae1f648d6919f02d62c445628f3315d9029e2d680a7158a2a8457b831b0466075a053c5930652410c87e409f94e22a249d58a7481331bdc7e5886480d72a8454f8571013d017e0d7968900221bdc130805f04f206bc35c80af01320d8c035830b014d02be0578a68814f029c079405f916e017a13cc27914ba0bcc546427985c20b9452c405f94b6017c55140af815e1e3a139ca9115c22a9c9d58ab684c30cc411cc1af06c508ae497892112562354494842726a906ee277800b15a62b5c5688a77095e59fc01841599c8e1f62018d1e3006104c60058868802304a4005801110d102ae56886c915ad027e0ac8ef88023001cb448011000e027c9bd80070022470c0dd8131025200440dd80ab013e035c12f822f000e13bc5618383161a56c49aa8aeb08464b5456f409f800e004490481290376232c003801123862c44025809e815702ac008822b0de65332115c1bb038704a443a40ab802202ac45b81bb000e3f8411540ab838606ec00880ab025208e446593e714dd08e600382390de64f9c1189621158a29544bd8ab305ca383a11cc0072a2a2c42055c1c30376004400381290d8a02ac4658231298102ae31580ab0de658841b2822f0202293c14e8aa281572b0c17280aa84030b9404841c3838606ec008820102520ce4587906d1621080609481c3066208e40e18331037600440039209013d070e00881bb000e070c1b286ed0de6232c73c8d011b8a314417282010646430212bca7315562aa42ce8474842f085c51341bb827e06ea11bcaaf06362a120ddc011000e470c09480070376024435f82e9158906ee433812d009613bc06b830b045e09840dd82e901e2259c4bd8977078609dc4b041bb800e00440dd826109de012c06b830b046e56c412b84af04ee2bb40db85f51de24b5440f935315c1095e33482e9161e2abc126c28f0146063a11bc87705d209349f741bb8022001c8e18129025a012c33984ef04c206ec4bd849f12d2258c4bb89670c620c7c0808277047106ee433804b000e0d8c185822f06da1ae413984ef05d208dc0dd827714aa2acc156825684ef19a4a70826f84de209a11bc2e9000e0d8c117823714aa3a14559427389de2c3c5608aaf0c62) (q (ReplayFast.packedGroup 6 0x324009806501ef5ae4036c02903110196032801300220ebc2ac810300665954a5e86b902ca227c45a88a327562282032c01300221ee42ac92e50066040cb2a84ef02ca0194036802517d208bc07b8c07181e314c61a95250546042a07bc2070256306474a8c1280db0dac1b1810900c900ce0098137043a13bc00896550206032438982d9026205740198a2313da241c8c6882722ae12940c840338036087425280c9000e00ccb5c8363061608bc03687d70fb646b43cc821702de282c4dc80f7142101b628a80f7044d00ce036800706c60c2c1178033135e279c513820d013b051415690288067129410e8007019202742608033014605bc413882d0276455c3ef810726de3b4c27285f50d2a211a0b7c21726b64cba09dc4a5104e20b48ab87df24a214541b9841300e60e2c2a983a8813b08742ac813b085a276c4d2809d1411057609b8051000e069c41d403381ca13040194131830604c209dc21d0a2a1f5c8d6821726b60574997813b135d05764f692a3144504eea1a844913cd01b69cb806d00b6215c42881e9109104c600880c922b6004c2ac8137000e595427783630616059c4d089a9133e26bc09889a4826f0044009965509de04ec3dc80290ab2035c1858165026d04ee0c187b90ab21ee406b830b02ce04de45188af116a229c09888a08207004408180c92d72004caa04103acaa004c27386f7020604dc7ce899d1342267c4d5938f135904de08180130dee139cb2a8011026e00a4015813b005200ac2ac836d05ae05740518029005615640b280f5805203d20aec36b0616032407284bd05b2189c0b28267180e2fe4602873b180504ee2ac81af027644c42348be6827704ec17c82f305ca345a09dc8cb023a0bdc1748d06826f004406480e901c212f405d41038026026a076c61f036d0236046883e802700440768013026e040c42b86c910a1040e8ca944f0482040a09bc0132caa00440768241026e0232009c011289e032400981e708aa11fc6888164802703b4b2a8013011b215c42193ab1081004eb2a8011232a513c05180c925ca1154046810d045e34442d4813b002606bc0b280f5914658d445a80f51141004e0f68013048a057209dc2f705c2246a046c0112caa032422a9195289e028c6888165011a228cb1a88b511420b5c0d780f58cd20a3a076c0f50d7204ec6a380ed027b52f4079413b8d72023a09bd195289e040e37880bb0c2e344432c40f581ea0044b2a84ef107e03243dc8103021a0c2c47e88ed11e223ac47b81318cd656aa081d2e50f7201a446788fd11e223acb6e88f281eb5abc277801101921c4c16c8103094a46540518857108621540db82e90bea03d2081c4a501921c4c003944f25ca11543dc96af070234440c885a922ae1f648d38413011a041c26b84e3081a05cc1f182a707c1023604681650c810046094801081e7031401b40ed9a321b2468a40cd85c204f436486db1b8d03160a18200815f275436289d08157364c3628d8e814f17d48ba4031854659b2008c12d106a04a4098803127be04a40088031067202249f380a70da61b5436d8b0c814f0334053801100620ce404493e7015602bca7c806909ae043424993d2815f0044018833927ce022405380cd01da13bc05780c5020603cc09b8abf15824f74a5f4137814e0044018833901124f9c07882e1026e2c1c9c78b08826f4f9c43a813582de11c42e24103920e2ac45578aa305ee3b22076c03106720334053801101124f9c05595af019a029c0088031067202249f384ef01da040c5838b09271e2afa081c01100620ce49f38089014e13bc0818ac127ba39fc55b4103814e0044018833901124f9c277810323c61f5c3ed87730f8a04d458682a32b7904d60538233002200c419c8089271e585445b823682072b749c78ade81e72aec57a938f15e503b64838ab1155e2a8c553958f0a8d02ae27782d9017a02ac31380b303ea464c7d18fad1f36206c121827d275a4f1c55140cd80624d6495d96a50b5503165738ab915d22bac25794d10a8d02be0578427027502be573841f15c50226375814a806304a4018405f8016068c048844705ee0b846d14031801621a409480310462017c04480c5015e1ae400880cd158a1c5c11880f301e22c443348ab315121c1cb0c84ca819b1ae4008815b046213bc28186bf15ea4eb45618ab101e20c7c33582e11f764974048858d0b3a1df40d783e9045e2bac1db8ec30999031602f8031046200440948004815f017c01882311afe04a4044409f9a5e352a044c70d0989017e09488b7014e0044018815b011208c4277809f00be2c445628ab301e619a4078831b271e1c1c1718b0f026a295204cc4af185d017e1188867013e02642ce84ef043e19ac7dd819b04ae2ac4413882d2812467c3ef82d9242e50ac2fa805e81332aac9d58aba8113029c01888771afe5a94118809910c202bc56193dd15820bdc0449474815f00446bf8331099e08c4277866b0646439c413882d22ae467c3ef942b015602bc25c93d2815f2b7490c8ade815713bc16c872903ea2c6a04cca7d15ea2aec04c8af2814f0044431405f88ce09ca018c12900be00440058a8f15ae02ac05393590016017c0558ad700222a3c01880a7954a4eac55a40318016017c0538db3019a002c53b8ad101562b5c27781bb198e18d441687df0062) (ReplayFast.packedGroup 6 0x379c6908cd304660a8c28a82e106361f5c3b187730f5a0a1c16681e525e100ae008815b095e004c277800b005601b4a8b87d70fb202e43d687a522ae00a491b8d1b04ba32e2036c00b1abe049c68e4055809a18ec00581b9067a4aec39a81a3013e426c31391250bba4334897908d03a60152004c08d00d2004c00580091a4237ec03693ab26b2358a004c011002a056c03484af002613bc005800926b241f448f807121be031c1859503278a34a2004c4ef001600246e58ddb1bca333c20d9354801312bc277800b001214543ec9157246e346c68f8cb302c634a2046c069002a004c008800b000e0234492891f0702040c07d80f51242028ca2f84ea81f7574c07d41038c7603b207dc445001624047fb892f09ae138c18f873b07c215ec49640c79b96357c6ed8de508364aa2046c069002a004c00880c900164d64227818f014601b414c80f511aa24bc3148d27020222fa036c4ef0016120466993551bf501a600887b90026002c4958011002a004c03486b702b60324287800b2c7e23bc1c693ab0cde18cc4974069802a004c005820900d201b404680c71baa37dc6b480b3057a4eac94a82291c1a3784ae98d27035903d648f92951241031eb3b8010811b01b4009800b11dd01b60088013011a032422a800b114a06dc7ce8e9b02c901a6009800b002258f44954015802a004c0058928802b002c0098409002a1ee4008402b8016347c0938d60802b002c00984090056004400a80690052031c015806d002612bc277800b01ea14543ec9157246e23ba07ac013001610b448f4069895e18ec00984ef0016156407a80690a2a1f6c3e28901114a4b9c48f406980d210b47178d5c8173002c3ec87db22ae1f1491b8bfa802b0044009802b00da13bc005801528ba4b7c24784bd01461fdc05c95cb247a346c94a8d1c81734d643f095c7247a32cc9aa86931a5100560089359002600ac03680150c760324277800b0ab203d405c80fb257e4d6411540fba6b256dc96086fb0b5a057c8a140b9835a03ea00ac63b0016068c04f86fd002a00a42ac80f5226101b609680b900221ee40158011031e02d43fb80a3002601b400589f509de12bc28a87d922ae4dbc07bc5f5036d01b6015863b002201b4009800b1252004400584ef002600ac0c780a30c7602d43fb80f50ab203dc0db85f526de4c1c8ab862d0fb2478c6ae40fb801622fc7b883a3218d03de0088007005618ec00984ef00164d6422786fb22623dc407d8f47009e08aa034c4132b8e572c03483bb081a1f941bb40f5aad6387c6e940f38802113205cc0130016211204fc2e1088d00ae015801300161022015c02b011b004c005892a805700ac04680110dc62332046c02b00260044005892f125658fc9d588ef006318640db402b8022004c00581a30d1e00ac00880c900261be437e8455216a068c0058929114a58fc7b688d480570054014802b1252247c45285550a8244c2009c01327be023400993e72caa03cc05c809f1086245c47f891b086600c204fc08d0022004cb2f93e70192027c47640b9817203ce04680110192004c19c810d2cbe4f9c03480f301ea18b405588ed0546245c48d8911083e59a207ac01100260234b2f891881e70234b2a88fe819b14fc30283a08157032404fc71301d902360098339011a544c04f408d802203240098339021a0234646812d27ce02ac05c938f10a902e60088013025a597c42940ab825a5954420409f8022004c04680c906720434646965f27ce4b94055809f015e22c40a8938f06362fd2057c7b90591027e00896550026597c05587b9013d02ae3dc9540813f15640b288a0811b08b4009405186362302011c0a324220b6200bc6b9048253340794013825a023400b8013004627bc36289f2804704b404680170026595404f8023015e146c170823301220bfc01b80510a59027e4f186c513cd008e35c8007299a024401b80b905ca1b144f74013802e023435c812d0026595400887170046027c055803700a25864066822f01ea275c4e689a1028a42a207ac0c50a5a0184119899e819b02ac8ca80c92516043427280bb00e605ec21d92ad18e902ae17f94d6813f1ae438b85ef013e02acb0c94932c9e27cc35f89f08157279435f89e6813f275435f89d280471ae4003906d299a0244129803705ca27c200bc08d0a26004c00880170022004c11880cd2caa008c35c808f013e4b94525836d05ae02acac18024819b3c946e286bf1b8d02ae07887070cd219ac4ae402381561b4405586bf1b21005e11880c9289e535c22a802b035e005c45986bf1169005e0b28ebd002e008a046c12d2caa004408180cd01ea00a404640f5819a04b4009965501ea08c437980f681eb03340969655011a033408180132caa0044064850f02b61ee407a8131097a03941c6863901b904c631380bb037e155c0b2889e81eb465437a94d701463e7416b80f5035d03360098011000e0db437a80c90e26033207bcf9d01ed040e00880c901d212f407080bb0022032407484bd289e004c003836d019b1bcc0764013825a004a019c0cd26d5004eb2a80130066019410e808c81ef26744d0899f275626ba032c0130022032407b8013002204c401585592caa00cc032890702ca040a098c011002600cc0329655120e040c3dc855902cd040e0128c01189e4eac60b40658022))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac047400f8012003c014815700121b240614029801e0b64014811700e603d6004889280e7045c36d86d50d921ae4252800909de2da45f2899917c602cc170809105fe00dc752963d16fe08cc03985f501ea1d82039cb69246211549f28b288053005c007c1170062003c16c8029022e04c4004807302662da44cc8bdf0166049c91e8b7f085a56a45d9413380e604c400484ef0c5604cc5b189930166182c6719307057214d49758b22826701cc0988009026604dc09d89830166049c9058cea827718ac252800909de0f2c766813b0166049c46e923c82772d545ae8f45083e4f1209bc0090276260c09b8980827700241d795a90fea061c4139157246e2cfc0958b2c826701cc09983cb0c5619ac00484ef02765a5ca13860b063e2d5209dcb59024e2dba099c00909de04cc5ac8b45026f48dc8d88cc682675a5c216860b26aa2cfa039c131094a00242778b65132a2f8c039932d2b522f84087832f28f60dac17f8109167504c608b8ea501720234086813101e2002409486a501660b84753920b247a010451584132af904c600484ef02521a9451c860b2d2d04360048efe8053045c014409b873e435c0ba911a805300a402a402b868e035a014c02b001e0b640048837000e129400484ef013601cc131862b0cd6001c1b1830b030e4f1441487c51126104c3159427083e00a4766888a80532dbc5d395d926f200a458e40738cd600242778bdb16f618c418f93c5284e107c2138baf178a2ee41d791db00e5026e04d866b000e002427795a928f604341b1830b021e18ac9e28131169a2eb4b6c8423178656dc5db4131a84e107c2138ba72b6e2e92087cbdb169e043c5d7410d801201cc315810d169a040459c410d801201cc315866b09de0434a1381158616035a086cb4502562cca039cbdb169e04ac59d402b822e002478c800f001201cc04f82d9094a0454335800909de04a40d5810d269a28cc18f93c5284e107c2138a39044200aa08ac00728f6043600484ef025206ac8cc8a2f02564d5479a8103883e109c01595b7147501ce00782d9001201cc2158009025229147418a3280e71bdc03940cb80120ba40948087148901ce00380f1001213bc1b3947b299a0c2c0948a2d1486291c7d88a2e801f045c0658073001e0b642528009171a2d5c5c98987265a2e4437894bd16621bc4a0382192b0650e2065c07500e7045c039800f0012032c4c1899901f74eacb1e898481970b64252800901962da415e8be50de258f45bf823321de03d614f95831651032e00480cb0de258f4a5e80f518ca2d8a07ac00910fe4eac9c494070432560c58b40cb85b21294004963d018e4cb443f40c796ce4eac5be4073801e01ca05cc009013f04a44af4073822e02340398ea4811b0024a0c407385b201c43788073001204a435294bd04f20202039c07100120bfc0948a2d146204ac9d58a2f1f9e28ca038c4a5001204a414b400f801e01b608b80318012220a007c031001d01a621393c4801f003c02fc11700ab002444c400f822e076400382d9001213bc02a805f132e264c007898b23c61f5c8d6918d198e2614a3d8738801f002408b84a505d217144c6800709de01a44c2918d04de003a034c38b0a16130c06586352c524584250898112fa083475d405f8cd6045c078800705b2114c00484ef0a06017c3eb87d90ee646b43bf871b233e46341b8806917ba241c1748ef1236a56a4a3d81330cfa17f40518bad169a4a540f787d1265501a68c68117001213bcb1e82db024201a202fc11705b2002444984ef094a1454335811701e2001c22980090a064f64216805f104e1f0c1da963d00da4a84443406d800e0024131400f80120ba4007406996fa58e49c4405fa31a331c02f8b711682476c5b7405fab5251ec5a24055822e002402a882d0fbe224c27784a50a2a045c004841f111501563358117000e00248c680551786241ca3d8b4d0646439a02ad18d022e001c0048cc700aa2d1ca3d8b7280ab0d8c1858f2280570024094811714790026004801300162432013c11502d5004621193188013004c00884ef001603c400486b90056015449580270d8a1b44497892d037215f4480937b05ae001c47782330546499c49284bd2c9217d48c581c901460104135871d01f90156004801300220324287800b098658fc02a805f11de08cc03487f30c664a5c96e8925017623540598e871eea3de4250814503c622947a5960b080e01ca034c0110016004cb1f800900aa23bc11982e100be58f401581970d7203c449786c90cd649747dd89290eee1dec3be857d23261c7c034861709fe1a34272812d1fee2112034c00b11de20c42778503124a02ec22984a501664dbc92884cd1eea3e6407e85ff078a157c297852280ab001c04881b70c321a3a015c1ad1ee20242004c013001600242044015816a063a004c0110f7201a425780150026002c015815b0012247c49089232a2e1f5c3d6834525e2016c2c681fd22322352004c011002a00ac0ad8009097a116403480130192143c277800b088a23bc48f8923071a50ac20d84a10fb618a43e29537114a00a4a2e8d0f120222fc0d693c08057004435b800980221ee4034863b002a004c005808d0012349c0d688ef0176188c125400980220054046815b00d212bc00984ef0016002485a80550056358c2408dcf074a) (ReplayFast.packedGroup 6 0x1bb47fa403f822e003c05380fb0012225437686332daa013497c9147007e033e319850d016e033c3a0838d0cdd029e07d813b0012108400796d501121bac02691470c66029ca6181170bea002444b80eb81e20c2c00484ef05d24c3c7788b79103e1f7c8f1813d262a03aa09ecb5905c62dba053c009014e0992082c0091ec5029e08b808f01e2003cb6a808906161bac02691470c66002427781290d4a28cc05382e281f7041409d800901f6053c09e81da829f3a9407dc009024e04f49fc800f09fa5b3c004811701f6260a09ec6f51fa2535c0d7836b037a07dc1f44127822e049a082c1050277045c098c00911290416004814f022e00244418009024e225c00780090262119c2fa8ef1102a46b48c681051126331c03a95a9130104c60048893001e13f4b67800909de21fc9d584bb110e12b48f1842d0fb21f6c8cf8799242e17d44558373110218d493e9300824f00240948858820b0c3c440407380e64d9c5f140cb81960242063ca35145e29246638a42813f0cdc04440758cca1fd403a400f825a003a040c1af006e094c0628d1680eb1a7c3828593168101ce36286c917b500a6004811700522f943648bdc802f180c00b402d80120202014c6d50d7e2f7a007c00f00d9005eacc80f90421003e08b8029002e003c16c8009005a08c44c1899524ce26148f78f09133201cc4c0402d8052005c00782d900121fa404f86ed009a1acc8a3802d00ea1b445b3926716f901d60048b6516f62f845a7907301660c6cb0a8afb26dd00b62528009005a01d408282bd018e260a082cb67024e2df2063c009094a01d415e927b16aa4f540518104813f002404f91d70da216d204fc4a5001201d404f8071057a2da47418b54813f002425283cb013e2d9c5f2831516a1027e15e8b6918962cfa03acb65057a2f82014c00f10f600a2039c62b0d8a08c400481011e8625fa014c0ed002f045c00782d90012005c0398029298601d43124029801200a403ac231106d00a6014807300121294b1e80750dea03c422984ef0a062f944cb8b6716fa19aca6b80b305c249747dd81af0eee1dec2c691930e3e1f1c1f4925101fa0f145dd40758dea129400484ef0cd21afc5b48b7f0166183c1b5846306160962039c00900e601d4044830b0dea01348a38669094a002427781290d4a28cc059860f11b6479a039c02900e6002403ac1c30462027a039c0090d7e3c62014c6f5001200a4016803fab3e03aa016c0b9005a08c40474029801200a4b1e803f00e208c44c189992756261201fc0292c7a16c4252800905d20af45b48b551e8a535c7e88143039e00fa038c0c717c900fe07884a5001213bc2818669057a2da45aa8705104e20b48fd919f07b61f7c169917d0cfa157401f860d047e15e2014cea5017208c4038401784be003e004802900e6003c08b8b8d0db62e3a007c117001e005c0398009130e04c403a40cb85e600da039c0290d72003c00b804d228e0b6400480cb120e01cc08b8b6324ce2f6a065c029001e005c03981170db61b5435c804d228e00245b29073021a0b84a7a8091169e0bfc7f6803680e7045c039800f298617d400b8089066e0c2c01494c905b2129400484ef0c4a04ec09e80b305c208cc231809101961ce43e787b4827b1ae409e413b80e6003c00b804d00521ae4a6491470012032c4c24073805200240398080826f00247744073802e02f4014800f05b200240d586d50386045c0448337001204a43528a2f01660b8404882ff1d3a00da00bc029001e002400b807302ae04dc00486db28f904de00494b1022e04ce5c686d51721005e00b802880e700a4004807301010436b338be0810306ac36d9198805301b408b8081001e00a416c84a5001204345b18993057a2f748f78907024e2f6c098c0cb299104360408029001e043409886e705b20024a5e81330dce53d409b812704662d3c59d8207215d04de8f786e729ea2d04afa8b2e82670024596814306d904c607882d900121fa4098899717c22d9c05982e124163a9c91e8b270082104cace4131894a002427782bd1de2260c40f87df248214548f195f70826107c5ac8373128a2d72086c081001e00a400494c9106e032e68895e4810300a400780090356020408b82d900120434016808f23de04a451881271465020608b8089066e1bac16c8009005a023c065808105c204a45184081801204a40408a308197002417f8129145a57d4517408f8012521a016c4a5001204a415e8a308053003c16c802d031a045c014800913262f6c065808f120e18b40048bdd069e04168a292df055a2e62065d1ef00b900b608b8007001e00b4043c6e706d900b60168073000e003c0048087132a265c1a78270810f0024277805d010e2df45f0862d01960ebc5d880f7230d032e004800711960b9406b83372cfa2d42061c1df2225021e16c805d000e129400484ef05d219a42e280871772030c02783af175e05648f140878cd20ba4252800909de0d3c04392df25f6207c40d8b99164a1f7c3e292570c89030e17485c50cd200245bd8b3b1772041424b8815178a1dccb0d8f5f169d00b608b8073001e002404f802d011f1b9c047402d85b2002402e9487094a002427782e9025219a42e28a451466032c51d86030c5a207c8a29187102e49041568a390a6a57dc515802d08860eb2039c00f0053)) (q (ReplayFast.packedGroup 6 0x14e0e280530afe071a0bcc31f268e11e43ac417585d205320b9cd3f0d76350a0b7c7451609059e6dd8e711b123504a188b0282c7127c50e89cf28622782066c9eb139e285c0668a1882bf091c092874482bb3c946dc4159841640b20abc0551b0d053e1948352829b36dc3678db882970ce4038413d81ea04ee09a8dbb05c2350209ac2f705d2344a099c9eb1436273c4c893b913c104c66dd8cf706363622093c1251601043608689c5044a33ca086c20b041a285a07dc9bf065a2612067c0cf01eb024400640eb97b21aec5ea40e78fc60ca43b58704819f39c417b8d42818f1f8c194876710524a4a05cc2f70019029e0ee8056811b029c00680b90226023205cc9cf05ee286a053c4af03b60ac4096811723d2260a04ac0091889023e0078c4480e318dc038408d96c20bdc5eb408185ee1a9203ac117067501c6225819480ab362c35d8d88807f2f54a4e8bd8806312f4236942301c100a60bc8c031a8a15046984011802200241c7401180ee00a40048117007e01c4094812d010200c403a808d00aa00444c1938f130900460968129006201d404680550da20024277924301f600443ec919f243221fa02ac6d1095e00240538055011e260c4cc898b2b5a328a047c0a7001e12f425780092486517409d40558cd20ba427780110fae1f643ed871b233e1e6402a867c811b01d40078129025a00c425e86d1001213bc2dc898d243218149c7924310362dc45d287c528ba192458f4075825204b401886d1095e0ba400484ef00ea17145b1899324324e3c40f89070fbe56a40088bac80eb003c094812d006212f4368800909de16e45db898d243218149c7881f10362dc43ef87c528ba56a48f1955d163900c636884af05d200242778075146202e42e29219271e290c40a881f146646b43ef80a70062545c5248a3d0c5656cc9958a2e8103045c03b813080ab108c256800f097a0ba407884ef0a064c04909801b014603f41e783c700aa0e6a038c03f022e01dc014800f000e04a40968081011a01c425782e9000e024433480091476257c2e28a43011e28b4a7d93db06fe205451c84170ee628f4ad98368811f002417484af0b8a290c174800701220024277836306da0c2c376827714910236257812905d2001c048800f001213bc93b8a3b0b8a51ec521921506c6292418581ff04ee3cd2040c007001e00248cc8071816a09c201fc11700ee00a40048b85171e01c45ab8605025228d40968987007e2dac31682a32cd2504c2118b8d24862e0a01fc009025228d400784bd025a261c257945d007e50e4a6a8b8c80e3002408b8077171e1b440148b85001e09949fc80b524ee4bec0408b8300e2203a040cb6b25f64b7c5c192e7173101de004838f001e00bcb6a86eb009a451c04f8029001201b407882e90cd201dc36a8117010203d4acf887f10fa220438388788103045c007802f0dd65b540268633097601b401480770cbe1b5496d8009011a4be42a585db1112222c43c84171d7901de00796d5009a1bac0a591470c66027c0048117024e530c2fa8ef1102a1eb407592f9263e222443e888b2232221a03ac009025228ea017c02f00d901c63ef8010805f045c0178009112d00be08b802e80ab11ec102402f805e1afc02a402f822e00bc004800f08562f2cb1e8070805f045c096802e809f28c451993ab149100be014802f009e0ba412f86f501e20024277887f00ea2dfcb71823306164c3c87785f5053e4ba45944075801200a4017825f009e21fc6f88880809f1bd400784bb00124ce48ef85f51de2207c3ef81292c7a00c651d8011147100be0178077001200c4040812900ea013a040c90727562f7a03ac2e901e2002403a8081177a266409a85c5178e12b47668bb281030ba40048df116e2261496885c516e612b47668b6e80eb002403a8bbd16fe2d4c799823326fa0b3a03ac0091be201d41f28b7080ef18d409495bb009f0ba400485030172023478c8a3b0b8a3ccc9688471095a205451e8205147246b41da92a1018d00c6174800916b6260c5b18b690b8a32ec25684b116aa2d64ad48a30805f003c017800902522f2c5248a33147632ec521402f801e001c0738009025206ac51d8f3328f620548d680c6805304b40148009044500a6017808f01020024693804f0052045c0864029805e1ae4018808f0102349c014404f805e1b543688009111a00bc047808100621ae4014c0090052013ca62804d29924b6c68880952a8a01da047c00f002a00c2040c1af01960202018c117011e00bc00488370daa1b4435f800f09fa00240188007035e013c04684450afe13549928133026e033c78c41338d72451c44c40318012094c04882e92b6204ca017c117005e00c201fd5a128ba2e4cad68b18805f045c0048897024e00fc0178009027a4e3c440413d8012003c00a887e805f00bc093803f001220dc00784bd095e49dc00484ef2b425174ad4813b10fe4864302881b0f8a192443c413b96b22eccad68b1c805f049c01f802f001e18ec00484ef002a56bc07d887f24324e3c40f958d120d03ee5b7938f16b100be0078127097a00fc33484fd001213bc93b930101f6264c47c89830a8e207c40d87df0f8a478caae898b005e25f207dc00f24ee09ec25e84af0c760024a2e95a9164a1564a5a86f7223a405486e8169029a33b43158fdc814f) (q (ReplayFast.packedGroup 6 0x5f2001c003002204f40ec815d0cd2055c0b9851b03fa0c2c8f387770ebe03940af80c90046252a059c4fb0166183cb8b40238c0a0a8c93380232689039600880e500e1000e00880030dda04cc0a5836a82674f7c099804d0d664f7c0b580e5822602fe09a8bd517162d845bb8605054618b493380f10cd2479c119920105b21ddc05f84bd0ebe32b407240038022000c0a0814906720dac35c93a512ca0534092886e829b25cc50c860507f505060388003802200f410b83390266000c0a681410d9e0bc2001c153032e078c0014217807a0824008803d0266054c0cb836b0d72044c001c13509f62f545c5889116c22f4c5bb820f0c0a03c4334854704660a8c3168002841f13ec5ea8b8b16c22ddc30287cc841714d40c242098192080eb5c954083370b6427982d90c06061429a819b031d08068ba82d883cb28fc02686b283af004400641c395022bfc0238aac8337028c9834195943a26444f5832503d905ae0ca8b8b032a33241938d5481b307e457f40cd957a07b4580405192e604444c8403d807a59540284047855a05140b5832901b25b6c414403d808e00f4a07803d0012302a01ec04727fe033401e80470022070ca6b86f5299a0764002812502c7058c4f5400596062af400280f1053e06ec38b819a83870044066804703ae07940e141fd84060d8a0f2c071024a0cd40f381d906c5070e9f581251f6e079c0e141d795fe2c145818abd03f24eac27d918d04de2a6208fc11f06520cac5a5411faa7a2f62013c3290b26009a066c03d008e052c73e403d808e0334023803d0022047c35c968302ba146ca66815f1ce250c46a0411f83b20d8c08f8e6f160239b4073822f2331047e0ec8363061604f40389689045e047c0bb8fb7024a070e0738a1c82ef2c140f68b02823f031c6dd40cd80224e9201ec0510672544c0238011274a014419c96e5008e004401e80471fbe014419c801102920ab4b4589650466428411280cd14350146038804782f2011cb1e805081df00444a740b19ce206345eb405180a2253c00982b080a3011c02882d7000e0044058809f01161ae41b5830b066a03bc08f811316c22e2c5ec829f24ba08cc8508fe70eee0554b7e411f932227ac50e81e5139d04360f3811303de2f62058c05100220b5c02380b101161ae408681f506d60d1c0b285e7289d0436023805100220b5c058808b0d7204341b5834702ca047ca27410d80220b5c0458007021a14e40a29029053e04861078d3c816301440088007008e1bacb2f93f51f3a02c4061c0c316ed02c619d8113138a593c4e74051808e02c40088363066a0cdc09e8bcb01de004409e836d0d720d8c18584fb02422e2c02881c2824313ec1898705104e044c38d919f024227aa058c04729ae02c40bb809105d2075c0d8c1b10d7a36f20fac9070d7a362a0f7c6bd17a5075eb2f93f482ef011c05881d702ee0db20ebc13d0dd604ecb5040b1808e003c5e5801329ae075c03a80b083af004c1b1836d022e04b44c089831326075c14f820d03bd079614f818c82ef05dc0db4047808e07940f783310022015a0f7c293008d07960239655008e07bc00893f503fa0ccc18581e483df011c0f7801103ea0804a3d820386d60b5c35c808a8403004475781e503fb0d6c5eb41e585d207f40898bd90d7608440f2921328ed07f628d8a1d03ca1cec90982d8819b033415c89ce83eb52d402341ef80224fd20f2c2e9069e0032023c04702f30044456404780222414008804712950566737805184de4632023c011008e0ab402886b902b20daca668335066e2d840bc8bd682b30ab400896e5013a030c19c822f24ca146a061c0f117ae2d2c174866901221c1c0038b60813b3c9419c8b8a80a30ab4008804700a202741858335066e2f5c5c58bd902f213ec13b8b60813b0044b45813b001a5b7c046c553052901461568011008e0144046809d0186499411740c386162f5c5a582e90416584c061409d9322286c0f2833905d20b6435b800c811b0c2c0088dbb13d633245c5820b0672584c6de813d18f20e9a028c2ad0c5a004448a8051011a027416c91450262230467b409d8d6e237cb2788f4811b00440ca81591695014602889c4808f21740e7808d013a5b7c0238011011a0274b6f952f01fe044c0bd8133143628740f6c4fb04ed0276008809d066e139c37b836d03b30b5c045409d802203fcb4581d8811b073c07f809d068e0dac06b86b9011a00440f4409d81fe004404e86ed299a07620f4c2b92a7d0276008810d0022044c4f0809d1389078e00881e283cb278450d862d2299078e07f81d9822604ca0ebc99705ee260a0e9c1171cdd073e08b835e83930cac07d406f80de45420e1c00f17b106f69b98dbc82f32f545ec8b8b16ee1aec0bc41bb8cd22a04556951d0e0e2a62099c133143106c60d88db6837306e455e414fa86239ba02ac0f12696015411994310182053c9018e7083732c0c5208aad27722c020d6c0f505c234fa0d1c10b17050636335818c818f36e46de8abd1aaa031c66440db8042105425a83230b3a4a6caa484890e22036a0cdca9914820a2c5824195832a2ddc1908cc28283050469e4195863a1a9a0c6c6310b05000e1d09341102a0c6c29b853b08e611e423887630ee608d414682d50ac6000a0c4c0f505c2350a0c3c0f505c2273a0bdd3f913d5) (ReplayFast.packedGroup 6 0x46ec9a28629018501960418019000201e403240838022253c008801900fa001c041812103b1020e03e8007003200447ca82d7017207d40d8823301e219a416887770ece020c06c94310e11020e0009583009b2e6414f8fe7214205541434019809a4b04026801901062f5ca5a94808107013400c94b50855013600c807d000e00040268339011200446a08d891b7639b40a888b70261013600c807d000e013435c801117ae35046c48dbb02222c0ca628cf7010a593c5cc404d803201340418bd7022202145814083809a0064042842a809b006403e800700022e640088bd71a8239a46c48dbb02220a7c18e8b032c26083467b809f066e39b41d7853f2a6100660b0808300fa001c02680af0dd618cc044809f27320c2c05a94b300221a94061828905ae13ec58a866923ce1ddc3bc87730ebe464c3d988150cfe006405482dc8033159c0008a4115fe2b64540823d0ade02cc5778ae500320b62064c4fb162a03c406182e30511030e2fa860f040102d603e8007015e013437586332732027c0418b991f3a0044050cb1501e2028406140af810601f400380b7002223d431081be814b04440dc40a1822206ea041c07d000e013400080830dd6027c96d84c32986532468880e101d212748b695830aaa1fc41d540838002021404180af02f10216ac18000810700041d78318810313f42fd407d80fa0ffa03fcd7719c2039c61b407d9f2e000203dca43147256ac51940758cca1c1434f89070b26330a037c0810019017641487990135014e156911a80a307b4298404982ee2af2023c0f707f500fe00083af2a8100ce35c94bc803f07ac170801e804f01cc01f401f806606f46dc400180021ae402e401b8026362a001c0131609000600082ff2ab201240008f430036399c00d80490006049c00d800105fe01449f3804900063d0c0648db9035a012c23582d9003e080c622401fa7ce39bc6c3863105fe5a2467a8cc710561fec3a888290ece209c8ab83230426164c013814500b607c4083805b028a084c0ea82c7052211e427a80f900fa118c05285cc8037006c00080491e86251a00dc00105fe0144b43800105fe3d0c001804900a25a2400d801f008e0d8c185822f024a2944105862b265e20ac3fd82130b26172c2b381c6808f04940e1401f8036000402893e70092091c001401b80020bfc02896892d0e01440008f430006012400d801f0192080c456401f91be011c482401b81924f9c7a182ff1b7a362c67c81890482558c254801b0406312200dc2130a7e0ab4aec8145101a007c39f8e2d0302006c2304051809201444474049825a000e028800105fe000c0248363066a2642024c003009201444c8800105fe27ac0c3804b00a6000c50c89eb138a0c8c8bf88290ece1f140008f43142e01444c889e104d2269c104897304163a4a001c05300a2000417f800328f60d8c19a8987130a003c9d58129130611ac4af405da97a0002001c05300a200047a182ff00065a1c02bc995132626044c3862b09de0c8c3359355284e015a001c05300a200047a18013132a264c4c08003095e18ac2c984ef235e10b402bc41f084e262c4c7806f1319014e0248051143a004c4cc405180020c5c0e78113022e00047a18a1700020bfc029947b022e2714024800105fe045c07f89eb00a2061c120846b05b213d42548049143a0cb431585930d42209c8ab8191139d014e089804901fe000417f8071039e01d40bd8117143a061c8c6846b104e0b648ab84a909ea0642024c001008b1b9ca5e403d82e6350201cc1e91a7e0a7c6c34001800203ba011c7a1038100060088001004600e4128833103f900e603880012c7a008e01e8001004653340c28655036d008e00880010046027c01c8043866a07f201cc011026a0004011809f001a00f4b0c810c804700f400096190072008c008800100ae004409a8339001a058c09280d88073008c0088001007a4654817965f0146015c185822f2c3204d400684fb03ce07d40d8812101e219a411991e70eee1dec38f80fd010601ec02280850086012475b8eb52142409c7ac90a70f8e0a140a3844d2d8a0dc405083ed1dce42aa011c001007a008c03886f52b3e5992011c071007a00047598011026a014c02b8361068e4d74026863329864b6c2fa818302d6008c01c811317162d845bb8b4b17a62eac11982130862096c85380f301b900e609a84fb142e27844c8936913d6273cb0a866900721dcc05188152b9e096a011c16b09f6008c0898b8b16c203c41718b7680474da401140579cfa07f2029ce6101e9000e0e48981065203ea000c0030002012c0088003000e014c07280571b0e0d5c7378db905d2093202bc0570006001c008805301ca00041b1830b015607b403f40578022000c00089eb002204940558abc80a7000411680028003000c003805d00a6004400380e5016a1bdc3ff93310616015c9fa819505d207b40008cf9042639aa072c15d05d2024205ac0571f2a0654072811303da2e2a02ec003016a073402e40b580e2000c05a81338dda533205ac003000e004409980b500ad04ce0ba8090816b0044001803d031e0d3c05a8d550c5a066a072c31317b1000e00180e5002204f40ec86b92df6004409e81d90266146a0a0c11102dd04ce008813d03b2044c07540e580064b04a5a8070804726444f589c50642)))) (q (q (ReplayFast.packedGroup 6 0x1a92012c023000200641188025004e2f5c9ef815b007607f47388e4f1b7633dc198859d1f763622013c02300020064118802500425202012c0050032586401280272caa009400c800102b64f7c0118231017200ec0ae86bb0a4e055c726859d1f75009e00c802527be008c4a840258046001400080190042009401386f525d217d401985070cca00d424184bb05b2114c27992c3015a1ed43df91930e42206c17b81110cfe2c542b380f1040a529407e8445078e2ed201ac0df162900ce01980210046256a013c0330042008c0134033804a0084011800500321bb40f295a102d6586417b8111162a2f545bb866901e20aec06083d8804b0084011886e80430214002c02311ea0064012800500463c8448280250046001400c86f51e421c5c5cc809f004224541b5830b24ba08cc3bb8767009900866de93231b1500160118019004a1bd401980052df600847bd8b608043006401286f5000a008cb7d80331ee6008c00c8025000a4ce401a811100422eaa01ac023006621ba010c021056e009400c8005267200cc01a8768800b00cc0118001003208c40028d41153232dc5ff8d0b0072350c33287e30ece20a4088806b16c2056c69a4039800a00cc00c93df0d4900160198023003200145288c0d02222c849ef8c4928623052002c0330046000400c8231000a2c0c0b38001003208c40f940058066008c0008019004a1bd401c93df02b60dac11781650a92086c27d80051aaa2ab46bb8d8b1ae235ec078866907a602a406d400580460064012800129ae076437a81650a9208c40a2829f000a00d4b278ba91dc500e60198023000200641188039014201ba01cc0330046000400c80250dea08c4319816b01420322019c0230032009400082312c7a00cc6a08cf7188e3624b278dba8067008c47a802500321bd4000963d1a4e0dac9ae830b004600cc9ef815b0f724654a27822f071a03743148039007e312461b8c311872548c637403f82ca051414f86531df900e66aa8d771b1635c40bf8d7a806700940118b9911be09b4b278914804b000400c8231004a008c019803b290600e401dc01f008500e600f80268067008c012801f0002006411892e503fa0cbc09d8b99001a00e401e815702ba02c40008019046204ec006815d02ae00f40fe830b017e4ee40c68e6e804b000400c8231004600cc012803b160600fc088965517ad00fe00080190462059a01dc0250066008c01d9655004d00ee01280330046000400c8231004e03fc0fe822f0276003401e816f02ae00ec0a7815c8077000400c823102760034a8680550139009e037814101d500960008019004600cc118813b001a009c01240338046000400c823127be05845cc80330d4a06e41e6816b014a02841074033800200649ef8b99004f0ebc3ce4023800200641188010803f006437681e48033006418b80190066008c013801905fe5a1c00f888e804f007c13a8001003e560c046402380760064a5e80270032008c30e893e8047009c00c82ff00461a143aa403b804e006400f82ff000252f423583af0dce0b6401d8e671b0e39bc6dc8e29231a129c41487991f2e00fc1be8e390ab2023c1ba84250a82026a01dc01905fe00041b1830b004e11ac16c94bd0dce0ebc00f951b1f2e00fc022846b06fa546c02794210ab200ec6aa8d71181a35dc8bf8375084a017201dd42100a630546188c37231a209c41491570f3200ea029c2ad2bb2498c403880d0cd6455c3cd8daf007636a2027cd8b1c5a38f429e83752b0615640298c48808b39ac6db89071886389c33583f8804f006400f82ff297a1b9c07a802705c223d2013c915003f009c00f8019001e01a400494bd0de20682013c019006604a408b804f008a000400c82ff004e51ec041404f80320bfc01391ef2d0e3c64022c019001e13bc00082ff004e5a1c8f784af0c76007c1d7846b06c60c2c54b862b022e2d5c5b1807d16b1009e31d8065008a0024027823b0222009a027c00900ca06ac00c804f00ca01140078ea50c5618742778009095e01e41328129022e19ac9e2807b084e119c51d407985fe518a034c61d036d0196027801900bf11ac0074045808a0062027c019095e007c17f94bd06c61ae4373830b23a600242778065009e045c5ab8b6300d22d6a027c019297a1b9c47e801f80320bfc120800f00be1a6403c8089003e045c027962f026d007e04891dd003d022603c805f0d32006417f80010d8a045c027947b0252020e2778009146a28bc521810326a9013e0048241020a04a4027407980be006417f8001297a0d8c35c86f1075e01e408b84ef00122e3c9d59663065e043a03cc117001e006400094bd0de20ebc00482ff06c60c2c25e86b900be13bc03c808328ba15640b28878810712bc3158b6b120e2dbc03ec42d278901e631584ef00124eac15181a31719017e00c94bd0dce017a032c00105fe3e5a00cc07d003201e4008808317ae39a40ec8065022207e2041c01100f2006403e806503b20364041811103dd020e00c801100ca01e44ad40658022006403e806509ce0762032d63d00c901e6b2a8065803201f4003808300ca01e47388d411cd236246dd8fbb03fa164c117407980ca0004041801900fa001c16b81d903fa1ae4273812103ea06c4185822f046603c433496150e0e1ddc23f875f0ece582c06c82a10152) (ReplayFast.packedGroup 6 0xdc1b68685005e06dc013402f805e0db201fc03f06da0d8c1b08349005100961208024807f000411881ae807b000400e8109035d00e6000801d00723c5c01dc00100b100e600085890002138400e4037800e00c201ac111176900ce0048117177900c601880090026002c12a803180260852016c1c5034e0072014c1c70059004e01482d700261ae40198031011500ce014801306c20a4c000801d02121bb437585850c421dd47e1819d06b209f412488ea806300a400983610526000400e80310eea3f0c0ce827d006900c6014801306c20a4c000801d021216142ef86f5030a059445888b5113e22cc04c88a08027004c0188001003a24541b58033120a0cc4197952d111e237c089811100c22134437945d115900ce0148001003a034c48a82330a5a3f0c7fe8bfd00b21a2c15083dd037e21bc2fd80ba8027004c01980358012045c4404033805200c4000801d01a601b4119852d1f862ff402c868b07ba06fc05d85fb016d00c6014802b800206ba014c001003a00a40188033012200ac234403385ea0b7c48d402b800200740d381a90062162c1ee858500521bd4310802b049500c60148001003a06a401780cb08d100be342824e805702dc04080ba805323d40049674804f00bc01580272b06000400e80d3034e004c0b8880900120314234802900b100be0078026805700aca7a8231004e000400e80d32ab24dac0078469034e1a1402c83dd010100ae000801d01a606a2013c00b1a46000400e80d30056009c07a402d83520072015c001003a034c043400d80020074006802785ca344a002c00127ce0012012c2f30019008e0d78252804306cc0e5801d918a002c45f801d0042003c0178617036e002c45f800f003a00840178009006e04bc79b4021801e1fcc03b401d918a007400588bf006e00240098021022e2cbc59682a30046009459e93ab166100965968b2f001622fc01b86e71f0a2cc2011c00b002222fa00ec01d1942008600493e2803b008c79a801d0042009463b802314ce5bd400588bf27ce329415784b7006e0474118802b193e0ca4641866b1d264f3c29a953319150076010802518ee008c53382af0c5a001c00588bf006e232c013802b01ae0c2c19c8ca519064cac07882e9104e20a485891fb0ece00740e881188057002c03388be804f008c79a4025a7de008e00588bf118a017c00840178656005a010c00b117e004c4624019836a067c843908d0c8641da009c019002247bc00980212c7a002408b8072804300440099521046247bc00c963d014e1b140ed40138022006401080110462004c0384021805a58bc007401980320044010801100460064019800f005655bcb17801323de009c1b682d70049009e0118019001e00acab7801306c2009a015c01300e200440098019001e00cc015962f00620b5c39c81dd1f0e4fe2018c00f0022004c00c80332c5e47bc018800f08d611741799350805700448f7801303b5008601583628033004c011800f0002008400c4023acaa008a019d47b02125a12013c011001e58bc0194023804e000479a80270022003cb178023006747bc1328f190252045ca3d82e503fd00a627f8459034e06a4746868307ae038a013c011001e58bc011800108d6009cad4823128f615640198f3700523f32019c559022e2c943408fcd11362ce41068b2a804f008c013836c80631bcc09681db022e015a013c0110de6003c008846b000258bc011855308ba04b49fc8c0b014e00641728787027214fc80240238022008c3798231004d008e000800f002258bc16b91ef00463b7c015832f004900ae084836a804b099478c8129022e07fa011c001001e0044b1791ef04f612f4011802506c20cbc08b80272b521564592911d21ba40540b4889b162633b40958b22804f000400c800103f50096008800f0002001cb1784ef23de154c01295a906d6042479b889b022e2cf459c8b3b166618ac15c810a804b000400c8143025a302c053878702720ae429f8ff8804700440078001000e58bca1c811716ae2e3c5c681a51661007e858801f1fe6177c0b6910a804355bc79a401f9fb642c200cc12d2685001619c82388003008c0028001003208c44a74005800a001c00c94d7000a007c003947b000200641188005000e008c00f95a101ca403c7578021004a1c240289198804b012458040218032007c0008005046249dc076401f800a001c00c94d7004600140038001003208c401088b7003e3e540728027004a01443844027800200641188005000e039427d8bd51b72361c0e9835704de4692012c001003208c400280070046008400f80e5116e3e5402483af004a19940f694e11aaa36a4413882922ae467c3e291eb25ce0b643288b98804b00041d780230042007c9a580190462001400380e5116e362c6de8e2d069e0ba496f8b99055a150c8a283a122160b642fa80630061008627d8023000a001c00c802127be3a8c0128db902b2361a012c005000e00841b1830b00324f7c751802701a2008c015866503da53846aa80c7105230543e280248057008c00c93df000a006c0238dbc804f008c0028007003200849ef83631d460c2c01380cd0005009e0008005003208c40554021800a008401540258416115a010c01902660016011800500020064118802500424f7c09d81d72c3200f2010c0250042)) (q (ReplayFast.packedGroup 5 0x560cb858a8027065c2c24007800e008c019400783b2001c7378e7117b2033c00b825f19f239ac06b8001005e0072003c001003a00940038019002639b412f8d408027076400b800f00020074009825f0096361c5808cf5002a039c04a401997aa097c5b04007800200740ec8007002e2f5c5e981e1102a46b400c947b16ed0066332863125664fc408d4017827e04f2003c001003a07640039687002e2f4c5a582f90ae2081c2c290c8800f003c000801d000e2f5c5e98b7703c2047c0108814800f000400e81fd061608bc00c80071cd100663328075104e47ec8cf94f303c236da00bce6919ee001e0958dba8007009c008800300361aec01880070c56003c000801d002e00640888abd02020ad200cc0310036000c00380190146518c000801d05f2035200cc0030036000400e82f9003213ec33286bb0c56007c34e88270e3647ec8cf867d171603c464d8198803f045401840178002007400d82f90032000c35d8031000e003c00b8a4116ee0abc01a8b21057e444c00f8bd2806b00c431d8014802f006c00c8003006218ec0078017002b001c00a8f4e802f000400e82f90d7604445568a510656005c010821105b220142fa92e708ce2b6200cc0310006006c0258665000e18ec00780d706da0064117401b8062001c001862b006600d400d8362806b003ca4140338062001c000801d01220b946dd400380062542017c30b1f9236f2011c0010045000e007812900063c62013c027006638f2013c039005e00e4013803f1c6e00d4000801d0d760094699863b009622dc00a807e807f04a401cc00f15ca002408b8a3a804f16c431d86f7004d00be0948e3a804f16c401c836c802b001c1b682310d720d8c0078015160639b4738862b079a006e000801d045e04046dd4015800e0db41b1800f0002007417c8015004e0cc4117951f00322c1400d8e6f10260abc83b40198002007417c86b9003203c41e1968d0c56361a00cc4fb0002007417c830b0d722af46aa8db9055e12dc1bd821103be498c41385f50a6a467c00c867c804f000400e800706da1ae4007895b162a03c48cc81232d3100868d687050511005627d8001003a0be4003836d06c60c2c35c800f066a51ec58a80f10042009c020802f278e17d40e080a312b603f400a871905062f52017c4fb102a207c40d91ad0e3e0a2407e8705014646640c98b04804f19a419a84fb0002007417c830b0d72003c04b8f2900b607dc2f485670cfa205439191ad0512488c3828bd88043001c1b685e30bca062c0498020802b13ec3c5895a8027076417c80f4801f560c01388ad001e00540094027806e00a4000803f0b0a) (q (ReplayFast.packedGroup 3 0xa401b802d0002003c0104001800e000c00086f10025000e006800500050036003801907be1bdc3428011001a11bc0db80b6801b1a1400681b70179003601b86b90382092c00640118012000a003c019077a1bb437a86f3002a000437980ff00321bb434b8011000d006601b803b0059005e01b836c802b006c0384003807a005c00e86f50dda0064342802d004200541de8003003d005600b800100321a1400a40218d2e000200fc895022e252a00ec01700321a1400980008033000401e802d0d2e06dc00c803d049d005e00080170051006e00191988033003c3524017821200aa003c3bd0006001a000c0010039) (ReplayFast.packedGroup 0 0x50016000c0008884800b002400082148007569c000c017006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35435 : (runProg 6 (evenMask 217) (s35435,get4 s35435 0) p35435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s35435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R Z7453 u82 82),(R u1 Z3 1)⟩,⟨Z1202,Z4867,Z1202,Z1202⟩,⟨Z2028,Z5348,Z2028,Z2028⟩,⟨Z2957,(R Z5781 u112 112),Z2957,Z2957⟩⟩,⟨⟨Z366,(R u81 Z4206 81),(R (R Z7596 u85 85) u92 92),Z366⟩,⟨Z1363,(R Z4974 u112 112),Z1363,Z1363⟩,⟨(R u43 Z2219 43),(R Z5458 u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3184,Z6097,Z3184,Z3184⟩⟩,⟨⟨Z750,(R u81 Z4474 81),(R Z7726 u89 89),Z750⟩,⟨Z1563,(R Z5048 u112 112),Z1563,Z1563⟩,⟨(R u109 Z2363 109),Z5584,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩,⟨⟨Z1014,Z4770,Z1014,Z1014⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(R Z5258 u93 93),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨Z2780,Z5696,Z2780,Z2780⟩,⟨Z3614,(R Z7223 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3879,(R (R Z7492 u83 83) u85 85),Z161⟩,⟨Z1218,Z4899,Z1218,Z1218⟩,⟨Z2058,Z5375,Z2058,Z2058⟩,⟨(R (R Z2994 u114 114) u121 121),Z5804,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z429,(R u81 Z4266 81),(R (R (R Z7633 u88 88) u89 89) u92 92),Z429⟩,⟨Z1416,Z4990,Z1416,Z1416⟩,⟨(R u107 Z2241 107),(R Z5500 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3236,(R Z6414 u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z786 16),(R u81 Z4558 81),(R Z7768 u92 92),(R u16 Z786 16)⟩,⟨Z1586,(R Z5203 u112 112),Z1586,Z1586⟩,⟨(R u49 Z2526 49),Z5611,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R (R Z6960 u85 85) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1100,(R Z4788 u93 93),Z1100,Z1100⟩,⟨Z1875,Z5275,Z1875,Z1875⟩,⟨Z2822,(R Z5714 u93 93),Z2822,Z2822⟩,⟨Z3668,(R Z7254 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,(R u81 Z4002 81),(R (R Z7526 u83 83) u92 92),Z247⟩,⟨Z1307,(R Z4932 u112 112),Z1307,Z1307⟩,⟨Z2087,Z5407,Z2087,Z2087⟩,⟨Z3065,(R Z5838 u112 112),Z3065,Z3065⟩⟩,⟨⟨(R u43 Z522 43),(R u81 Z4334 81),(R Z7652 u88 88),(R u43 Z522 43)⟩,⟨Z1434,(R Z5009 u93 93),Z1434,Z1434⟩,⟨(R u107 Z2277 107),Z5526,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3268,(R Z6489 u88 88),Z3268,Z3268⟩⟩,⟨⟨(R Z907 u17 17),(R u81 Z4682 81),Z7841,(R Z907 u17 17)⟩,⟨(R Z1619 u93 93),Z5223,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2647,(R Z5645 u112 112),Z2647,Z2647⟩,⟨Z3517,(R Z7000 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1119,(R Z4815 u93 93),Z1119,Z1119⟩,⟨Z1946,(R Z5293 u112 112),Z1946,Z1946⟩,⟨Z2857,(R Z5748 u93 93),Z2857,Z2857⟩,⟨Z3716,(R (R (R Z7411 u82 82) u85 85) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z317,(R u81 Z4066 81),(R (R Z7570 u85 85) u88 88),Z317⟩,⟨Z1324,Z4958,Z1324,Z1324⟩,⟨Z2177,Z5430,Z2177,Z2177⟩,⟨(R Z3104 u92 92),Z5860,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4403 u112 112),(R Z7687 u88 88),(R (R Z612 u80 80) u92 92)⟩,⟨(R u14 Z1525 14),Z5028,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u109 Z2325 109),(R Z5561 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R (R Z6794 u83 83) u88 88),Z3284,Z3284⟩⟩,⟨⟨Z996,Z4736,Z996,Z996⟩,⟨Z1655,(R Z5242 u112 112),Z1655,Z1655⟩,⟨(R u49 Z2694 49),Z5665,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3569,Z7139,Z3569,Z3569⟩⟩,⟨⟨Z1159,(R Z4844 u112 112),Z1159,Z1159⟩,⟨Z1990,Z5310,Z1990,Z1990⟩,⟨Z2878,Z5765,Z2878,Z2878⟩,⟨Z3763,(R (R Z7430 u82 82) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7458 u82 82),(R u1 Z38 1)⟩,⟨Z1206,Z4873,Z1206,Z1206⟩,⟨Z2043,(R Z5352 u93 93),Z2043,Z2043⟩,⟨Z2961,Z5785,Z2961,Z2961⟩⟩,⟨⟨Z372,(R u81 Z4222 81),(R Z7601 u85 85),Z372⟩,⟨Z1382,Z4978,Z1382,Z1382⟩,⟨(R u43 Z2224 43),Z5473,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3199,(R Z6194 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R Z773 u80 80),(R u81 Z4506 81),(R Z7733 u92 92),(R Z773 u80 80)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5052,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5588,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3357,(R Z6904 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z4774,(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u43 Z1804 43),(R Z5262 u93 93),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2784 u117 117),(R Z5700 u112 112),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3619,(R Z7229 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,Z3883,(R (R (R Z7502 u83 83) u88 88) u92 92),Z184⟩,⟨Z1222,Z4903,Z1222,Z1222⟩,⟨Z2064,Z5380,Z2064,Z2064⟩,⟨Z2999,(R Z5808 u112 112),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z471 14),(R u81 Z4282 81),(R (R Z7639 u88 88) u89 89),(R u14 Z471 14)⟩,⟨Z1420,Z4994,Z1420,Z1420⟩,⟨(R u43 Z2245 43),Z5506,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3246,(R Z6426 u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R u81 Z4574 81),Z7776,(R u16 (R u14 Z790 14) 16)⟩,⟨Z1590,Z5207,Z1590,Z1590⟩,⟨(R u49 Z2531 49),Z5616,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R Z6967 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1104,Z4795,Z1104,Z1104⟩,⟨Z1884,Z5279,Z1884,Z1884⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z5720 u93 93) u112 112),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3675,Z7263,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),(R u81 Z4022 81),(R Z7531 u83 83),(R u14 Z262 14)⟩,⟨Z1311,Z4936,Z1311,Z1311⟩,⟨(R Z2096 u112 112),(R Z5411 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z3074,Z5842,Z3074,Z3074⟩⟩,⟨⟨(R u107 Z545 107),(R u81 Z4358 81),(R Z7656 u88 88),(R u107 Z545 107)⟩,⟨Z1477,Z5013,Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R (R Z5537 u93 93) u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3272,Z6577,Z3272,Z3272⟩⟩,⟨⟨Z954,(R Z4695 u112 112),Z954,Z954⟩,⟨Z1625,Z5229,Z1625,Z1625⟩,⟨Z2671,Z5649,Z2671,Z2671⟩,⟨Z3527,(R Z7041 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z4824,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨Z1955,(R Z5298 u112 112),Z1955,Z1955⟩,⟨Z2861,(R Z5752 u93 93),Z2861,Z2861⟩,⟨Z3722,(R (R Z7415 u82 82) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z335,(R u81 Z4082 81),(R (R Z7576 u85 85) u88 88),Z335⟩,⟨Z1328,Z4962,Z1328,Z1328⟩,⟨Z2203,(R Z5438 u112 112),Z2203,Z2203⟩,⟨(R u45 Z3115 45),(R Z5864 u112 112),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R u81 Z4418 81),(R (R Z7692 u89 89) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u14 Z1529 14),Z5033,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u45 Z2330 45),(R Z5572 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3295,(R Z6801 u83 83),Z3295,Z3295⟩⟩,⟨⟨Z1000,(R Z4740 u93 93),Z1000,Z1000⟩,⟨(R (R Z1675 u80 80) u88 88),Z5246,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2736,Z5669,Z2736,Z2736⟩,⟨Z3578,(R (R Z7192 u82 82) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z1164,(R Z4849 u93 93),Z1164,Z1164⟩,⟨Z1994,Z5328,Z1994,Z1994⟩,⟨(R Z2889 u88 88),(R Z5769 u112 112),(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z3774,(R (R Z7435 u82 82) u89 89),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7467 u82 82),(R u1 Z43 1)⟩,⟨Z1210,Z4882,Z1210,Z1210⟩,⟨Z2048,(R Z5363 u93 93),Z2048,Z2048⟩,⟨Z2968,Z5789,Z2968,Z2968⟩⟩,⟨⟨Z386,(R Z4235 u112 112),(R Z7608 u85 85),Z386⟩,⟨Z1386,Z4982,Z1386,Z1386⟩,⟨(R u107 Z2229 107),(R Z5483 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3207,(R Z6314 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R u81 Z4526 81) u93 93),(R Z7739 u92 92),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1576,Z5056,Z1576,Z1576⟩,⟨(R u16 Z2453 16),(R Z5598 u93 93),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3432,(R (R Z6936 u82 82) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z1056,(R Z4779 u112 112),Z1056,Z1056⟩,⟨Z1849,(R Z5266 u93 93),Z1849,Z1849⟩,⟨Z2795,Z5706,Z2795,Z2795⟩,⟨Z3635,(R (R Z7238 u89 89) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u81 Z3935 81),(R (R Z7507 u83 83) u88 88),(R (R Z189 u66 66) u67 67)⟩,⟨Z1227,Z4924,Z1227,Z1227⟩,⟨Z2068,(R Z5385 u112 112),Z2068,Z2068⟩,⟨(R u43 Z3018 43),Z5815,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u14 Z477 14),(R u81 Z4302 81),(R (R Z7643 u88 88) u92 92),(R u14 Z477 14)⟩,⟨Z1424,Z5000,Z1424,Z1424⟩,⟨(R u43 Z2249 43),(R Z5510 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3260,(R Z6442 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z794 16),(R (R u81 Z4602 81) u112 112),Z7790,(R u16 Z794 16)⟩,⟨Z1604,(R Z5211 u93 93),Z1604,Z1604⟩,⟨(R u49 Z2590 49),Z5622,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R Z6973 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1108,Z4801,Z1108,Z1108⟩,⟨Z1888,Z5283,Z1888,Z1888⟩,⟨Z2840,(R (R Z5733 u93 93) u112 112),Z2840,Z2840⟩,⟨Z3683,Z7292,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R u81 Z4034 81),(R Z7538 u83 83),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1315,(R Z4947 u112 112),Z1315,Z1315⟩,⟨Z2102,Z5415,Z2102,Z2102⟩,⟨Z3078,(R Z5846 u112 112),Z3078,Z3078⟩⟩,⟨⟨Z565,(R u81 Z4374 81),(R Z7663 u88 88),Z565⟩,⟨Z1489,Z5017,Z1489,Z1489⟩,⟨(R u109 Z2314 109),Z5544,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3276,Z6697,Z3276,Z3276⟩⟩,⟨⟨(R Z960 u17 17),(R (R u81 Z4706 81) u112 112),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u16 Z1635 16),Z5233,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z5653 u93 93),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3540,(R Z7086 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z1149,Z4835,Z1149,Z1149⟩,⟨Z1965,Z5302,Z1965,Z1965⟩,⟨Z2866,(R Z5756 u112 112),Z2866,Z2866⟩,⟨Z3739,(R (R Z7421 u82 82) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u81 Z4106 81),(R (R Z7582 u85 85) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1354 u82 82) u89 89) u92 92),Z4966,(R (R (R Z1354 u82 82) u89 89) u92 92),(R (R (R Z1354 u82 82) u89 89) u92 92)⟩,⟨(R u43 Z2210 43),Z5445,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3134 109),(R Z5868 u112 112),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R u81 Z4434 81),(R Z7697 u89 89),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1535 14),Z5038,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 Z2334 45),Z5576,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3303,(R Z6810 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z1004,Z4744,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5250,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2749,(R Z5675 u112 112),Z2749,Z2749⟩,⟨Z3585,(R Z7200 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z1170,(R Z4857 u93 93),Z1170,Z1170⟩,⟨Z2008,(R Z5335 u112 112),Z2008,Z2008⟩,⟨(R u49 Z2902 49),Z5773,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3810,(R (R Z7443 u82 82) u89 89),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R Z7485 u82 82),(R u1 Z101 1)⟩,⟨Z1214,(R Z4895 u112 112),Z1214,Z1214⟩,⟨Z2052,(R Z5370 u93 93),Z2052,Z2052⟩,⟨Z2985,(R Z5797 u112 112),Z2985,Z2985⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R u81 Z4250 81),(R Z7622 u85 85),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u92 92),(R Z4986 u112 112),(R (R (R Z1410 u83 83) u89 89) u92 92),(R (R (R Z1410 u83 83) u89 89) u92 92)⟩,⟨(R u107 Z2234 107),(R Z5494 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,(R (R Z6402 u85 85) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z782 16),(R (R u81 Z4542 81) u93 93),(R Z7745 u92 92),(R u16 Z782 16)⟩,⟨Z1582,(R Z5197 u93 93),Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R Z5607 u93 93),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3451,(R Z6944 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z1096,Z4783,Z1096,Z1096⟩,⟨Z1858,Z5271,Z1858,Z1858⟩,⟨Z2802,(R Z5710 u93 93),Z2802,Z2802⟩,⟨Z3654,(R Z7244 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u81 Z3986 81),(R (R Z7521 u83 83) u89 89),(R u1 Z195 1)⟩,⟨Z1267,Z4928,Z1267,Z1267⟩,⟨Z2079,(R Z5398 u112 112),Z2079,Z2079⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z5829 u112 112),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R u81 Z4318 81),(R (R Z7648 u88 88) u92 92),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1428,(R Z5004 u93 93),Z1428,Z1428⟩,⟨(R u107 Z2270 107),(R Z5521 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3264,(R Z6457 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z894,(R (R u81 Z4654 81) u112 112),Z7805,Z894⟩,⟨Z1608,Z5218,Z1608,Z1608⟩,⟨Z2637,Z5640,Z2637,Z2637⟩,⟨Z3503,(R Z6983 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1112,Z4809,Z1112,Z1112⟩,⟨Z1913,Z5289,Z1913,Z1913⟩,⟨Z2852,(R (R Z5744 u93 93) u112 112),Z2852,Z2852⟩,⟨Z3710,(R (R Z7402 u82 82) u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u81 Z4054 81),(R Z7560 u83 83),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨Z1320,Z4953,Z1320,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5422,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3100 u92 92),(R Z5856 u112 112),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R u81 Z4390 81),(R Z7677 u88 88),(R u16 Z582 16)⟩,⟨Z1520,(R Z5024 u112 112),Z1520,Z1520⟩,⟨(R u109 Z2320 109),Z5548,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3280,(R (R Z6783 u82 82) u92 92),Z3280,Z3280⟩⟩,⟨⟨Z992,(R u81 Z4722 81),Z992,Z992⟩,⟨(R u16 Z1642 16),Z5238,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2680 u114 114),(R Z5661 u93 93),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3551,(R (R Z7107 u88 88) u89 89),Z3551,Z3551⟩⟩,⟨⟨Z1153,Z4839,Z1153,Z1153⟩,⟨Z1982,(R Z5306 u112 112),Z1982,Z1982⟩,⟨Z2871,Z5760,Z2871,Z2871⟩,⟨Z3759,(R (R Z7425 u82 82) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z353,(R u81 Z4190 81),(R (R Z7589 u85 85) u92 92),Z353⟩,⟨(R (R Z1359 u82 82) u92 92),Z4970,(R (R Z1359 u82 82) u92 92),(R (R Z1359 u82 82) u92 92)⟩,⟨(R u43 Z2214 43),Z5450,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3180,Z5872,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R u81 Z4458 81),(R Z7704 u89 89),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1539 14),(R Z5042 u112 112),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5580 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3314 u112 112),(R Z6838 u89 89),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z1008,Z4749,Z1008,Z1008⟩,⟨Z1756,Z5254,Z1756,Z1756⟩,⟨Z2757,Z5686,Z2757,Z2757⟩,⟨Z3594,(R (R Z7216 u85 85) u89 89),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z1195 u83 83) u85 85) u88 88),(R Z4863 u112 112),(R (R (R Z1195 u83 83) u85 85) u88 88),(R (R (R Z1195 u83 83) u85 85) u88 88)⟩,⟨Z2018,(R Z5341 u93 93),Z2018,Z2018⟩,⟨Z2949,Z5777,Z2949,Z2949⟩,⟨Z3827,(R (R Z7448 u82 82) u92 92),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7455 u82 82),(R u1 Z8 1)⟩,⟨Z1203,Z4868,Z1203,Z1203⟩,⟨Z2032,Z5349,Z2032,Z2032⟩,⟨Z2958,(R Z5782 u112 112),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z367 16),(R (R u81 Z4210 81) u93 93),(R Z7597 u85 85),(R u16 Z367 16)⟩,⟨Z1365,Z4975,Z1365,Z1365⟩,⟨(R u43 Z2221 43),(R (R Z5459 u93 93) u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3186,(R Z6118 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z764,(R u81 Z4490 81),(R Z7729 u89 89),Z764⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5049 u112 112),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5585,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,Z6851,Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),Z4771,(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1036 u82 82) u83 83) u88 88) u92 92)⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(R Z5259 u93 93),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2781 u114 114) u117 117),Z5697,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3615,(R Z7226 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R (R Z7495 u83 83) u85 85),Z162⟩,⟨Z1219,Z4900,Z1219,Z1219⟩,⟨Z2060,(R Z5377 u112 112),Z2060,Z2060⟩,⟨(R (R Z2996 u114 114) u121 121),Z5805,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z459,(R (R u81 Z4270 81) u93 93),(R (R Z7634 u88 88) u89 89),Z459⟩,⟨Z1417,(R Z4991 u93 93),Z1417,Z1417⟩,⟨Z2242,(R Z5501 u112 112),Z2242,Z2242⟩,⟨Z3237,(R Z6416 u85 85),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z787 16),(R u81 Z4562 81),Z7773,(R u16 Z787 16)⟩,⟨Z1587,Z5204,Z1587,Z1587⟩,⟨(R u49 Z2527 49),(R Z5612 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R (R Z6961 u85 85) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z1101,Z4789,Z1101,Z1101⟩,⟨Z1876,Z5276,Z1876,Z1876⟩,⟨Z2823,(R Z5715 u93 93),Z2823,Z2823⟩,⟨Z3670,(R Z7255 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R u81 Z4006 81) u93 93),(R (R Z7528 u83 83) u92 92),(R u14 Z249 14)⟩,⟨Z1308,Z4933,Z1308,Z1308⟩,⟨Z2088,(R Z5408 u112 112),Z2088,Z2088⟩,⟨Z3067,Z5839,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z528 43),(R u81 Z4346 81),(R Z7653 u88 88),(R u43 Z528 43)⟩,⟨Z1436,(R Z5010 u93 93),Z1436,Z1436⟩,⟨(R u107 Z2278 107),(R Z5527 u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3269,(R Z6501 u89 89),Z3269,Z3269⟩⟩,⟨⟨(R Z908 u17 17),(R u81 Z4686 81),Z7847,(R Z908 u17 17)⟩,⟨(R Z1620 u93 93),(R Z5224 u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2648,(R Z5646 u112 112),Z2648,Z2648⟩,⟨Z3519,Z7005,Z3519,Z3519⟩⟩,⟨⟨Z1141,Z4816,Z1141,Z1141⟩,⟨Z1947,Z5294,Z1947,Z1947⟩,⟨Z2858,(R Z5749 u93 93),Z2858,Z2858⟩,⟨Z3718,(R (R (R Z7412 u82 82) u85 85) u89 89),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z320,(R u81 Z4070 81),(R (R Z7572 u85 85) u88 88),Z320⟩,⟨Z1325,Z4959,Z1325,Z1325⟩,⟨Z2178,Z5434,Z2178,Z2178⟩,⟨Z3105,Z5861,Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R u81 Z4406 81),(R (R Z7688 u89 89) u92 92),(R Z613 u80 80)⟩,⟨Z1526,Z5029,Z1526,Z1526⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3291,(R (R Z6796 u83 83) u92 92),Z3291,Z3291⟩⟩,⟨⟨Z997,Z4737,Z997,Z997⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5243,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2699 49),Z5666,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3572,(R (R Z7189 u82 82) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1160,Z4846,Z1160,Z1160⟩,⟨Z1991,Z5311,Z1991,Z1991⟩,⟨Z2880,Z5766,Z2880,Z2880⟩,⟨Z3765,(R (R Z7432 u82 82) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7459 u82 82),(R u1 Z39 1)⟩,⟨Z1207,Z4875,Z1207,Z1207⟩,⟨Z2044,Z5354,Z2044,Z2044⟩,⟨Z2962,Z5786,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z373 16),(R u81 Z4226 81),(R Z7602 u85 85),(R u16 Z373 16)⟩,⟨Z1383,Z4979,Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z5476 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3202,(R (R Z6298 u82 82) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z774 u80 80),(R u81 Z4510 81),(R Z7736 u92 92),(R Z774 u80 80)⟩,⟨Z1572,Z5053,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5593 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R (R Z6933 u82 82) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z4775,(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5263 u93 93) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z5701 u112 112),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3620,(R Z7234 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,Z3884,(R (R Z7503 u83 83) u88 88),Z185⟩,⟨Z1223,Z4921,Z1223,Z1223⟩,⟨Z2065,Z5381,Z2065,Z2065⟩,⟨(R u43 Z3005 43),(R Z5809 u112 112),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u14 Z472 14),(R u81 Z4290 81),(R (R Z7640 u88 88) u89 89),(R u14 Z472 14)⟩,⟨Z1421,Z4995,Z1421,Z1421⟩,⟨(R u43 Z2246 43),Z5507,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3252,(R Z6430 u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R u81 Z4578 81),Z7782,(R u16 (R u14 Z791 14) 16)⟩,⟨Z1591,Z5208,Z1591,Z1591⟩,⟨(R u49 Z2532 49),Z5619,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,(R Z6970 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1105,Z4796,Z1105,Z1105⟩,⟨Z1885,(R Z5280 u112 112),Z1885,Z1885⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z5721 u93 93),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3677,Z7264,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),(R u81 Z4026 81),(R Z7533 u83 83),(R u14 Z267 14)⟩,⟨Z1312,Z4938,Z1312,Z1312⟩,⟨(R Z2099 u112 112),Z5412,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z3075,(R Z5843 u112 112),Z3075,Z3075⟩⟩,⟨⟨(R u107 Z548 107),(R u81 Z4362 81),(R Z7657 u88 88),(R u107 Z548 107)⟩,⟨Z1484,Z5014,Z1484,Z1484⟩,⟨(R u45 Z2311 45),(R Z5539 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3273,Z6597,Z3273,Z3273⟩⟩,⟨⟨(R Z957 u17 17),(R (R u81 Z4698 81) u112 112),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u16 Z1628 16),(R Z5230 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2672,Z5650,Z2672,Z2672⟩,⟨Z3531,(R Z7042 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z4825,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z1956,Z5299,Z1956,Z1956⟩,⟨Z2862,Z5753,Z2862,Z2862⟩,⟨Z3733,(R (R Z7417 u82 82) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z336,(R u81 Z4094 81),(R (R Z7577 u85 85) u88 88),Z336⟩,⟨Z1330,Z4963,Z1330,Z1330⟩,⟨Z2204,Z5439,Z2204,Z2204⟩,⟨(R u45 Z3121 45),(R Z5865 u112 112),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R u81 Z4422 81),(R (R Z7693 u89 89) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u14 Z1531 14),Z5034,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2331 45),Z5573,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3297,(R (R Z6806 u85 85) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z1001,Z4741,Z1001,Z1001⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5247 u93 93),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2743,Z5670,Z2743,Z2743⟩,⟨Z3579,(R Z7193 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1166,(R (R Z4854 u93 93) u112 112),Z1166,Z1166⟩,⟨Z1995,(R Z5329 u93 93),Z1995,Z1995⟩,⟨(R Z2890 u88 88),Z5770,(R Z2890 u88 88),(R Z2890 u88 88)⟩,⟨Z3794,(R (R Z7438 u82 82) u89 89),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7475 u82 82),(R u1 Z45 1)⟩,⟨Z1211,(R Z4884 u112 112),Z1211,Z1211⟩,⟨Z2049,(R Z5364 u93 93),Z2049,Z2049⟩,⟨Z2970,(R Z5791 u112 112),Z2970,Z2970⟩⟩,⟨⟨Z392,(R u81 Z4238 81),(R Z7609 u85 85),Z392⟩,⟨(R (R (R Z1407 u83 83) u89 89) u92 92),Z4983,(R (R (R Z1407 u83 83) u89 89) u92 92),(R (R (R Z1407 u83 83) u89 89) u92 92)⟩,⟨(R u107 Z2230 107),Z5484,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3208,(R Z6316 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R u81 Z4530 81) u93 93),(R Z7740 u92 92),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1577,Z5194,Z1577,Z1577⟩,⟨(R u16 Z2455 16),(R (R Z5603 u93 93) u112 112),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3433,(R Z6937 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1057,Z4780,Z1057,Z1057⟩,⟨Z1850,(R Z5267 u93 93),Z1850,Z1850⟩,⟨Z2796,Z5707,Z2796,Z2796⟩,⟨Z3639,(R Z7239 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R u81 Z3955 81) u112 112),(R (R Z7511 u83 83) u88 88),(R (R Z190 u66 66) u67 67)⟩,⟨Z1255,Z4925,Z1255,Z1255⟩,⟨Z2069,Z5386,Z2069,Z2069⟩,⟨(R u107 Z3031 107),(R Z5818 u112 112),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u14 Z478 14),(R u81 Z4306 81),(R (R Z7644 u88 88) u92 92),(R u14 Z478 14)⟩,⟨Z1425,Z5001,Z1425,Z1425⟩,⟨(R u43 Z2250 43),Z5511,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3261,(R Z6446 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z795 16),(R u81 Z4610 81),Z7793,(R u16 Z795 16)⟩,⟨Z1605,Z5213,Z1605,Z1605⟩,⟨(R u49 Z2591 49),(R Z5627 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,(R Z6974 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1109,Z4804,Z1109,Z1109⟩,⟨Z1889,Z5284,Z1889,Z1889⟩,⟨Z2846,(R Z5734 u93 93),Z2846,Z2846⟩,⟨Z3684,(R (R (R Z7398 u82 82) u83 83) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R u81 Z4038 81),(R Z7541 u83 83),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5416,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3080,(R Z5853 u112 112),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z576 16),(R (R u81 Z4378 81) u93 93),(R Z7665 u88 88),(R u16 Z576 16)⟩,⟨Z1490,Z5018,Z1490,Z1490⟩,⟨(R u109 Z2315 109),Z5545,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3277,(R Z6751 u85 85),Z3277,Z3277⟩⟩,⟨⟨Z989,(R u81 Z4710 81),Z989,Z989⟩,⟨(R u16 Z1637 16),Z5234,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z5654 u93 93),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3545,(R Z7098 u85 85),Z3545,Z3545⟩⟩,⟨⟨Z1150,Z4836,Z1150,Z1150⟩,⟨Z1967,(R Z5303 u112 112),Z1967,Z1967⟩,⟨Z2867,Z5757,Z2867,Z2867⟩,⟨Z3741,(R (R Z7422 u82 82) u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 Z4110 81),(R (R Z7584 u85 85) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u92 92),Z4967,(R (R (R Z1355 u82 82) u89 89) u92 92),(R (R (R Z1355 u82 82) u89 89) u92 92)⟩,⟨(R u43 Z2211 43),Z5446,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3158,Z5869,Z3158,Z3158⟩⟩,⟨⟨(R u45 Z634 45),(R u81 Z4442 81),(R Z7699 u89 89),(R u45 Z634 45)⟩,⟨(R u14 Z1536 14),Z5039,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 Z2335 45),(R Z5577 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3305,(R (R Z6819 u88 88) u92 92),Z3305,Z3305⟩⟩,⟨⟨Z1005,(R Z4746 u112 112),Z1005,Z1005⟩,⟨Z1731,Z5251,Z1731,Z1731⟩,⟨Z2750,Z5679,Z2750,Z2750⟩,⟨Z3589,(R Z7201 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1172,(R Z4858 u93 93),Z1172,Z1172⟩,⟨Z2009,Z5336,Z2009,Z2009⟩,⟨Z2916,(R Z5774 u112 112),Z2916,Z2916⟩,⟨Z3811,(R (R Z7444 u82 82) u92 92),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,(R Z7488 u82 82),Z141⟩,⟨Z1215,(R Z4896 u112 112),Z1215,Z1215⟩,⟨Z2054,(R Z5372 u93 93),Z2054,Z2054⟩,⟨Z2988,Z5798,Z2988,Z2988⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R u81 Z4254 81),(R Z7628 u85 85),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1411 u83 83) u92 92),Z4987,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u107 Z2238 107),Z5496,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3232,(R (R Z6404 u85 85) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z783 16),(R (R u81 Z4546 81) u93 93),(R Z7749 u92 92),(R u16 Z783 16)⟩,⟨Z1583,Z5198,Z1583,Z1583⟩,⟨(R u49 Z2495 49),Z5608,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,(R Z6945 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z1097,Z4785,Z1097,Z1097⟩,⟨Z1859,(R Z5272 u112 112),Z1859,Z1859⟩,⟨Z2804,(R Z5711 u93 93),Z2804,Z2804⟩,⟨Z3656,(R Z7246 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u81 Z3990 81),(R (R Z7522 u83 83) u92 92),(R u1 Z206 1)⟩,⟨(R Z1276 u17 17),Z4929,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2081,(R Z5403 u112 112),Z2081,Z2081⟩,⟨Z3052,(R Z5830 u112 112),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R u81 Z4322 81),(R (R Z7649 u88 88) u92 92),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1429,(R Z5005 u93 93),Z1429,Z1429⟩,⟨(R u107 Z2271 107),Z5522,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3265,(R Z6458 u88 88),Z3265,Z3265⟩⟩,⟨⟨(R Z904 u17 17),(R (R u81 Z4674 81) u112 112),Z7807,(R Z904 u17 17)⟩,⟨Z1615,Z5219,Z1615,Z1615⟩,⟨Z2639,Z5642,Z2639,Z2639⟩,⟨Z3506,(R Z6991 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1113,Z4810,Z1113,Z1113⟩,⟨(R u109 Z1918 109),Z5290,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2854,(R (R Z5745 u93 93) u112 112),Z2854,Z2854⟩,⟨Z3712,(R (R Z7405 u82 82) u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z300,Z4055,(R (R (R Z7567 u85 85) u88 88) u89 89),Z300⟩,⟨Z1321,Z4954,Z1321,Z1321⟩,⟨Z2155,(R Z5426 u112 112),Z2155,Z2155⟩,⟨(R Z3101 u92 92),Z5857,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z589,(R u81 Z4394 81),(R Z7678 u88 88),Z589⟩,⟨(R u14 Z1522 14),Z5025,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u109 Z2322 109),Z5549,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3281,(R Z6784 u82 82),Z3281,Z3281⟩⟩,⟨⟨Z993,(R u81 Z4726 81),Z993,Z993⟩,⟨(R u16 Z1644 16),Z5239,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2687 49),(R Z5662 u93 93),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3553,(R Z7109 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z1154,Z4840,Z1154,Z1154⟩,⟨Z1985,Z5307,Z1985,Z1985⟩,⟨Z2872,Z5761,Z2872,Z2872⟩,⟨Z3760,(R (R Z7426 u82 82) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u16 Z355 16),(R u81 Z4194 81),(R (R Z7591 u85 85) u92 92),(R u16 Z355 16)⟩,⟨Z1360,Z4971,Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z5451,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3181,(R Z5903 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R u81 Z4462 81),(R Z7708 u89 89),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1556,Z5044,Z1556,Z1556⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5581,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3315 u112 112),(R Z6839 u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z1009,Z4750,Z1009,Z1009⟩,⟨Z1768,Z5255,Z1768,Z1768⟩,⟨Z2774,(R Z5688 u112 112),Z2774,Z2774⟩,⟨Z3595,(R (R Z7217 u85 85) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u88 88),Z4864,(R (R (R Z1196 u83 83) u85 85) u88 88),(R (R (R Z1196 u83 83) u85 85) u88 88)⟩,⟨Z2020,Z5342,Z2020,Z2020⟩,⟨Z2950,Z5778,Z2950,Z2950⟩,⟨Z3829,(R (R Z7449 u82 82) u92 92),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R Z7456 u82 82),(R u1 Z9 1)⟩,⟨Z1204,(R Z4871 u112 112),Z1204,Z1204⟩,⟨Z2034,Z5350,Z2034,Z2034⟩,⟨Z2959,Z5783,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z368 16),(R u81 Z4214 81),(R Z7599 u85 85),(R u16 Z368 16)⟩,⟨Z1368,Z4976,Z1368,Z1368⟩,⟨(R u43 Z2222 43),(R Z5460 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3195,(R Z6182 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z767,(R (R u81 Z4494 81) u112 112),(R Z7731 u89 89),Z767⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5050 u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5586,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,Z6853,Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),Z4772,(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92),(R (R (R (R Z1037 u82 82) u83 83) u88 88) u92 92)⟩,⟨Z1784,(R Z5260 u93 93),Z1784,Z1784⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z5698 u112 112),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3616,(R (R Z7227 u88 88) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R (R Z7500 u83 83) u85 85),Z164⟩,⟨Z1220,Z4901,Z1220,Z1220⟩,⟨Z2061,Z5378,Z2061,Z2061⟩,⟨(R (R Z2997 u114 114) u121 121),Z5806,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u14 Z465 14),(R u81 Z4274 81),(R (R Z7635 u88 88) u89 89),(R u14 Z465 14)⟩,⟨Z1418,Z4992,Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R Z5502 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3239,(R Z6418 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R u81 Z4566 81),Z7774,(R u16 (R u14 Z788 14) 16)⟩,⟨Z1588,Z5205,Z1588,Z1588⟩,⟨(R u49 Z2528 49),Z5614,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z6962 u85 85),Z3463,Z3463⟩⟩,⟨⟨Z1102,Z4790,Z1102,Z1102⟩,⟨Z1879,Z5277,Z1879,Z1879⟩,⟨Z2833,(R Z5716 u93 93),Z2833,Z2833⟩,⟨Z3672,(R Z7256 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u14 Z258 14),(R u81 Z4010 81),(R (R Z7529 u83 83) u92 92),(R u14 Z258 14)⟩,⟨Z1309,Z4934,Z1309,Z1309⟩,⟨Z2091,(R Z5409 u112 112),Z2091,Z2091⟩,⟨Z3068,Z5840,Z3068,Z3068⟩⟩,⟨⟨(R u43 Z531 43),(R (R u81 Z4350 81) u112 112),(R Z7654 u88 88),(R u43 Z531 43)⟩,⟨Z1439,(R Z5011 u93 93),Z1439,Z1439⟩,⟨(R u45 Z2300 45),Z5529,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3270,(R Z6534 u92 92),Z3270,Z3270⟩⟩,⟨⟨Z941,(R u81 Z4690 81),Z941,Z941⟩,⟨(R Z1622 u93 93),Z5226,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨Z2650,Z5647,Z2650,Z2650⟩,⟨Z3524,Z7012,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),(R Z4821 u112 112),(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z1950,Z5295,Z1950,Z1950⟩,⟨Z2859,(R Z5750 u93 93),Z2859,Z2859⟩,⟨Z3719,(R (R (R Z7413 u82 82) u85 85) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z323,(R u81 Z4074 81),(R (R Z7573 u85 85) u88 88),Z323⟩,⟨Z1326,Z4960,Z1326,Z1326⟩,⟨Z2201,Z5435,Z2201,Z2201⟩,⟨(R u45 Z3108 45),Z5862,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R u81 Z4410 81),(R (R Z7689 u89 89) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u14 Z1527 14),(R Z5031 u112 112),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 Z2327 109),(R Z5567 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3292,(R Z6797 u83 83),Z3292,Z3292⟩⟩,⟨⟨Z998,Z4738,Z998,Z998⟩,⟨(R (R Z1673 u88 88) u92 92),Z5244,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2700 49),(R Z5667 u112 112),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3574,(R (R Z7190 u82 82) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z1161,Z4847,Z1161,Z1161⟩,⟨Z1992,Z5312,Z1992,Z1992⟩,⟨Z2883,Z5767,Z2883,Z2883⟩,⟨Z3769,(R (R Z7433 u82 82) u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7460 u82 82),(R u1 Z41 1)⟩,⟨Z1208,(R Z4878 u112 112),Z1208,Z1208⟩,⟨Z2046,(R Z5358 u112 112),Z2046,Z2046⟩,⟨Z2963,Z5787,Z2963,Z2963⟩⟩,⟨⟨Z380,(R u81 Z4230 81),(R Z7603 u85 85),Z380⟩,⟨Z1384,(R Z4980 u93 93),Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z5477,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3205,(R (R Z6300 u82 82) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),(R (R u81 Z4514 81) u93 93),(R Z7737 u92 92),(R Z775 u80 80)⟩,⟨Z1573,Z5054,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5595,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,(R (R Z6934 u82 82) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u92 92),Z4776,(R (R (R Z1041 u82 82) u88 88) u92 92),(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R Z5264 u93 93),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨Z2787,Z5704,Z2787,Z2787⟩,⟨Z3632,(R Z7236 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z186,Z3885,(R (R Z7504 u83 83) u88 88),Z186⟩,⟨Z1224,Z4922,Z1224,Z1224⟩,⟨Z2066,Z5383,Z2066,Z2066⟩,⟨(R u43 Z3009 43),(R Z5810 u112 112),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z475,(R (R u81 Z4294 81) u112 112),(R (R Z7641 u88 88) u89 89),Z475⟩,⟨Z1422,(R Z4997 u112 112),Z1422,Z1422⟩,⟨(R u43 Z2247 43),Z5508,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3255,(R Z6434 u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R u81 Z4582 81),Z7784,(R u16 (R u14 Z792 14) 16)⟩,⟨Z1592,Z5209,Z1592,Z1592⟩,⟨(R u49 Z2579 49),(R Z5620 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,(R (R Z6971 u88 88) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1106,Z4797,Z1106,Z1106⟩,⟨Z1886,Z5281,Z1886,Z1886⟩,⟨(R Z2838 u115 115),(R Z5724 u93 93),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3680,Z7270,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z270,(R (R u81 Z4030 81) u112 112),(R Z7534 u83 83),Z270⟩,⟨Z1313,Z4939,Z1313,Z1313⟩,⟨(R Z2100 u112 112),Z5413,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z3076,(R Z5844 u112 112),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z557 107),(R u81 Z4366 81),(R Z7658 u88 88),(R u107 Z557 107)⟩,⟨Z1487,Z5015,Z1487,Z1487⟩,⟨(R u45 Z2312 45),Z5542,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,Z6657,Z3274,Z3274⟩⟩,⟨⟨(R Z958 u17 17),(R Z4699 u112 112),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u16 Z1631 16),Z5231,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2673,Z5651,Z2673,Z2673⟩,⟨Z3533,(R Z7073 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1147 u82 82) u88 88),(R Z4827 u93 93),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z1961,Z5300,Z1961,Z1961⟩,⟨Z2864,Z5754,Z2864,Z2864⟩,⟨Z3735,(R (R Z7418 u82 82) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z346,(R u81 Z4098 81),(R (R (R Z7578 u85 85) u89 89) u92 92),Z346⟩,⟨Z1332,Z4964,Z1332,Z1332⟩,⟨Z2205,Z5440,Z2205,Z2205⟩,⟨(R u45 Z3124 45),(R Z5866 u112 112),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z618,(R (R u81 Z4426 81) u93 93),(R (R Z7695 u89 89) u92 92),Z618⟩,⟨Z1532,Z5035,Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z5574,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3299,(R (R Z6808 u85 85) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z1002,Z4742,Z1002,Z1002⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5248,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2745,Z5671,Z2745,Z2745⟩,⟨Z3581,(R Z7196 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z1167,(R Z4855 u93 93),Z1167,Z1167⟩,⟨Z1996,Z5330,Z1996,Z1996⟩,⟨(R Z2891 u88 88),Z5771,(R Z2891 u88 88),(R Z2891 u88 88)⟩,⟨Z3799,(R (R Z7440 u82 82) u89 89),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7482 u82 82),(R u1 Z91 1)⟩,⟨Z1212,Z4887,Z1212,Z1212⟩,⟨Z2050,(R (R Z5368 u93 93) u112 112),Z2050,Z2050⟩,⟨Z2971,Z5792,Z2971,Z2971⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R u81 Z4242 81),(R Z7611 u85 85),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u92 92),Z4984,(R (R (R Z1408 u83 83) u89 89) u92 92),(R (R (R Z1408 u83 83) u89 89) u92 92)⟩,⟨(R u107 Z2232 107),(R Z5489 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3209,(R (R Z6350 u83 83) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (R u81 Z4534 81) u93 93) u112 112),(R Z7743 u92 92),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1579,Z5195,Z1579,Z1579⟩,⟨Z2456,(R Z5604 u93 93),Z2456,Z2456⟩,⟨Z3434,(R Z6938 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z1065 u17 17),Z4781,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1853,Z5268,Z1853,Z1853⟩,⟨Z2797,(R Z5708 u93 93),Z2797,Z2797⟩,⟨Z3652,(R Z7240 u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u81 Z3974 81),(R (R (R Z7512 u83 83) u89 89) u92 92),(R (R Z191 u66 66) u67 67)⟩,⟨Z1258,(R Z4926 u93 93),Z1258,Z1258⟩,⟨Z2076,Z5389,Z2076,Z2076⟩,⟨(R u107 Z3035 107),Z5819,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z501,(R u81 Z4310 81),(R (R Z7646 u88 88) u92 92),Z501⟩,⟨Z1426,(R Z5002 u93 93),Z1426,Z1426⟩,⟨(R u43 Z2251 43),Z5515,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3262,(R (R Z6449 u88 88) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z796 16),(R u81 Z4626 81),Z7795,(R u16 Z796 16)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨Z2628,(R Z5633 u112 112),Z2628,Z2628⟩,⟨Z3498,(R Z6978 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1110,Z4805,Z1110,Z1110⟩,⟨Z1890,(R Z5287 u112 112),Z1890,Z1890⟩,⟨Z2847,(R (R Z5738 u93 93) u112 112),Z2847,Z2847⟩,⟨Z3707,(R (R (R Z7399 u82 82) u83 83) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u81 Z4042 81),(R Z7543 u83 83),(R (R Z296 u66 66) u69 69)⟩,⟨Z1317,Z4951,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5417,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3089,(R Z5854 u112 112),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z577 16),(R u81 Z4382 81),(R Z7666 u88 88),(R u16 Z577 16)⟩,⟨Z1491,Z5019,Z1491,Z1491⟩,⟨(R u109 Z2316 109),(R Z5546 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3278,(R (R Z6779 u82 82) u83 83),Z3278,Z3278⟩⟩,⟨⟨Z990,(R u81 Z4714 81),Z990,Z990⟩,⟨(R u16 Z1639 16),Z5235,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z5658 u93 93) u112 112),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3546,(R Z7099 u85 85),Z3546,Z3546⟩⟩,⟨⟨Z1151,Z4837,Z1151,Z1151⟩,⟨Z1969,(R Z5304 u112 112),Z1969,Z1969⟩,⟨Z2868,Z5758,Z2868,Z2868⟩,⟨Z3756,(R (R (R Z7423 u82 82) u88 88) u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 Z4114 81),(R (R Z7587 u85 85) u89 89),(R Z350 u69 69)⟩,⟨(R (R Z1356 u89 89) u92 92),(R Z4968 u93 93),(R (R Z1356 u89 89) u92 92),(R (R Z1356 u89 89) u92 92)⟩,⟨(R u43 Z2212 43),Z5448,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3169,Z5870,Z3169,Z3169⟩⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93),(R (R u81 Z4450 81) u112 112),(R Z7702 u89 89),(R (R (R (R Z665 u69 69) u73 73) u78 78) u93 93)⟩,⟨Z1537,Z5040,Z1537,Z1537⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5578 u112 112),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3308,(R Z6820 u88 88),Z3308,Z3308⟩⟩,⟨⟨Z1006,Z4747,Z1006,Z1006⟩,⟨Z1742,Z5252,Z1742,Z1742⟩,⟨Z2754,Z5680,Z2754,Z2754⟩,⟨Z3591,(R (R Z7204 u83 83) u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1173,Z4859,Z1173,Z1173⟩,⟨Z2012,Z5338,Z2012,Z2012⟩,⟨Z2946,Z5775,Z2946,Z2946⟩,⟨Z3823,(R (R Z7445 u82 82) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3877,(R (R (R Z7489 u83 83) u85 85) u88 88),Z157⟩,⟨Z1216,(R Z4897 u112 112),Z1216,Z1216⟩,⟨Z2055,Z5373,Z2055,Z2055⟩,⟨Z2991,(R Z5802 u112 112),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),(R u81 Z4258 81),(R Z7629 u85 85),(R u1 Z420 1)⟩,⟨Z1414,Z4988,Z1414,Z1414⟩,⟨(R u107 Z2239 107),Z5498,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3234,(R (R Z6406 u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z784 16),(R (R u81 Z4550 81) u93 93),(R Z7762 u92 92),(R u16 Z784 16)⟩,⟨Z1584,Z5199,Z1584,Z1584⟩,⟨(R u49 Z2496 49),Z5609,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R (R Z6947 u83 83) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z1098,Z4786,Z1098,Z1098⟩,⟨Z1862,Z5273,Z1862,Z1862⟩,⟨Z2807,(R (R Z5712 u93 93) u112 112),Z2807,Z2807⟩,⟨Z3661,(R Z7247 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u81 Z3994 81),(R (R Z7523 u83 83) u92 92),(R u1 Z207 1)⟩,⟨(R Z1278 u17 17),Z4930,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2082,Z5404,Z2082,Z2082⟩,⟨Z3056,(R Z5831 u112 112),Z3056,Z3056⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R u81 Z4326 81) u93 93),(R (R Z7650 u88 88) u92 92),(R (R Z511 u66 66) u78 78)⟩,⟨Z1431,(R (R Z5007 u93 93) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2272 107),Z5524,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3266,(R Z6460 u88 88),Z3266,Z3266⟩⟩,⟨⟨(R Z905 u17 17),(R Z4675 u112 112),Z7813,(R Z905 u17 17)⟩,⟨Z1617,Z5221,Z1617,Z1617⟩,⟨Z2645,(R Z5643 u112 112),Z2645,Z2645⟩,⟨Z3510,(R Z6992 u92 92),Z3510,Z3510⟩⟩,⟨⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z1943,Z5291,Z1943,Z1943⟩,⟨Z2855,(R (R Z5746 u93 93) u112 112),Z2855,Z2855⟩,⟨Z3713,(R (R Z7406 u82 82) u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z307,(R u81 Z4058 81),(R (R (R Z7568 u85 85) u88 88) u92 92),Z307⟩,⟨Z1322,(R Z4955 u93 93),Z1322,Z1322⟩,⟨Z2169,Z5427,Z2169,Z2169⟩,⟨(R Z3102 u92 92),Z5858,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,(R u81 Z4398 81),(R Z7681 u88 88),Z593⟩,⟨Z1523,Z5026,Z1523,Z1523⟩,⟨(R u109 Z2323 109),Z5550,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3282,(R Z6788 u82 82),Z3282,Z3282⟩⟩,⟨⟨Z994,(R u81 Z4730 81),Z994,Z994⟩,⟨(R u16 Z1645 16),Z5240,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2688 49),Z5663,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3564,(R Z7119 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1155,Z4841,Z1155,Z1155⟩,⟨Z1988,Z5308,Z1988,Z1988⟩,⟨Z2874,(R Z5763 u112 112),Z2874,Z2874⟩,⟨Z3761,(R (R Z7428 u82 82) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 Z4198 81),(R (R Z7592 u85 85) u92 92),(R u16 Z362 16)⟩,⟨Z1361,Z4972,Z1361,Z1361⟩,⟨(R u43 Z2217 43),Z5453,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3182,(R Z5978 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u14 Z696 14),(R u81 Z4466 81),(R Z7709 u89 89),(R u14 Z696 14)⟩,⟨Z1558,Z5045,Z1558,Z1558⟩,⟨(R u109 Z2360 109),Z5582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3316 u112 112),(R Z6840 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z1010,Z4768,Z1010,Z1010⟩,⟨(R (R Z1779 u66 66) u97 97),Z5256,(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨Z2775,(R Z5693 u112 112),Z2775,Z2775⟩,⟨Z3596,(R Z7218 u85 85),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u88 88),Z4865,(R (R (R Z1197 u83 83) u85 85) u88 88),(R (R (R Z1197 u83 83) u85 85) u88 88)⟩,⟨Z2021,Z5343,Z2021,Z2021⟩,⟨Z2952,(R Z5779 u112 112),Z2952,Z2952⟩,⟨Z3830,(R (R Z7451 u82 82) u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3859,(R Z7457 u82 82),(R (R u1 Z18 1) u17 17)⟩,⟨Z1205,Z4872,Z1205,Z1205⟩,⟨Z2041,Z5351,Z2041,Z2041⟩,⟨Z2960,Z5784,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z370 16),(R u81 Z4218 81),(R Z7600 u85 85),(R u16 Z370 16)⟩,⟨Z1381,Z4977,Z1381,Z1381⟩,⟨(R u43 Z2223 43),(R Z5461 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3197,(R Z6190 u89 89),Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),(R u81 Z4498 81),(R Z7732 u89 89),(R Z772 u80 80)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5051,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5587 u93 93),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,Z6855,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u88 88),(R Z4773 u93 93),(R (R (R Z1038 u82 82) u83 83) u88 88),(R (R (R Z1038 u82 82) u83 83) u88 88)⟩,⟨(R u43 Z1789 43),(R Z5261 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z5699 u112 112),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3617,(R (R Z7228 u88 88) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3882,(R (R (R Z7501 u83 83) u88 88) u89 89),Z165⟩,⟨Z1221,Z4902,Z1221,Z1221⟩,⟨Z2063,Z5379,Z2063,Z2063⟩,⟨(R Z2998 u114 114),(R Z5807 u112 112),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u14 Z466 14),(R u81 Z4278 81),(R (R Z7637 u88 88) u89 89),(R u14 Z466 14)⟩,⟨Z1419,Z4993,Z1419,Z1419⟩,⟨(R u43 Z2244 43),Z5503,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3241,(R Z6422 u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R u81 Z4570 81) u112 112),Z7775,(R u16 (R u14 Z789 14) 16)⟩,⟨Z1589,Z5206,Z1589,Z1589⟩,⟨(R u49 Z2529 49),Z5615,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z6963 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1103,(R Z4794 u112 112),Z1103,Z1103⟩,⟨Z1882,Z5278,Z1882,Z1882⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z5718 u93 93),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3674,Z7259,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),(R u81 Z4018 81),(R (R Z7530 u83 83) u92 92),(R u14 Z261 14)⟩,⟨Z1310,Z4935,Z1310,Z1310⟩,⟨Z2094,(R Z5410 u112 112),Z2094,Z2094⟩,⟨Z3073,Z5841,Z3073,Z3073⟩⟩,⟨⟨(R u43 Z532 43),(R u81 Z4354 81),(R Z7655 u88 88),(R u43 Z532 43)⟩,⟨Z1471,Z5012,Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R Z5535 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3271,(R Z6565 u92 92),Z3271,Z3271⟩⟩,⟨⟨Z953,(R (R u81 Z4694 81) u112 112),Z953,Z953⟩,⟨(R Z1624 u93 93),Z5228,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2651,Z5648,Z2651,Z2651⟩,⟨Z3525,Z7030,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z4822,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨Z1953,Z5297,Z1953,Z1953⟩,⟨Z2860,(R Z5751 u93 93),Z2860,Z2860⟩,⟨Z3721,(R (R Z7414 u82 82) u85 85),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z334,(R (R u81 Z4078 81) u93 93),(R (R Z7574 u85 85) u88 88),Z334⟩,⟨Z1327,(R Z4961 u112 112),Z1327,Z1327⟩,⟨Z2202,Z5437,Z2202,Z2202⟩,⟨(R u45 Z3113 45),(R Z5863 u112 112),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z615 u92 92),(R u81 Z4414 81),(R (R Z7691 u89 89) u92 92),(R Z615 u92 92)⟩,⟨Z1528,Z5032,Z1528,Z1528⟩,⟨(R u109 Z2328 109),Z5570,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R Z6798 u83 83),Z3294,Z3294⟩⟩,⟨⟨Z999,Z4739,Z999,Z999⟩,⟨(R (R Z1674 u80 80) u92 92),Z5245,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2734,Z5668,Z2734,Z2734⟩,⟨Z3575,(R (R Z7191 u82 82) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z1163,Z4848,Z1163,Z1163⟩,⟨Z1993,Z5324,Z1993,Z1993⟩,⟨(R Z2888 u88 88),Z5768,(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3773,(R (R (R Z7434 u82 82) u89 89) u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7464 u82 82),(R u1 Z42 1)⟩,⟨Z1209,Z4879,Z1209,Z1209⟩,⟨Z2047,Z5362,Z2047,Z2047⟩,⟨Z2965,Z5788,Z2965,Z2965⟩⟩,⟨⟨Z383,(R (R u81 Z4234 81) u112 112),(R Z7604 u85 85),Z383⟩,⟨Z1385,Z4981,Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z5478,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3206,(R (R Z6304 u82 82) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z776,(R (R u81 Z4522 81) u93 93),(R Z7738 u92 92),Z776⟩,⟨Z1574,Z5055,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5597,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3405,(R (R Z6935 u82 82) u89 89),Z3405,Z3405⟩⟩,⟨⟨Z1044,Z4777,Z1044,Z1044⟩,⟨Z1837,(R Z5265 u93 93),Z1837,Z1837⟩,⟨Z2794,Z5705,Z2794,Z2794⟩,⟨Z3633,(R Z7237 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z187,Z3886,(R (R Z7506 u83 83) u88 88),Z187⟩,⟨Z1226,Z4923,Z1226,Z1226⟩,⟨Z2067,Z5384,Z2067,Z2067⟩,⟨(R u43 Z3016 43),Z5811,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u14 Z476 14),(R u81 Z4298 81),(R (R Z7642 u88 88) u89 89),(R u14 Z476 14)⟩,⟨Z1423,Z4999,Z1423,Z1423⟩,⟨(R u43 Z2248 43),Z5509,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3258,(R Z6438 u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R u81 Z4586 81),Z7785,(R u16 (R u14 Z793 14) 16)⟩,⟨Z1603,Z5210,Z1603,Z1603⟩,⟨(R u49 Z2588 49),Z5621,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,(R (R Z6972 u88 88) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z1107,Z4798,Z1107,Z1107⟩,⟨Z1887,Z5282,Z1887,Z1887⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z5727 u93 93) u112 112),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3682,Z7277,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z289,(R Z4031 u112 112),(R Z7536 u83 83),Z289⟩,⟨Z1314,(R Z4941 u93 93),Z1314,Z1314⟩,⟨(R Z2101 u112 112),Z5414,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3077,(R Z5845 u112 112),Z3077,Z3077⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u81 Z4370 81),(R Z7659 u88 88),(R (R Z559 u67 67) u73 73)⟩,⟨Z1488,(R Z5016 u112 112),Z1488,Z1488⟩,⟨(R u109 Z2313 109),Z5543,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3275,Z6669,Z3275,Z3275⟩⟩,⟨⟨(R Z959 u17 17),(R (R u81 Z4702 81) u112 112),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u16 Z1633 16),Z5232,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2674,Z5652,Z2674,Z2674⟩,⟨Z3536,(R (R Z7085 u83 83) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z1148,(R Z4833 u112 112),Z1148,Z1148⟩,⟨Z1962,Z5301,Z1962,Z1962⟩,⟨Z2865,Z5755,Z2865,Z2865⟩,⟨Z3737,(R (R Z7419 u82 82) u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R u81 Z4102 81) u112 112),(R (R Z7579 u85 85) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1352,Z4965,Z1352,Z1352⟩,⟨Z2206,Z5442,Z2206,Z2206⟩,⟨(R u45 Z3125 45),(R Z5867 u112 112),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R u81 Z4430 81),(R (R Z7696 u89 89) u92 92),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1533 14),(R Z5037 u112 112),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5575,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3301,(R Z6809 u85 85),Z3301,Z3301⟩⟩,⟨⟨Z1003,Z4743,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5249,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2748,Z5672,Z2748,Z2748⟩,⟨Z3582,(R Z7198 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z1169,(R Z4856 u93 93),Z1169,Z1169⟩,⟨Z1999,Z5333,Z1999,Z1999⟩,⟨(R Z2892 u88 88),Z5772,(R Z2892 u88 88),(R Z2892 u88 88)⟩,⟨Z3800,(R (R Z7442 u82 82) u89 89),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R Z7484 u82 82),(R u1 Z100 1)⟩,⟨Z1213,(R Z4894 u112 112),Z1213,Z1213⟩,⟨Z2051,(R Z5369 u93 93),Z2051,Z2051⟩,⟨Z2984,Z5796,Z2984,Z2984⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R u81 Z4246 81),(R Z7619 u85 85),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1409 u89 89) u92 92),Z4985,(R (R Z1409 u89 89) u92 92),(R (R Z1409 u89 89) u92 92)⟩,⟨(R u107 Z2233 107),Z5490,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3210,(R Z6366 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R u81 Z4538 81) u93 93),(R Z7744 u92 92),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1581,Z5196,Z1581,Z1581⟩,⟨(R u49 Z2490 49),(R Z5606 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,(R Z6942 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z1095,Z4782,Z1095,Z1095⟩,⟨Z1856,Z5269,Z1856,Z1856⟩,⟨Z2801,(R Z5709 u93 93),Z2801,Z2801⟩,⟨Z3653,(R Z7242 u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u81 Z3982 81),(R (R Z7513 u83 83) u89 89),(R Z192 u67 67)⟩,⟨Z1266,Z4927,Z1266,Z1266⟩,⟨Z2078,(R Z5392 u112 112),Z2078,Z2078⟩,⟨(R u107 Z3044 107),(R Z5828 u112 112),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R u81 Z4314 81),(R (R Z7647 u88 88) u92 92),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1427,(R Z5003 u93 93),Z1427,Z1427⟩,⟨(R u43 Z2252 43),(R Z5516 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3263,(R (R Z6451 u88 88) u89 89),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z797 16),(R (R u81 Z4630 81) u112 112),Z7796,(R u16 Z797 16)⟩,⟨Z1607,(R Z5217 u112 112),Z1607,Z1607⟩,⟨Z2633,(R Z5638 u112 112),Z2633,Z2633⟩,⟨Z3500,(R Z6981 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1111,(R Z4808 u112 112),Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z5288,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2848,(R (R Z5743 u93 93) u112 112),Z2848,Z2848⟩,⟨Z3708,(R (R (R Z7401 u82 82) u83 83) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R u81 Z4046 81),(R Z7556 u83 83),(R (R Z297 u69 69) u78 78)⟩,⟨Z1318,Z4952,Z1318,Z1318⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5420 u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3092,(R Z5855 u112 112),Z3092,Z3092⟩⟩,⟨⟨Z579,(R u81 Z4386 81),(R Z7668 u88 88),Z579⟩,⟨Z1519,Z5020,Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z5547,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3279,(R (R Z6781 u82 82) u88 88),Z3279,Z3279⟩⟩,⟨⟨Z991,(R u81 Z4718 81),Z991,Z991⟩,⟨(R u16 Z1641 16),(R Z5236 u93 93),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z5660 u93 93),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3547,(R Z7106 u85 85),Z3547,Z3547⟩⟩,⟨⟨Z1152,(R Z4838 u93 93),Z1152,Z1152⟩,⟨Z1979,(R Z5305 u112 112),Z1979,Z1979⟩,⟨Z2869,Z5759,Z2869,Z2869⟩,⟨Z3758,(R (R (R Z7424 u82 82) u88 88) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u81 Z4118 81),(R (R Z7588 u85 85) u92 92),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u92 92),Z4969,(R (R (R Z1357 u82 82) u89 89) u92 92),(R (R (R Z1357 u82 82) u89 89) u92 92)⟩,⟨(R u43 Z2213 43),(R Z5449 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3179,Z5871,Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R u81 Z4454 81),(R Z7703 u89 89),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u14 Z1538 14),Z5041,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 Z2337 45),(R Z5579 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3311 u112 112),(R Z6821 u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1007,Z4748,Z1007,Z1007⟩,⟨Z1754,(R Z5253 u112 112),Z1754,Z1754⟩,⟨Z2756,(R Z5682 u112 112),Z2756,Z2756⟩,⟨Z3593,(R (R Z7215 u85 85) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z1194,Z4860,Z1194,Z1194⟩,⟨Z2017,Z5339,Z2017,Z2017⟩,⟨Z2947,Z5776,Z2947,Z2947⟩,⟨Z3826,(R (R Z7447 u82 82) u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3878,(R (R (R Z7491 u83 83) u85 85) u92 92),Z160⟩,⟨Z1217,Z4898,Z1217,Z1217⟩,⟨Z2057,Z5374,Z2057,Z2057⟩,⟨(R (R Z2993 u114 114) u121 121),Z5803,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u1 Z423 1),(R u81 Z4262 81),(R Z7632 u85 85),(R u1 Z423 1)⟩,⟨Z1415,Z4989,Z1415,Z1415⟩,⟨(R u107 Z2240 107),(R Z5499 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3235,(R (R Z6410 u85 85) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z785 16),(R u81 Z4554 81),(R Z7765 u92 92),(R u16 Z785 16)⟩,⟨Z1585,Z5200,Z1585,Z1585⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5610,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3456,(R (R Z6959 u85 85) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1099,Z4787,Z1099,Z1099⟩,⟨Z1863,Z5274,Z1863,Z1863⟩,⟨Z2821,(R Z5713 u93 93),Z2821,Z2821⟩,⟨Z3665,(R Z7251 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u81 Z3998 81),(R (R Z7525 u83 83) u92 92),(R u1 Z213 1)⟩,⟨(R Z1279 u17 17),Z4931,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2085,Z5406,Z2085,Z2085⟩,⟨Z3063,Z5834,Z3063,Z3063⟩⟩,⟨⟨Z512,(R u81 Z4330 81),(R (R Z7651 u88 88) u92 92),Z512⟩,⟨Z1433,(R Z5008 u93 93),Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z5525,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3267,(R Z6461 u88 88),Z3267,Z3267⟩⟩,⟨⟨(R Z906 u17 17),(R u81 Z4678 81),Z7816,(R Z906 u17 17)⟩,⟨Z1618,Z5222,Z1618,Z1618⟩,⟨Z2646,(R Z5644 u112 112),Z2646,Z2646⟩,⟨Z3512,(R Z6997 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z1115,Z4814,Z1115,Z1115⟩,⟨Z1944,Z5292,Z1944,Z1944⟩,⟨Z2856,(R Z5747 u93 93),Z2856,Z2856⟩,⟨Z3715,(R (R Z7410 u82 82) u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z314,(R u81 Z4062 81),(R (R Z7569 u85 85) u88 88),Z314⟩,⟨Z1323,Z4957,Z1323,Z1323⟩,⟨Z2176,Z5428,Z2176,Z2176⟩,⟨(R Z3103 u92 92),Z5859,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,(R (R u81 Z4402 81) u112 112),(R Z7683 u88 88),Z606⟩,⟨Z1524,Z5027,Z1524,Z1524⟩,⟨(R u109 Z2324 109),(R Z5554 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3283,(R (R Z6793 u83 83) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z995,Z4734,Z995,Z995⟩,⟨Z1647,Z5241,Z1647,Z1647⟩,⟨(R u49 Z2693 49),Z5664,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3566,(R Z7128 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z1158,Z4842,Z1158,Z1158⟩,⟨Z1989,Z5309,Z1989,Z1989⟩,⟨Z2877,Z5764,Z2877,Z2877⟩,⟨Z3762,(R (R Z7429 u82 82) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u16 Z364 16),(R u81 Z4202 81),(R (R Z7593 u85 85) u92 92),(R u16 Z364 16)⟩,⟨Z1362,Z4973,Z1362,Z1362⟩,⟨(R u43 Z2218 43),(R Z5455 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3183,(R Z6050 u85 85),Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R u81 Z4470 81) u93 93),(R Z7717 u89 89),Z724⟩,⟨Z1560,(R Z5047 u112 112),Z1560,Z1560⟩,⟨(R u109 Z2361 109),Z5583,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3321,(R Z6843 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z1011,Z4769,Z1011,Z1011⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),Z5257,(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨Z2776,Z5695,Z2776,Z2776⟩,⟨Z3613,(R Z7221 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z4866,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2022,(R Z5347 u112 112),Z2022,Z2022⟩,⟨Z2956,(R Z5780 u112 112),Z2956,Z2956⟩,⟨Z3833,(R (R Z7452 u82 82) u92 92),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35435 ok35435)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s20737 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080987067146436704) (lf 286725) (lf 286725)) (node (lf 32438613270563) (lf 666609718516678668) (lf 32438613270563) (lf 32438613270563)) (node (lf 103367511405016791359471638) (lf 7969903263730184568880) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309867)) (node (node (lf 112711552868493) (lf 1008908583192756282) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 6494019600652427411464) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 3457393)) (node (node (lf 117110136283269) (lf 123157516910664) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747289283) (lf 7453160227091591118868) (lf 117111747289283) (lf 117111747289283)) (lf 7315742821) (lf 1008898685977493532)) (node (node (lf 794657) (lf 1026938369496236104) (lf 794657) (lf 794657)) (node (lf 5436465227) (lf 7453340374375221149722) (lf 5436465227) (lf 5436465227)) (lf 8523800679) (lf 98967590600748))) (node (node (node (lf 1597603) (lf 8855274919476792344620) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 882809988421550142) (lf 24741897609229) (lf 24741897609229)) (lf 5973401685) (lf 3227975)) (node (node (lf 1695883) (lf 963882482523619404) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 7674755336560062316552) (lf 34638576050203) (lf 34638576050203)) (lf 13134604253569890156580) (lf 3506557)) (node (node (lf 188425) (lf 1053967669344944228) (lf 188425) (lf 188425)) (node (lf 98531217821735768159698950) (lf 6494019607249497178132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324303) (lf 1026919681556774940)) (node (node (lf 15235080355) (lf 1080992560946430024) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 7231979448788838760480) (lf 1712209) (lf 1712209)) (lf 1007723) (lf 112162267005004))) (node (node (node (lf 11074183301) (lf 8265096202707324796972) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 5534689829625983565832) (lf 4228243495) (lf 4228243495)) (lf 1558312547386998810) (lf 3359063)) (node (node (lf 3288604689) (lf 1035945574119817302) (lf 3288604689) (lf 3288604689)) (node (lf 140200551833775) (lf 6051207673089068548108) (lf 140200551833775) (lf 140200551833775)) (lf 16040911047) (lf 12080185351)) (node (node (lf 120409073868947) (lf 9371864826031473524794) (lf 120409073868947) (lf 120409073868947)) (node (lf 12101460469257547055112) (lf 7010483406417541988374) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8855513644349823500462) (lf 954848888547246108)) (node (node (lf 8412526040113757855906) (lf 8855491109851092566092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839167571) (lf 7453232293481722200100) (lf 5839167571) (lf 5839167571)) (lf 3482023) (lf 126456052383846))) (node (node (node (lf 756683911430455428) (lf 8634112148975479734316) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703057) (lf 8781325793804024987656) (lf 7583703057) (lf 7583703057)) (lf 1144037465285902494) (lf 3391845)) (node (node (lf 10134659219) (lf 1144039661758300260) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 7453205258689818394636) (lf 14161584323) (lf 14161584323)) (lf 131956832239784) (lf 131953610252400)) (node (node (lf 720662262378037388) (lf 954875276826345544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 7305793441184017317910) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974899) (lf 8855392004271011168284)) (node (node (lf 6715398561535624495238) (lf 8855446079352376918102) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308436063486623812) (lf 7231979454286396899370) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195163) (lf 139649252048968)))) (node (node (node (node (lf 1106053) (lf 981883686356729900) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 936830094608564244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311441748119) (lf 7969876249829001691198) (lf 119311441748119) (lf 119311441748119)) (lf 3359035)) (node (node (lf 7527046286980976582794) (lf 1144016572014116922) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 7453277314084833198088) (lf 99517816152213) (lf 99517816152213)) (lf 15369789635) (lf 3424627)) (node (node (lf 954862087049461892) (lf 139650191573064) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 7305604288900155785236) (lf 117111747289221) (lf 117111747289221)) (lf 7584194637) (lf 7527046286976412385308)) (node (node (lf 1008894837821505680) (lf 1053962166686400584) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731147) (lf 6493992592248802672672) (lf 7449731147) (lf 7449731147)) (lf 2023655) (lf 918828893258481708))) (node (node (node (lf 2483101701) (lf 963864884029227052) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 891820486613844036) (lf 11611234445) (lf 11611234445)) (lf 53332287332425) (lf 3457353)) (node (node (lf 1433759) (lf 1144026467618766924) (lf 1433759) (lf 1433759)) (node (lf 12819325099) (lf 5903624713299868942348) (lf 12819325099) (lf 12819325099)) (lf 15369789605) (lf 3408255)) (node (node (lf 729109) (lf 918836583665827898) (lf 729109) (lf 729109)) (node (lf 1035945575395639430) (lf 7453277320681902964756) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192090855) (lf 837769596718497820)) (node (node (lf 1351717) (lf 8412670172889455689804) (lf 1351717) (lf 1351717)) (node (lf 62128917192777) (lf 7969849211738563002400) (lf 62128917192777) (lf 62128917192777)) (lf 2089087) (lf 123157383282784))) (node (node (node (lf 319495) (lf 8855392013067104190508) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 7231790284410349322248) (lf 11879702695) (lf 11879702695)) (lf 17114603739) (lf 3391835)) (node (node (lf 10805715085) (lf 1008926175378800730) (lf 10805715085) (lf 10805715085)) (node (lf 1144019321196298398) (lf 7453160222693544607756) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 131407143526599) (lf 117659824873558)) (node (node (lf 1286173) (lf 9371900854828492554298) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 7674566193072293806102) (lf 58829979639883) (lf 58829979639883)) (lf 1974385) (lf 1026906483658915868)) (node (node (lf 8412526040113757855876) (lf 8412724220483030745172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430150867) (lf 7453277329477995986980) (lf 14430150867) (lf 14430150867)) (lf 3326217) (lf 954865386858905658))) (node (node (node (lf 221195) (lf 116560447832148) (lf 221195) (lf 221195)) (node (lf 797232803100295312) (lf 6493974564656153624584) (lf 797232803100295312) (lf 797232803100295312)) (lf 1843297) (lf 3359079)) (node (node (lf 10403111059) (lf 1080992565509881962) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 7453232280287582666764) (lf 15235342531) (lf 15235342531)) (lf 109412288176133265261609034) (lf 112155286896647)) (node (node (lf 12819112095) (lf 1035940071326974024) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 7969885235038023893014) (lf 44535388921869) (lf 44535388921869)) (lf 679987) (lf 8855419025868775440412)) (node (node (lf 97318121824421) (lf 8412724223781565628506) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311307530437) (lf 8781541985277836836906) (lf 119311307530437) (lf 119311307530437)) (lf 3490077) (lf 981901278274338900)))) (node (node (node (node (lf 1597573) (lf 837769597792239660) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 855771897982861344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441649815) (lf 7969903271426765963326) (lf 119311441649815) (lf 119311441649815)) (lf 3277119)) (node (node (lf 81605370723245044590002182) (lf 119858847760456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 7453340364479616499720) (lf 105015642742935) (lf 105015642742935)) (lf 15504007331) (lf 3449251)) (node (node (lf 118209782145171) (lf 1026937275487649876) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284410613892) (lf 7010483405318030360596) (lf 954875284410613892) (lf 954875284410613892)) (lf 7315497005) (lf 8855211860285916020764)) (node (node (lf 2885984291) (lf 1080987063388209224) (lf 2885984291) (lf 2885984291)) (node (lf 1712335) (lf 7453232291282698944544) (lf 1712335) (lf 1712335)) (lf 17114783959) (lf 1008900885806055468))) (node (node (node (lf 2483200005) (lf 1035922479140896812) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 5682227753418909384712) (lf 1433647) (lf 1433647)) (lf 123709622509781) (lf 3457357)) (node (node (lf 1187857) (lf 1026937275353432148) (lf 1187857) (lf 1187857)) (node (lf 1532061) (lf 6493920523659648335884) (lf 1532061) (lf 1532061)) (lf 65428391780423) (lf 98966516621340)) (node (node (lf 1269787) (lf 1026922976333332538) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 7305793440084505690132) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735783) (lf 1026920781068402716)) (node (node (lf 125905692565667) (lf 8265123241897275113548) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085556881) (lf 8781532972581023940640) (lf 123709085556881) (lf 123709085556881)) (lf 17114783983) (lf 131953476305008))) (node (node (node (lf 1368199) (lf 8265123224305089069100) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 5903633718300100444168) (lf 12819226795) (lf 12819226795)) (lf 14698602703) (lf 3375457)) (node (node (lf 11879456905) (lf 1026943872423198816) (lf 11879456905) (lf 11879456905)) (node (lf 516129) (lf 7231817308207136849932) (lf 516129) (lf 516129)) (lf 1892581) (lf 126455917895782)) (node (node (lf 18143888187405) (lf 8634058113476532584506) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 7453232285785140805654) (lf 120410282221763) (lf 120410282221763)) (lf 13577312605488510795824) (lf 7822338307344378200092)) (node (node (lf 1324114368627269638) (lf 8855464092651374805076) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14698602707) (lf 7453250308979743342630) (lf 14698602707) (lf 14698602707)) (lf 3293453) (lf 112161460944968))) (node (node (node (lf 1269899) (lf 126456052482150) (lf 1269899) (lf 1269899)) (node (lf 1080961228892078224) (lf 7453205256490795139080) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1585320401054597152) (lf 3359083)) (node (node (lf 7748434236364146507923) (lf 963872587053187130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 7453277316283856453644) (lf 1613893) (lf 1613893)) (lf 131407411962027) (lf 116553870278667)) (node (node (lf 1302683) (lf 981901273039798344) (lf 1302683) (lf 1302683)) (node (lf 12249124497688531337228) (lf 7231844337501482516506) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023603) (lf 8855446047466539712540)) (node (node (lf 11342766217) (lf 9371972933313251541088) (lf 11342766217) (lf 11342766217)) (node (lf 118761551708356) (lf 7305766433879904206896) (lf 118761551708356) (lf 118761551708356)) (lf 3211559) (lf 1080980470076670036)))) (node (node (node (node (lf 1335435) (lf 7527109346167288709164) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 936836691275677728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16577650839) (lf 3506497)) (node (node (lf 1433745) (lf 128654940913736) (lf 1433745) (lf 1433745)) (node (lf 1107989974220161190) (lf 7305793433487435923464) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1876069) (lf 3391869)) (node (node (lf 963870386419851398) (lf 1026943872557416544) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1026937276964839556) (lf 7674566191972782178324) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129856929871) (lf 918833290499686428)) (node (node (lf 12013838499) (lf 1144039658134208584) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 7010555469509138186272) (lf 16040714443) (lf 16040714443)) (lf 16577650871) (lf 1080958479844114476))) (node (node (node (lf 13221568645) (lf 8043699245025388494892) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 6493884492663606050824) (lf 7449485359) (lf 7449485359)) (lf 123159866687700) (lf 3391829)) (node (node (lf 5435957261) (lf 1144030865665278036) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 7453151215494289850380) (lf 1564735) (lf 1564735)) (lf 16040911075) (lf 12215189639)) (node (node (lf 85231410240267290920763402) (lf 1144016568389795898) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933703852101) (lf 8781541973183208931348) (lf 48933703852101) (lf 48933703852101)) (lf 140203773485263) (lf 8043618171436002656284)) (node (node (lf 125906229469349) (lf 8634103159368411021388) (lf 125906229469349) (lf 125906229469349)) (node (lf 1080978823360118928) (lf 7674755349754201849888) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075) (lf 116560447733844))) (node (node (node (lf 9740205138888510980100) (lf 8486511174787770613804) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 7305586267904576503816) (lf 16040583343) (lf 16040583343)) (lf 17114521807) (lf 3490145)) (node (node (lf 14027202705) (lf 1144037462735044704) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 6493974566855176880140) (lf 4765294659) (lf 4765294659)) (lf 1974501) (lf 117659959091286)) (node (node (lf 10537361557) (lf 8855464078357723643962) (lf 10537361557) (lf 10537361557)) (node (lf 129207314768067) (lf 7453277321781414592534) (lf 129207314768067) (lf 129207314768067)) (lf 16174948529) (lf 8855355975473992138780)) (node (node (lf 100617059377319) (lf 9371981933915436531796) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698569875) (lf 7674755353052736733222) (lf 14698569875) (lf 14698569875)) (lf 3260687) (lf 123156577386568))) (node (node (node (lf 42334217805837) (lf 102266661568570) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 6272631650169745866760) (lf 12148170915) (lf 12148170915)) (lf 123709622460577) (lf 3309935)) (node (node (lf 117108525670547) (lf 1053944579600760890) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042054213) (lf 7674755338759085572108) (lf 55531042054213) (lf 55531042054213)) (lf 130857655943338) (lf 98967322066972)) (node (node (lf 1318945) (lf 1053958868151468104) (lf 1318945) (lf 1318945)) (node (lf 114362968260748) (lf 7453223280784909303834) (lf 114362968260748) (lf 114362968260748)) (lf 135255098540210) (lf 9371972895929856196636)) (node (node (lf 11879653513) (lf 8855491123045232099428) (lf 11879653513) (lf 11879653513)) (node (lf 1761367) (lf 7453367408067613327408) (lf 1761367) (lf 1761367)) (lf 3162411) (lf 1035945573314510934))))) (node (node (node (node (node (lf 548869) (lf 1144037461929738336) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 855760903269236748) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104419557713690646) (lf 8781587024572645507120) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3457325)) (node (node (lf 112711552835717) (lf 1026922981702271034) (lf 112711552835717) (lf 112711552835717)) (node (lf 6863008549520194945170) (lf 7453250292487068925960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7181492323) (lf 3482023)) (node (node (lf 810733704834072708) (lf 125356540198984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907840311491) (lf 7674521155976508391444) (lf 125907840311491) (lf 125907840311491)) (lf 7315742797) (lf 1026913084487008284)) (node (node (lf 88521290514576) (lf 1053959967663112264) (lf 88521290514576) (lf 88521290514576)) (node (lf 5436465223) (lf 8781541976481743814682) (lf 5436465223) (lf 5436465223)) (lf 8523800663) (lf 100067102228524))) (node (node (node (lf 7158066364012550996100) (lf 9371783753541599313964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 936853183950094398) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348809) (lf 3293511)) (node (node (lf 1302663) (lf 1008918478797406284) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 7969903241739952013320) (lf 32439015923739) (lf 32439015923739)) (lf 107598678076771388835266596) (lf 3539325)) (node (node (lf 729111) (lf 1080989267109216356) (lf 729111) (lf 729111)) (node (lf 118211393151171) (lf 7453250299084138692628) (lf 118211393151171) (lf 118211393151171)) (lf 110620845065368920025317422) (lf 1035926880811532316)) (node (node (lf 12013887651) (lf 1144042956669141064) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395977) (lf 7305766425083811184672) (lf 53331750395977) (lf 53331750395977)) (lf 1007707) (lf 116560313516116))) (node (node (node (lf 13221666949) (lf 8412670155297269645356) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 5682263782215928414216) (lf 7449468967) (lf 7449468967)) (lf 14698569931) (lf 3424599)) (node (node (lf 5436088337) (lf 1053959972629332054) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833759) (lf 6272568601973985820684) (lf 140200551833759) (lf 140200551833759)) (lf 16040911015) (lf 12080701512)) (node (node (lf 6862900449933387776138) (lf 8043735281518988918842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12101460473106039078920) (lf 7231844335302459260950) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 9372026984762365821102) (lf 963856087936204828)) (node (node (lf 8412490009117514285188) (lf 8265105231896812109908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107603027) (lf 7010528450110397169700) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 131953610522736))) (node (node (node (lf 92368171745412) (lf 8855491092258906521644) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124826914795126800) (lf 5903651732698609958920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1144037465285836958) (lf 3424613)) (node (node (lf 10403094675) (lf 1053968768722354278) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 7674566187574735667212) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 139650191646846)) (node (node (lf 2214846491) (lf 981896874993221704) (lf 2214846491) (lf 2214846491)) (node (lf 8634058124478159274122) (lf 7453367393773962166294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007715) (lf 9371900838335818137628)) (node (node (lf 8486285992611741450374) (lf 8486529212276024311894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308436063486623764) (lf 7453340383171314171946) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277083) (lf 954875282463555660)))) (node (node (node (node (lf 1138821) (lf 1026919682630516780) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 936831194120192022) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564384967) (lf 7674737351848366751806) (lf 14564384967) (lf 14564384967)) (lf 3391803)) (node (node (lf 7527046286980775231620) (lf 112162266251336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148056213) (lf 7674638242969750470664) (lf 12148056213) (lf 12148056213)) (lf 15369789603) (lf 3473779)) (node (node (lf 954862087519248516) (lf 954875283403079756) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125907840311429) (lf 7453178241490100633620) (lf 125907840311429) (lf 125907840311429)) (lf 7584194605) (lf 7822194192156302082076)) (node (node (lf 123156108132496) (lf 1080983764853276744) (lf 123156108132496) (lf 123156108132496)) (node (lf 7449731143) (lf 7305649331493499338784) (lf 7449731143) (lf 7449731143)) (lf 2023639) (lf 954857690277511212))) (node (node (node (lf 1409392645) (lf 981879282807144492) (lf 1409392645) (lf 1409392645)) (node (lf 11879686285) (lf 936856482484977732) (lf 11879686285) (lf 11879686285)) (lf 6510288981) (lf 3490121)) (node (node (lf 1695903) (lf 963886880570130516) (lf 1695903) (lf 1695903)) (node (lf 855786745484361882) (lf 6051198665889813790732) (lf 855786745484361882) (lf 855786745484361882)) (lf 125909316706469) (lf 3441023)) (node (node (lf 270345) (lf 954865381221662778) (lf 270345) (lf 270345)) (node (lf 1035945575865442438) (lf 7231979442191768993812) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203907735787) (lf 100066027700252)) (node (node (lf 1315075282931302404) (lf 8486457149184428113996) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 101553901283135817486237712) (lf 8781505950983259668512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1720444884832141422) (lf 125356406538340))) (node (node (node (lf 581639) (lf 9371900847131911159852) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 7305577260705321746440) (lf 12819243183) (lf 12819243183)) (lf 17114603735) (lf 3440987)) (node (node (lf 11879456909) (lf 1026940573888315482) (lf 11879456909) (lf 11879456909)) (node (lf 1144019321196232862) (lf 7674521151578461880332) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 127008828350631) (lf 123157383012448)) (node (node (lf 18143888236565) (lf 9371909862027747311674) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 7969714098252183502870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856716849) (lf 1035913683047874588)) (node (node (lf 1368103) (lf 8855446078252865290324) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 7231979450987862016036) (lf 14698586323) (lf 14698586323)) (lf 3178765) (lf 1008908582387449914))) (node (node (node (lf 352267) (lf 117659959459926) (lf 352267) (lf 352267)) (node (lf 1080961229026328744) (lf 7010483398720960593928) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 193520556769360) (lf 3408231)) (node (node (lf 12013723795) (lf 1144046258828066928) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 7010528436916257636364) (lf 14161633475) (lf 14161633475)) (lf 109412288176133265261609002) (lf 112155286896651)) (node (node (lf 1319071) (lf 1053954470104891464) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 7674755344256643710998) (lf 42336231399437) (lf 42336231399437)) (lf 111830139851395718072385586) (lf 8412724189696705167388)) (node (node (lf 11342766245) (lf 8855464095949909688410) (lf 11342766245) (lf 11342766245)) (node (lf 119311307530389) (lf 7674755355251759988778) (lf 119311307530389) (lf 119311307530389)) (lf 3522845) (lf 1008922876038611028)))) (node (node (node (node (lf 1204359) (lf 100067101442092) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 855771898385514528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415255) (lf 7969930293024530235454) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 1187979) (lf 123157382692936) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 7674701293364533772296) (lf 135802505322647) (lf 135802505322647)) (lf 15772442819) (lf 3187075)) (node (node (lf 819742003734659206) (lf 1144030865799495764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026932878448541828) (lf 7231844334202947633172) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999) (lf 100067639001116)) (node (node (lf 2886000675) (lf 1035953265466703944) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 7010528447911373914144) (lf 16040730831) (lf 16040730831)) (lf 17114783927) (lf 1026915284315570220))) (node (node (node (lf 9463472261) (lf 1053936877918814252) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 5903588682303826657288) (lf 3288719403) (lf 3288719403)) (lf 14564384981) (lf 3490125)) (node (node (lf 1140957193) (lf 1035944474608189524) (lf 1140957193) (lf 1140957193)) (node (lf 1482925) (lf 7010429357724455305228) (lf 1482925) (lf 1482925)) (lf 61029808136231) (lf 85771235688476)) (node (node (lf 50031738724379) (lf 1035930175722291258) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 7453367392674450538516) (lf 40136939708425) (lf 40136939708425)) (lf 140203907735759) (lf 1080963976596946972)) (node (node (lf 125906229436579) (lf 8412697194487219961932) (lf 125906229436579) (lf 125906229436579)) (node (lf 132505178579089) (lf 7453376406470775062560) (lf 132505178579089) (lf 132505178579089)) (lf 140204310388927) (lf 139650057699454))) (node (node (node (lf 1630343) (lf 8412697176895033917484) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 6051207670890045292552) (lf 16040452267) (lf 16040452267)) (lf 17114554583) (lf 3408225)) (node (node (lf 14026940553) (lf 1035951071677956192) (lf 14026940553) (lf 14026940553)) (node (lf 4228259873) (lf 7305604284502109274124) (lf 4228259873) (lf 4228259873)) (lf 1974503) (lf 131953476034672)) (node (node (lf 1279039888305635348) (lf 8855419042361449857082) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129206375243971) (lf 6494019608349008805910) (lf 129206375243971) (lf 129206375243971)) (lf 1657386792527724592) (lf 8265060165114212745244)) (node (node (lf 10847144907794593103878) (lf 9371972926716181774420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134467) (lf 7453277330577507614758) (lf 14430134467) (lf 14430134467)) (lf 3326221) (lf 116559507521608))) (node (node (node (lf 1400971) (lf 128655075737706) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 7674566185375712411656) (lf 1466419) (lf 1466419)) (lf 15101272273) (lf 3457387)) (node (node (lf 1220629) (lf 981886985562701882) (lf 1220629) (lf 1220629)) (node (lf 55531042021443) (lf 7231979437793722482700) (lf 55531042021443) (lf 55531042021443)) (lf 131407411765419) (lf 119856096297032)) (node (node (lf 12819095703) (lf 1008922871206674504) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 7305631313796454940698) (lf 114912724082885) (lf 114912724082885)) (lf 1859795) (lf 9371954881531346681884)) (node (node (lf 97318121808009) (lf 8634112177562782056544) (lf 97318121808009) (lf 97318121808009)) (node (lf 118761551708308) (lf 7453340386469849055280) (lf 118761551708308) (lf 118761551708308)) (lf 3227943) (lf 1144030864859971668)))) (node (node (node (node (lf 1597579) (lf 7822257251347178405932) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 936836691678330912) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3522881)) (node (node (lf 1695889) (lf 131953475846216) (lf 1695889) (lf 1695889)) (node (lf 1107989974220161174) (lf 7453367386077380771848) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 55531981545509) (lf 3416479)) (node (node (lf 2214780949) (lf 1053965470321688672) (lf 2214780949) (lf 2214780949)) (node (lf 56630687899719) (lf 6493992585651732906004) (lf 56630687899719) (lf 56630687899719)) (lf 69826572574823) (lf 954862087518715932)) (node (node (lf 15235063971) (lf 1053968763756265544) (lf 15235063971) (lf 15235063971)) (node (lf 1695943) (lf 7231916398394055458848) (lf 1695943) (lf 1695943)) (lf 2023641) (lf 12215287976))) (node (node (node (lf 10000375941) (lf 8412634126500250615852) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 7231754255613330292744) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 3424597)) (node (node (lf 2214731785) (lf 981902378591273046) (lf 2214731785) (lf 2214731785)) (node (lf 8523341883) (lf 7674512144379207122956) (lf 8523341883) (lf 8523341883)) (lf 15504007367) (lf 125355600994404)) (node (node (lf 85232590957989897410068490) (lf 8043699252721969889338) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120437257) (lf 7674755343157132083220) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485231) (lf 8264979100320919928860)) (node (node (lf 125905692565637) (lf 8855464088253328293964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1080987069898670224) (lf 7969903254934091546656) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195139) (lf 117659959361622))) (node (node (node (lf 92918464454789) (lf 8855446056262632734764) (lf 92918464454789) (lf 92918464454789)) (node (lf 8781505959783715651750) (lf 7453160220494521352200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114521759) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 1035953270701211748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5033746499) (lf 7010483400919983849484) (lf 5033746499) (lf 5033746499)) (lf 16175112361) (lf 123157517230176)) (node (node (lf 88521223348365) (lf 9371972912422530613306) (lf 88521223348365) (lf 88521223348365)) (node (lf 8043708269824413548682) (lf 7453340372176197894166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507124760752) (lf 7896161312436369653788)) (node (node (lf 127005875314855) (lf 8855491114249139077204) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043744303020015894674) (lf 7969903258232626429990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293455) (lf 125355600674888))) (node (node (node (lf 80999653353768227677749252) (lf 918836590645182522) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 6493992579054663139336) (lf 12148170899) (lf 12148170899)) (lf 123709555343520) (lf 3375473)) (node (node (lf 117110136283283) (lf 1144016572148334650) (lf 117110136283283) (lf 117110136283283)) (node (lf 55531042086981) (lf 7969903243938975268876) (lf 55531042086981) (lf 55531042086981)) (lf 129207784521898) (lf 100066833694748)) (node (node (lf 270365) (lf 1080980466318344264) (lf 270365) (lf 270365)) (node (lf 112713499443340) (lf 7453232287984164061210) (lf 112713499443340) (lf 112713499443340)) (lf 958565) (lf 8634112140179386712092)) (node (node (lf 792726454291169416) (lf 8855491124144743727206) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 7674728336952530599984) (lf 48934106488855) (lf 48934106488855)) (lf 3195179) (lf 1080983768611553370))))) (node (node (node (node (node (lf 548899) (lf 100067639132204) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 720657312494387220) (lf 58827831861283) (lf 58827831861283)) (node (lf 14564384979) (lf 7305793463174249873470) (lf 14564384979) (lf 14564384979)) (lf 3211569)) (node (node (lf 6346382602072256233604) (lf 1053944579466543162) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170917) (lf 7231916385199915925512) (lf 12148170917) (lf 12148170917)) (lf 15504023779) (lf 3506545)) (node (node (lf 954848892909928580) (lf 126456051843144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 7010456383720266088468) (lf 125908377182403) (lf 125908377182403)) (lf 7315742765) (lf 1080956280015552540)) (node (node (lf 1008894837821505680) (lf 1026940568519524424) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449747535) (lf 7674755346455666966554) (lf 7449747535) (lf 7449747535)) (lf 7986798679) (lf 837764099965665324))) (node (node (node (lf 872488965) (lf 918828887084433452) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292748) (lf 972881980969123902) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 6510288983) (lf 3408201)) (node (node (lf 1433735) (lf 1035940076561678412) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909034) (lf 5534689831825006821388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134604257418382180388) (lf 3359103)) (node (node (lf 270357) (lf 1144039661892517988) (lf 270357) (lf 270357)) (node (lf 963883583311200390) (lf 7674611227969055965204) (lf 963883583311200390) (lf 963883583311200390)) (lf 110621361578709332567638062) (lf 1053941279321047068)) (node (node (lf 15235113123) (lf 1144046255204073544) (lf 15235113123) (lf 15235113123)) (node (lf 62127843418185) (lf 7453340377673756033056) (lf 62127843418185) (lf 62127843418185)) (lf 1007675) (lf 117659825143894))) (node (node (node (lf 13221798021) (lf 8486457131592242069548) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 5903624711100845686792) (lf 7449600047) (lf 7449600047)) (lf 120410617757850) (lf 3490135)) (node (node (lf 5436219409) (lf 1080981570393604182) (lf 5436219409) (lf 5436219409)) (node (lf 860289795624386718) (lf 6493929530858903093260) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577781959) (lf 116560313245780)) (node (node (lf 8043618172539944263818) (lf 8412670162993851039802) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1663051) (lf 7305631311597431685142) (lf 1663051) (lf 1663051)) (lf 9372026984762097385646) (lf 981870486714122268)) (node (node (lf 8412526037914533249156) (lf 8412679184486756958292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107619411) (lf 7453250307880231714852) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 139650191917182))) (node (node (node (lf 92368641532038) (lf 102266796671034) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318524526761) (lf 7453178234893030866952) (lf 97318524526761) (lf 97318524526761)) (lf 1144037465017401502) (lf 3457381)) (node (node (lf 12013707411) (lf 1080990366486626406) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 7010501415318493364236) (lf 13624729795) (lf 13624729795)) (lf 59930564976683) (lf 102263910105146)) (node (node (lf 4228112411) (lf 1008918473160097864) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 7674728322658879438870) (lf 1679437) (lf 1679437)) (lf 1007699) (lf 8855401011470265925660)) (node (node (lf 8486322024707362447494) (lf 8855464093750886432854) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12544308434414017740820) (lf 8781505956480817807402) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391773) (lf 1026932876501614668)))) (node (node (node (node (lf 1204357) (lf 1053941280394788908) (lf 1204357) (lf 1204357)) (node (lf 129204361715875) (lf 792721503199559712) (lf 129204361715875) (lf 129204361715875)) (node (lf 14564384919) (lf 7969885257028256448574) (lf 14564384919) (lf 14564384919)) (lf 3440955)) (node (node (lf 253969) (lf 116560312827976) (lf 253969) (lf 253969)) (node (lf 99517749035156) (lf 7231979435594699227144) (lf 99517749035156) (lf 99517749035156)) (lf 15772475619) (lf 3506547)) (node (node (lf 1237015) (lf 1026932877441138764) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 7674539170375017906196) (lf 125908377182341) (lf 125908377182341)) (lf 7315693645) (lf 8264916049926136627228)) (node (node (lf 123156108116112) (lf 1026943867054456904) (lf 123156108116112) (lf 123156108116112)) (node (lf 14027448523) (lf 7453223284083444187168) (lf 14027448523) (lf 14027448523)) (lf 2023607) (lf 963864889532268588))) (node (node (node (lf 2483134469) (lf 1008900880974020652) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 936856482887630916) (lf 11611185293) (lf 11611185293)) (lf 5973385289) (lf 3195211)) (node (node (lf 1695919) (lf 981901279079645268) (lf 1695919) (lf 1695919)) (node (lf 1532085) (lf 6124985642184786214924) (lf 1532085) (lf 1532085)) (lf 125909249589412) (lf 3473791)) (node (node (lf 729121) (lf 981886979388538938) (lf 729121) (lf 729121)) (node (lf 8486466157489704943750) (lf 7453340371076686266388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090831) (lf 918834390011314204)) (node (node (lf 1315106069256880132) (lf 8634031101774372962380) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709085573325) (lf 7305793446681575456800) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544902529086) (lf 126455918166118))) (node (node (node (lf 1122439) (lf 8412679162496524402732) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 7453151213295266594824) (lf 16040468655) (lf 16040468655)) (lf 17114603727) (lf 3490139)) (node (node (lf 14026940557) (lf 1035947773143072858) (lf 14026940557) (lf 14026940557)) (node (lf 1144019320927797406) (lf 6272586616372495335436) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 135805726941383) (lf 125356406268004)) (node (node (lf 18143888236557) (lf 8412697184591615311930) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 6272631657866327261206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657386792662171728) (lf 1053928081825792028)) (node (node (lf 1324083581831888902) (lf 8486529211176512684116) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14295916739) (lf 7453340379872779288612) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 1080966176425508922))) (node (node (node (lf 614411) (lf 123157517598816) (lf 614411) (lf 614411)) (node (lf 1080961229026328720) (lf 7231844327605877866504) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 193520556769312) (lf 3424615)) (node (node (lf 14161207443) (lf 102266795786298) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 7453250294686092181516) (lf 15235375299) (lf 15235375299)) (lf 109412288167125515646877738) (lf 112159514787912)) (node (node (lf 10671579287) (lf 1080976068271767624) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 6493974574551758274586) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 8486511165991677591580)) (node (node (lf 97318121824393) (lf 9371972930014716657754) (lf 97318121824393) (lf 97318121824393)) (node (lf 117112149942421) (lf 7969903260431649685546) (lf 117112149942421) (lf 117112149942421)) (lf 3227941) (lf 1026937274548125780)))) (node (node (node (node (lf 1597575) (lf 1144014372453990444) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810634) (lf 891800695001890848) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430134471) (lf 8781623061066245931070) (lf 14430134471) (lf 14430134471)) (lf 3408193)) (node (node (lf 1187975) (lf 125356405981256) (lf 1187975) (lf 1187975)) (node (lf 135801968320663) (lf 7969849198544423469064) (lf 135801968320663) (lf 135801968320663)) (lf 15772442787) (lf 3219847)) (node (node (lf 963857191810515078) (lf 1026938374999277654) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026937276495052932) (lf 7305631310497920057364) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856929895) (lf 837768497206870044)) (node (node (lf 11208532131) (lf 1053967664244621384) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 7453250305681208459296) (lf 13893198023) (lf 13893198023)) (lf 16577781975) (lf 1035922483570327596))) (node (node (node (lf 10000343173) (lf 1080958476085690412) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 6051162634893771505672) (lf 3288719399) (lf 3288719399)) (lf 15101272279) (lf 3342673)) (node (node (lf 2214731789) (lf 1053958873117704276) (lf 2214731789) (lf 2214731789)) (node (lf 1482909) (lf 7231790286609372577804) (lf 1482909) (lf 1482909)) (lf 13208400242012121219142) (lf 12080971911)) (node (node (lf 50031738740763) (lf 1053944574500208698) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 7674728321559367811092) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735727) (lf 1144014371380248604)) (node (node (lf 95119098552453) (lf 8412724216084984234060) (lf 95119098552453) (lf 95119098552453)) (node (lf 132506252353681) (lf 7674737335355692335136) (lf 132506252353681) (lf 132506252353681)) (lf 17114718399) (lf 102266796572730))) (node (node (node (lf 1122313) (lf 8855419034664868462636) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7010438362724686807048) (lf 12819226791) (lf 12819226791)) (lf 14698602655) (lf 3440993)) (node (node (lf 11879587985) (lf 1053965470187470944) (lf 11879587985) (lf 11879587985)) (node (lf 401441) (lf 7453178237092054122508) (lf 401441) (lf 401441)) (lf 16175128745) (lf 12214919240)) (node (node (lf 1279039888305635340) (lf 9371927876426256826426) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 129207314784459) (lf 7453250300183650320406) (lf 129207314784459) (lf 129207314784459)) (lf 16175194321) (lf 8412634117704157593628)) (node (node (lf 96218610196643) (lf 8634112170965712289876) (lf 96218610196643) (lf 96218610196643)) (node (lf 14430134419) (lf 7453340380972290916390) (lf 14430134419) (lf 14430134419)) (lf 3211535) (lf 117659019165768))) (node (node (node (lf 1663115) (lf 131953610621040) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 7969714090555602108424) (lf 12282405043) (lf 12282405043)) (lf 15101272225) (lf 3162479)) (node (node (lf 5704491029) (lf 1026922981836488762) (lf 5704491029) (lf 5704491029)) (node (lf 46734412161093) (lf 7453340366678639755276) (lf 46734412161093) (lf 46734412161093)) (lf 130857656139978) (lf 128652189450312)) (node (node (lf 1302679) (lf 1026937269984591944) (lf 1302679) (lf 1302679)) (node (lf 114362968260804) (lf 7453205266386399789082) (lf 114362968260804) (lf 114362968260804)) (lf 1859763) (lf 8486529180390187106332)) (node (node (lf 11879653541) (lf 8855473106447699329120) (lf 11879653541) (lf 11879653541)) (node (lf 117112082825364) (lf 8781505959779352690736) (lf 117112082825364) (lf 117112082825364)) (lf 3260711) (lf 981902377785966678)))) (node (node (node (node (lf 1335443) (lf 8264979109117012951084) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 972865488294707232) (lf 26941055131685) (lf 26941055131685)) (lf 53332287348821) (lf 3547567)) (node (node (lf 1302667) (lf 139650057355336) (lf 1302667) (lf 1302667)) (node (lf 1107986125593821334) (lf 7674728314962298044424) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13134604257418382426180) (lf 3441021)) (node (node (lf 188437) (lf 1144037462869262432) (lf 188437) (lf 188437)) (node (lf 98531217785703672605851654) (lf 7453223277486374420500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856897071) (lf 981883685282988060)) (node (node (lf 11476983971) (lf 1080990361923141704) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 7453277327278972731424) (lf 16040714439) (lf 16040714439)) (lf 2015448) (lf 102266662355002))) (node (node (node (lf 11074117765) (lf 8633995055385167888428) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 7453115184498247565320) (lf 4228243499) (lf 4228243499)) (lf 1558312547387064394) (lf 3473749)) (node (node (lf 3288473609) (lf 1008923976355545174) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070832476190) (lf 7969660049559096819724) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15504007335) (lf 94567328710700)) (node (node (lf 120407060603027) (lf 8412634134196832010298) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166948361) (lf 7453178242589612261398) (lf 48933166948361) (lf 48933166948361)) (lf 9372026984762366017742) (lf 9371783744745506291740)) (node (node (lf 125906229436549) (lf 8634112166567665778764) (lf 125906229436549) (lf 125906229436549)) (node (lf 1080987069898653840) (lf 8781559994178788212768) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227907) (lf 123157517500512))) (node (node (node (lf 756683911430455428) (lf 8634103141776224976940) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703087) (lf 7674521149379438624776) (lf 7583703087) (lf 7583703087)) (lf 1144037465285902542) (lf 3539297)) (node (node (lf 1204243) (lf 1053967669210726500) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 7231844329804901122060) (lf 13356277955) (lf 13356277955)) (lf 1876137) (lf 125356540485732)) (node (node (lf 10805813397) (lf 8855491099955487916090) (lf 10805813397) (lf 10805813397)) (node (lf 8634004080183119200394) (lf 7969849206241004863510) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 958547) (lf 8412670146501176623132)) (node (node (lf 127005875298467) (lf 9371999948313946046548) (lf 127005875298467) (lf 127005875298467)) (node (lf 1744981) (lf 7010555475006696325162) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 126455112319048))) (node (node (node (lf 81000833945388945089052676) (lf 954865387664212026) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 7453223270889304653832) (lf 12550856883) (lf 12550856883)) (lf 1859683) (lf 3408241)) (node (node (lf 117108525670533) (lf 112162400469064) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505150469) (lf 5903633724897170210836) (lf 55530505150469) (lf 55530505150469)) (lf 1071985919098699946) (lf 92369446305820)) (node (node (lf 6509830173) (lf 1144030862041055304) (lf 6509830173) (lf 6509830173)) (node (lf 114362968211596) (lf 7453250302382673575962) (lf 114362968211596) (lf 114362968211596)) (lf 958549) (lf 8855473069064303984668)) (node (node (lf 1400875) (lf 9372026982006338224234) (lf 1400875) (lf 1400875)) (node (lf 12618104419557713788998) (lf 7674737344151785357360) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3244331) (lf 1144034163394855002))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98967589814316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 891794098334777364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 7674728344649111994430) (lf 119311441748167) (lf 119311441748167)) (lf 3309873)) (node (node (lf 7526974222789667537028) (lf 1080966177230815290) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170901) (lf 7305703361494888349704) (lf 12148170901) (lf 12148170901)) (lf 15772459235) (lf 3359091)) (node (node (lf 954862087519248530) (lf 131953610063944) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125908377247941) (lf 7231817312605183361044) (lf 125908377247941) (lf 125908377247941)) (lf 7584194661) (lf 774704902646890524)) (node (node (lf 123156108132508) (lf 1035947767908483144) (lf 123156108132508) (lf 123156108132508)) (node (lf 5302214727) (lf 7969903251635556663322) (lf 5302214727) (lf 5302214727)) (lf 2089207) (lf 94569274867756))) (node (node (node (lf 1409359877) (lf 954857684640268332) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 1071961172771455038) (lf 11611234469) (lf 11611234469)) (lf 5973401673) (lf 3424585)) (node (node (lf 1695879) (lf 1080976072835465292) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 5682263784414951669772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15369789637) (lf 3383707)) (node (node (lf 172041) (lf 1144040761404145766) (lf 172041) (lf 172041)) (node (lf 1035941177349128326) (lf 8781415872393642328084) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110621361574202983892762670) (lf 1080962877085319196)) (node (node (lf 8338730055520019054755) (lf 8265096220299510841420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192781) (lf 7674701306558673305632) (lf 62128917192781) (lf 62128917192781)) (lf 208915397509228) (lf 119858848399450))) (node (node (node (lf 73735) (lf 8634031084182186917932) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 7010429355525432049672) (lf 11879702699) (lf 11879702699)) (lf 15101288663) (lf 3359067)) (node (node (lf 9731940489) (lf 1144031965176905814) (lf 9731940489) (lf 9731940489)) (node (lf 1144019321196298414) (lf 7231799293808627335180) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15503777959) (lf 116560313278548)) (node (node (lf 8043618171440365453450) (lf 8855392020763685584954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979623499) (lf 7453205264187376533526) (lf 58829979623499) (lf 58829979623499)) (lf 9372022478413690945710) (lf 1008892084880998428)) (node (node (lf 8412526040113556504708) (lf 8855419056655101018196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107586627) (lf 7010555471708161441828) (lf 6107586627) (lf 6107586627)) (lf 3293449) (lf 102265856262202))) (node (node (node (lf 106507) (lf 12215287880) (lf 106507) (lf 106507)) (node (lf 97318390276241) (lf 6051252706886319079432) (lf 97318390276241) (lf 97318390276241)) (lf 1144034166482518174) (lf 3506533)) (node (node (lf 14161191059) (lf 1144040761269928038) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 7453223273088327909388) (lf 14161600707) (lf 14161600707)) (lf 61030076604459) (lf 1053944576715079738)) (node (node (lf 10805829783) (lf 1026932871938015304) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921925) (lf 7674737329858134196246) (lf 44535388921925) (lf 44535388921925)) (lf 811091) (lf 8412697168098940895260)) (node (node (lf 8486322024707295297670) (lf 9371972927815693402198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544308436063486509076) (lf 7453367404769078444074) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3440925) (lf 963886879764824148)))) (node (node (node (node (lf 1335429) (lf 1080962878159061036) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 792721503602212896) (lf 129205167022243) (lf 129205167022243)) (node (lf 135804250415303) (lf 7674755366246876266558) (lf 135804250415303) (lf 135804250415303)) (lf 3506491)) (node (node (lf 647185) (lf 117659824472136) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 7305766411889671651336) (lf 105015642841255) (lf 105015642841255)) (lf 15504007363) (lf 3252619)) (node (node (lf 100615985488019) (lf 1080976072969683020) (lf 100615985488019) (lf 100615985488019)) (node (lf 1026937276964839618) (lf 6493974571253223391252) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7315693613) (lf 8412490002516081475612)) (node (node (lf 2617548835) (lf 1053965465221333064) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 8781388857392947822624) (lf 14027448519) (lf 14027448519)) (lf 17114783975) (lf 981879288041783340))) (node (node (node (lf 4630618117) (lf 1026915279751938092) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 5460866824533992112136) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510288969) (lf 3342667)) (node (node (lf 7600842271574581133446) (lf 1008922876843917396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532077) (lf 6272559594774731063308) (lf 1532077) (lf 1532077)) (lf 1892455) (lf 3506559)) (node (node (lf 729097) (lf 1008908577555415098) (lf 729097) (lf 729097)) (node (lf 44535120453701) (lf 8781505944386189901844) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090799) (lf 1008906382558887964)) (node (node (lf 99517145063587) (lf 8855392030659290234956) (lf 99517145063587) (lf 99517145063587)) (node (lf 132506252353741) (lf 7674728328156437577760) (lf 132506252353741) (lf 132506252353741)) (lf 1720444884832141374) (lf 128654941421674))) (node (node (node (lf 1237127) (lf 8855401020266358947884) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 7674512142180183867400) (lf 11745452199) (lf 11745452199)) (lf 17114603679) (lf 3318163)) (node (node (lf 10805715081) (lf 1080983769416859738) (lf 10805715081) (lf 10805715081)) (node (lf 516145) (lf 7010456379322219577356) (lf 516145) (lf 516145)) (lf 9076870067985174806694) (lf 125356406300772)) (node (node (lf 15944730714125) (lf 8486484160886587736122) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509478091) (lf 6493992586751244533782) (lf 129206509478091) (lf 129206509478091)) (lf 1657386792662171696) (lf 1080949679992668188)) (node (node (lf 10847144907794593103878) (lf 8634103163766457532500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 8781505953182282924068) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 1144016571208810554))) (node (node (node (lf 1155211) (lf 125356540854372) (lf 1155211) (lf 1155211)) (node (lf 1080961229026295952) (lf 7305631303900850290696) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 193520556703776) (lf 3457383)) (node (node (lf 12013756563) (lf 954865387798429754) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 7010555458514021908492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411962059) (lf 116553870278663)) (node (node (lf 12819095707) (lf 963886874261880904) (lf 12819095707) (lf 12819095707)) (node (lf 12249124497688531386436) (lf 7010483408616565243930) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023635) (lf 8634085118581622439964)) (node (node (lf 11879653543) (lf 8855464099248444571744) (lf 11879653543) (lf 11879653543)) (node (lf 119311307415701) (lf 7231979457584931782704) (lf 119311307415701) (lf 119311307415701)) (lf 3162407) (lf 1053958872312397908)))) (node (node (node (node (lf 1204363) (lf 837764093523214380) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 891800695404544032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430036119) (lf 8781623065464292442182) (lf 14430036119) (lf 14430036119)) (lf 3473729)) (node (node (lf 1302673) (lf 126455917625416) (lf 1302673) (lf 1302673)) (node (lf 855784546461073558) (lf 8781505937789120135176) (lf 855784546461073558) (lf 855784546461073558)) (lf 8634112179769926238370) (lf 3375485)) (node (node (lf 963870385950048390) (lf 1144031965311123542) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412670172895966150788) (lf 7453205263087864905748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574827) (lf 98966516072476)) (node (node (lf 11476967587) (lf 1080989262411497544) (lf 11476967587) (lf 11476967587)) (node (lf 1695947) (lf 8781415878990712094752) (lf 1695947) (lf 1695947)) (lf 16577781943) (lf 1053936882079842348))) (node (node (node (lf 11074084997) (lf 7822338316140471222316) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 6272523563778688778248) (lf 4228259887) (lf 4228259887)) (lf 15101272277) (lf 3375445)) (node (node (lf 3288473613) (lf 1080980470881976404) (lf 3288473613) (lf 3288473613)) (node (lf 1417373) (lf 7305577262904345001996) (lf 1417373) (lf 1417373)) (lf 13208400238163494748198) (lf 12080971915)) (node (node (lf 50031738707987) (lf 1080966172667084858) (lf 50031738707987) (lf 50031738707987)) (node (lf 48933166964745) (lf 7674737328758622568468) (lf 48933166964745) (lf 48933166964745)) (lf 140203773485287) (lf 837755297430192156)) (node (node (lf 99517145063557) (lf 8486529206778466173004) (lf 99517145063557) (lf 99517145063557)) (node (lf 1080987069898670284) (lf 8781541979780278698016) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 140204243271870) (lf 12215189576))) (node (node (node (lf 4899086345) (lf 8412724198492798189612) (lf 4899086345) (lf 4899086345)) (node (lf 16040452263) (lf 7231799291609604079624) (lf 16040452263) (lf 16040452263)) (lf 17114554527) (lf 3473761)) (node (node (lf 14027071633) (lf 1080987067951743072) (lf 14027071633) (lf 14027071633)) (node (lf 175926021586976) (lf 7674539165976971395084) (lf 175926021586976) (lf 175926021586976)) (lf 1892521) (lf 116560447463508)) (node (node (lf 1279039888305586188) (lf 8412724206189379584058) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129207314800843) (lf 7010555464011580047382) (lf 129207314800843) (lf 129207314800843)) (lf 16175194289) (lf 8633995046589074866204)) (node (node (lf 100616656707747) (lf 8855473099850629562452) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698569923) (lf 7453376409769309945894) (lf 14698569923) (lf 14698569923)) (lf 3244303) (lf 119858042454088))) (node (node (node (lf 1155085) (lf 139650192015486) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 8781370829800298774536) (lf 12550840499) (lf 12550840499)) (lf 15101206689) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 1035930181091246138) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505183301) (lf 8781505939988143390732) (lf 55530505183301) (lf 55530505183301)) (lf 130857656139946) (lf 774711505353801756)) (node (node (lf 1564831) (lf 1035944469373550664) (lf 1564831) (lf 1564831)) (node (lf 936861435992506508) (lf 7674566195271317061658) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691) (lf 8855464061865049227292)) (node (node (lf 11342749833) (lf 8855473108646722584676) (lf 11342749833) (lf 11342749833)) (node (lf 118761551593620) (lf 7305793455477668479024) (lf 118761551593620) (lf 118761551593620)) (lf 3309863) (lf 1008923975550238806)))) (node (node (node (node (lf 1597587) (lf 8412553061706957799468) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 855777395541000234) (lf 26941055131661) (lf 26941055131661)) (lf 48934106603593) (lf 3162439)) (node (node (lf 1433739) (lf 954875283268862028) (lf 1433739) (lf 1433739)) (node (lf 1107989974220062870) (lf 7969885227341442498568) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13134604257418382426148) (lf 3473789)) (node (node (lf 270359) (lf 1035953270835429476) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848774) (lf 7453232284685629177876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 69826438324327) (lf 1008905283047260188)) (node (node (lf 12013854883) (lf 1144040757645852744) (lf 12013854883) (lf 12013854883)) (node (lf 1958095) (lf 8781442900588476366880) (lf 1958095) (lf 1958095)) (lf 1040507) (lf 12080971848))) (node (node (node (lf 13221601413) (lf 8855355984270085161004) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 7674476113383164837896) (lf 7449468971) (lf 7449468971)) (lf 1558312547387064346) (lf 3490133)) (node (node (lf 5435957257) (lf 1026938374865059926) (lf 5435957257) (lf 5435957257)) (node (lf 140200551866551) (lf 8781316788803793485836) (lf 140200551866551) (lf 140200551866551)) (lf 16577847527) (lf 102266662084666)) (node (node (lf 120407194820755) (lf 8855355991966666555450) (lf 120407194820755) (lf 120407194820755)) (node (lf 12101460473106039095364) (lf 6051252714582900473878) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9372026984762366017710) (lf 918820090991411228)) (node (node (lf 6641602578041397330052) (lf 8855473095452583051340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728595) (lf 8781587015776552484896) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 125356540756068))) (node (node (node (lf 79174032212100) (lf 8855464070661142249516) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703085) (lf 7969669054559328321544) (lf 7583703085) (lf 7583703085)) (lf 1008926177661403294) (lf 3375461)) (node (node (lf 1812111379) (lf 1080989266974998628) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 7305631306099873546252) (lf 13624713411) (lf 13624713411)) (lf 1974441) (lf 126456052113510)) (node (node (lf 10805813389) (lf 9371999934020294885434) (lf 10805813389) (lf 10805813389)) (node (lf 8634058124478226456714) (lf 8781505945485701529622) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007735) (lf 8486457122796149047324)) (node (node (lf 127005875364007) (lf 9372026969911710318676) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 7453277332776530870314) (lf 46734814781461) (lf 46734814781461)) (lf 3227925) (lf 131952670539848))) (node (node (node (lf 81000834017446539126980612) (lf 981886985428484154) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 7453232278088559411208) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3441009)) (node (node (lf 117110136348821) (lf 116560447045704) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042021381) (lf 7010438369321756573716) (lf 55531042021381) (lf 55531042021381)) (lf 7584194667) (lf 954855490448949276)) (node (node (lf 6509830173) (lf 1008923970718318664) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 7453277323980437848090) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 9371981903129110954012)) (node (node (lf 32438747504683) (lf 855758703843328008) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104419557713788950) (lf 7674755358550294872112) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3260715) (lf 1035951070872649824))))))
set_option maxRecDepth 524288 in
private def p20737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189a331c6910cc5196e34d86988bcb1a6c2f240078d1e001a2f6c68f0bd9177e34785de8c3b1a4c33a461b8c3a186a2f5c61d0bd5196632d86588c9b196c32646458cb6191231fc65b0c7d18ce32d86328c57196c31545e98cb617a2338c6830ce519be341866e8c631a0c31846298d0618a2332c6830cc916f635385bc8cd31a9c33846358d4e19a2309c6130c69193e32786788b4f1a8c2d3469d8d42169a34cc6990b4d1a5e34b85a68d1b1a7c2d3468b8d3a169a2b5c68d0ad51a1e345856a8b7b1a1c2b540078b7a001a34ac0490d2933a6063803300b932e62d18cb88b5f167c2d74c7f8b1631fa630c07318c1318e0398c6298b3010462c422780e6089a618c05318610d6e03a835a811701bc04541e180a207821aec07506b90d8603a836083cf01440f341e380a2078a0f2c05103c908660398218842301cc108421380e6084a10ac0730429309e0398c26842f01cc10b432780a60c9a089c04f02250466027811880cb0134032408780de021a042c06f010902260378088822f013c08b4115809e04520a1c0710285051e03881468653014c194432b80a60caa192c0530649313e1728c4e99cf00e46204c1f80a2307a66ec15b19b9339612c8ca899c7059c647c04f191d33865ef85f380d20a8412081930be5322624980228c071a0c30145f3841217f434785f30092322266fc15f19bb03240c14cd9819201bc11680849987330c0a6814b1571330e570814f162d2b9e66c8cda8c03081c300864f0ba2330c03d45e3843e0874573413980d6059415085e30271335616a8ba4990f064c03482350092321c57a821f19aa081a643c193046a012464485f30d1e17f408e8207165a086c6554b3d846e336459e819300d601240638c890be61a3c2fe82070436047c08e8c8716e9336e1698b74990f321c5854cd9832601ac11b82a1041217f434785f3009208dc6444cd78026007c1934cd58bfa1a3c2f98c88830b05ac23a8184865b014c19645e38bc60822669c46308ca32d61e884448bc732d42f14cd1859e2f4a667c2cf17bd333616782d1173918be309862e9997007c18b4cc9803e003418a4061806e01822fdc5fb041130a60398c288bb300e461a41d38092074a048c5d90121331e06c8391015d017e027805e998b02bc005805e8757152c1d5461f8c3e170a661c149030507460e880908d2b08ec644462d8d2a18b21afc07506bd0d8e03a8362998314544d1407f804a01fa33bc381008e0b6c33b4c91808e19de19a831c8baf02442eb85c500b117762ee80908bdf0aec3da41d18bde0742308c6770c2116ee0038091192216ea65fc64f0c0132f60b982989977013c0ba840d022917562ea809099730f1421f4cb784960b2a305c69b0c1532d633b85fe9967180432785d08c931a6c32445db8bb60242658c6450cb61aba31cc69b0c7132be0ec82988b5f160c2d74cad8066031c61f4cab8192321a654c393015d329e01a80628b7f031c2df45fb812232442fd45f98d2617e2652c03718b5328e0c984b303a5328634785f28b8b1a3c2e246098d4e182264fc0d708f2062a302c5fb0c0a098a2e6c6950b9930ae2b585a718561a1a64ac5af0d4b169c61586a4991b309432f477f8ad6323432f45f78d2a17ea2f7cc950be5073e02481ce8b7f01bc01980848b73145c3bf40038bde17dc2dc85bf0b86188c0014c9d8bae0242001c00300b118863478620993717dc3278622839f064c0e74c99806a310261cc0371871181634a8604992f01d41c680ae992b1a3c2eb46078b7e181a001c0030639321e037815b190d324e33b85e280bb013402e45e18d2a178230fc6930c3d324634a85d4828b01c40a24c8f81c2044a646c6a70d0d072603981c8989b01d46264c8b8b7e17da0e4c251042907060e0800f039132260c981cc990f00ec0424063809a018a642c05104aa06540f146818a9e17062e086809907004401081be85930e841ba42c7859202a41634c818a6216da63fc4330b39067e0cf81a10af131f60be846c98f704cc0a94c798b0a0c6c1fe4c7382ee0b2c056846488df169c2378c730d3131de2c6859c98eb06640114c738d36194a638c59f0b5d1a26344856a8bcf179c31dc6910c7531be2c385b68c8f1a9c3234c6d81aa09a2635c3fd18d318dc320c6a70c81319e2bc8c65803a007c24b4c6384a20842630c24f04250ef61aa8374876f0edc04d83bc98bf15f420f83c107c13176006801f0621089e0cb82270421105620b841501e1316e02681f700c5316614480e5020530ce1728c3298af01d41ca82e506c5131625d84c50af1315605080a70045314e2838c518af612940cdc5a70cc61a4434e41998332066c2bc4c4f80a60e541924c4d872e0d8a625c0cf1893059c0c14c47873e02ba622c0e707b5310e0b5845e9883033c61fc04d00bd06360708104830f063404b8186987b161c2ce4c3b87220eea0f9c0a90311018602680d103e6018261cc04d03ee018261bc0d504d930ce03a839506b5118603a82df1865117623080ab08b930d602680d300bd30ce1b9838d06b530c61c78324985f168c1a38503185b10f42d3864718571a9c34b4c2984a60852613c19d0421198634d8660984b1a9c3524c23879a0f3c0114c218a16097c2a94c1f833a093c0f34c1d8b460f1421e4c1b88460e8c60c436f8a120dba60cc31b067d) (ReplayFast.packedGroup 6 0x2b9c6618683005a2c740928b8c8d072ae40928ae082bb092c1364139805e035409c816b02b914b611d868e827300bc06a8139149a05ac0948aa308ea062a09cc02f00f608ec030813916162de401886830056086c5ad8ad4827300bc030807b01aa2a4409c8a7f04960adc2964139827200ba548c06101aa04e42ec8a7f84762a4209cc0d515cd01ee03d8a7f027204ac5c84ae985d20b9c2bc413980f629fc0908b51005e049c58f816701aa057203dc02f01a201ec09c8b91016a2b9c5744139805e04e40d58b1e827301ec0178061178206440688b7b016e2ba405c813917b22f540b4818b08f204a45ed407b805e0344025807a97bf0ad408245fb80d608f415085fa83570344025407b805e01845e08b1f00622dec0c880b715d208840a7807b0356173a0afc15f18912f4e1c78326970300d45c04bcd82d205725e4cae100562e325cecb9d016a030c57c4b9d95c202e45dc4b7f809e1732596c6730c9610f257acb17016a2ae2548c691165a2bd40158bcc8d1f064c3478a9096b30e741934b3d809e05cc057447788ee062a0aec15d03052ca6006805c95e30adc1344a898a5613e2541c2b1059529f613480d50d4f02a40c1469982ee0b122ecc169030517361258177198d14b60fc8268863f05dc18f402b80561732115c52d015d02de0688ae680bf08ac655402f80be2dfc0178a89025e04840938c0116b22f8c594402f97a602dc0588bdf047632b401740b797a62f7c11d8cad15e202dc2ec8b9c816f2f4c11d80b718811a4e0b9804f19c9181601b80628bb3053405b802d18b62f22017caf101722ffc2ec8bf9005e30fc01b8bc90b9b088434140b7806a00dc5948bc9029e00b202fc0b700be17342fcca83025e048409385f88c030b8418a45cd8b9a2e54092812d023e17e65918bed17c62d522e6cb3d15da033c2fc85cd16a917f60068c3e8bf304742f1cc99164517161cf85c4863f0964623429f890e13ea0d6c2f3035908d664d831e80bf02dc11a81930d4e0b5414f8ad516ea017c0b48cdd16161a4c34c8b788ba30e6c19245c58b6a1712016c221005902de05b8bd08b97105c19241998332070a2e2c2590a890a7e16a829f177629f414f80b70c02035c05e81930466172c2f18c59043e009410386050bfa32fc2e285d100b20e9403345cb832608cc5f9821f0b9617e410345cb8b86172c05e821f004a019c03d860500b2053c1d28b3a8c0329f414f80b700be312c0b481930c023166097812115f62f8c5644c4b816e064c14f805f02d2180453e8bf28c0302f4119806b043e00943004bf3824e2ae253ec29f14fa2eee0938b17025e04845dd8b4717c7038465d4a7d94fa017a5ebc199038d29f60b48cde853f02dc0c9823314fa0a7c3538ae0853f064c119829f0d4e28f214fc0cf18720a7a2f1c19304661a9c57c429f832608cc2f1829e94fb29f46568a7094fb017c0b48b3d19ba29f25c0c0b1187d186e30d85a68c0b08cc302820694fb2934349869914f92d6e0af85be967b0324573c033187d15ae322856a8d47191c21e40b7816e1a8a016c02d032201ec65982068d470b545c840b780be1a8c05b4431806e017205bcae915ce2f0405b8b1f0862049c53f4431806e310205bcae9193229fc0128ae7178202dc10f8169167a024c04a80d717b204845a880e119c604541498431029201ec2e785c500b204bc19a8bdb08222f5a218c0e1008231640c3818d079210c40cc857907e20b8c0114b3d804a060c0c5814900f6173c2e28059025e04845ed8b5108f2038408a8bd908220cd45eb4ae7843e08cc0168682835717b40d542e185c60b842bc46a380be05a4351869917811a8e3498cdd163d1a4e119821d00621a0e0c88207035617b42fe405f8d06017c349468f85421a3a09cc14f02711a8634e865908d5017e02f86a08c6718cc34e45cd8b9a30e45e245cd816e08d4016818f044607342f885cd00f60524625405f8d0608d402f81930d462b54353c21f053f0a7c10346a3832608d414f8209040e0a8410f8af480bf1a0c349805f0d43333c5f14699807a057c66c405f8d06017c34c8ae7152204ac5d2469f822a166414c4699832608d434c8a910d2a17c42fb8207043632ac34dc12716591a660c982350d2a17c42fb8209040e0a8410d8a651956049c585405f80be1a646668bf28d33017c3418699172a0b4c5f146998d32336c5c0413981be04e234cc193046a1a542f885f704120a8466a405f8d06017c349cbf319c22dfa348c2a103261a3e104829f8bfa32840e64297852e15c414f405f80be0b3c5f1468999360c7202fc033018e017c3418b3d16b6321c5c0468399a22f520e8c04903a119e62cf8c94809700d461f40038096000a09cc23d027119d60258ca280ff0e0c648406780ce01fa02cc04700b113b62d084ec89d7168427544e98b4213a2220c5a3088110f62d1843c894315ec25044a38af6128a0e6c0490399081e0358206827701a409d431d80960c7203dc06700f50d2e036834a8643012c190431f80960c7a03ec06700f90dbe1d3836e87cf15f41f343e58afa0f921f1c57d07c508260358208869b01b41a645ab8b3e16aa152c5a5054910fe2d1843e854f169415343e18afa0f822d6c59f0b5912962bd84a4893b15ec24e449f8af6127a339c6910d1119b6348866c8c871a4432146278d22)) (q (ReplayFast.packedGroup 6 0xf042b54adf8ae60fd2539ca6d14e60cbc5374ad3865e2972550c51b0969073e11d81ce947f2a841b58a3e94c72eb419a8bae948b11fc24e4a4394862dcc0a78ade948705440a58ad287fb15a42b083fc94630d5427a46cb8d962914517814d14851b2e3658a33029e298a365c151029628c202fc05f16fa31a426f86db16fa017c63484df18561b4c1d486ca8db7316436d4c698d6a30ac35c4c5b85f230461e08c1118f1017e36a8c2b0d850006002800100bd2cc61e08c7894970cd419d8b309493292c1978a4898b30ea43704c4b8a0e2dea623c3c107c130ae2c68c2a96fb2df405380a30b3a14b42c38464981f048c5284b7d814e028c027804d16fa11942198c0f188e2bf462581251483047c5204c4b809e2bf40268c4994a204745224c4780260024620c105056a042257ec12b024e048457e45f38be61942608cc6907c1303e051809503152df6607858718222df463780a501461ad461582ad058930ae028804f04ea0a72608c0a3012a3002607c0a70146025426f83bb1803062c027804d1802297408f8a72980304ac0908b48838b07145ffc2b3038515ae2c2856b18f12df6053809516f92fe60fc80648007000c0e9421384320abc1094bf3831e2fb612181d297d700e40314be798aa0c9a5edc2df06b52f662c985b697ab067c0f04bd187a62f3617685789793010c1894bc7861a0104256415982b2038a5e2c39909de0bb41ae44e98d1a19c4274406180c20de25e0c72101ea22c25dec04f022a005c0574bbb80a2078c00c80ae97670f245d2c5990af12e7617c8b9589021272349c1690d250af6283842905f20af21efc56707be128a319c35506f518c6288807906e31a34318837086df18cc1b74b918a2a120c2744b8d825604bc2384b87801a332a5c2c6630cfd2e0632d856507c52dfe2c78c80959711fc2bd8c2a958f2dfc5658367158d2dfe1b4836b16c92df62aa83ba96f71a6c2364b79887216725bac4350a592dbe61285ac96ab01d4039829f00de006c0058b5496b718fc1f04b55862a0dea577c221043a2bba572cae5043e2f1a5a3c3c307c51b1e03a8071168d1ac635880f50d8d2d461e0842107c52d1e1e58444967b12e42bc4b238d1a17042a64b1f8d021a3258ec68d0cca127257cc6a50b59154634685c10aa12b6e03a807315112b3e5678af91622053c56d4acf959e2dba58bc3bb06f12c2e03a807119692b5e0a8814b15ad2c1609c83e0960314ac2ad4afb8cc2196c2b1849e959f2c140a88ace95f3052c0a68ab295eb093c0ce81e283d309240ca81e903c52b9e3f687e305ee1f4a570c59f0a0a147c32d86a91545068e0d181a50af12b5623a8464954716042d64a9181aa05a40574a83873a0caa0cbc19704211a1e00f868718460412218c0cf086129fe28385ec94e312042514a65808a180252dc36906ce2ad2526c0d701922aea357c24b05891a6e32c869c8d2701cc12880ae8d1f01140114687891e081e2cb8578832308cc0c8821d040d1a0e056809b03c6003c02e461f881613361cd832a84e30e54266426b84e2026413545f98406145c5f245f3984a16aa2f6c47f093d179631a865e8b7b11fc2de410b8782042a2d7c5af0bc711b420ec6590d5d042e20e85af07c618ec35540e381c6050a083c10b001a041a2efc5e50ca517662bd868c899b0b941934319899a0fc2187c30f00220c622e7c68d0b82154a296c58b0b3913b61f984cd8ade167218ec3cb07e50af631c8661093a159c1f0423587960fd20dfc599053506b6346867109d906ae1e483f282bf09d4146415b86aa11120aac307095905261f181398c7e1a72094c48709e903de2f4869c81bf194c23540bb84a20b2a05cc48b0912008a05bc535015d02d60bf8154811f00340df40878cde1a1a03dc2a1057901861af836305be0df202fc31d0c3e016202bc48d09e900ce0198086806305b40748142805f03bc13b8142805b00bc0168bd10bf203440188b95024a012c591403180ae2fac01880b9016e2bb202bcc9901a22c8c094811d17da057c5aa403180c22f140c7804916fa2fac2f18061178a01a406f803119ce2f9c05b8aed029e0db403e85cf0bbe17b400381ad01ed00b6017807b005a02c404780b500ae02ec05f80b300be2dd45dc8ae100de052409085f3168e2e94070824b0d262cf40b98bbd071e04545d983f9096608d434a405f8272056c02f812f02422bec564815f88f2059c0c5415b8d36057c5f94139970a2be45488a7f02b6176205ac02d016204e40d58a6516ea02d45738ad4835704e4016807b005e06ac266868314e214b405a811f147a296c0378b7e8d072e0401644cd8476293403080b1187e00cc57a8683016a2f220d5c139005a00bc26681ab0d1e29c253fc5f3181d1a3e0618aa0899b2e740588ae7149900b601684cd0d1d1a4624a8c88899b04ac5dd44c9899213342bc4149824e04ac58b402d8d1e00bc01680d502d6062c0978475170d00b6017807b0d1e00b406a8bcd01aa05ac0c585f3025e11d4608402d81aa08ec348824b02d2060c0c58149150629fc5f9802d056e09a409381f516392a460938b3a94ff1a6c125806f089a2cf234dc121024e2c02348c23b0d221a6a347c1390d1e29c4526812d023e2a8c5f18a5a949b29c40928a4c8d1f00bc068807b00961a3c5ba812516151a3e03080d10476) (q (ReplayFast.packedGroup 6 0xdea6e5c07100ea11125e9c27117a60dd267acd9b19e937260388075013a334a6e3c5750ada0a6a6e2c1d90595370e0bb82ca9b83078c14b4d65808604225e1c5991ac9257e2d285a112bd25562d185a512a91a6e28883a30d352bae11e8bdd15d6088c5e14db780ea36da408c2bb102136fe1c88464974b0f445d24269815a09a26dec247049a13da6ddc247042105b60b6811484d3026c1344db982da03a4089408f803a023a6dbc2df004536d605682109b67094410c4db185d60d6a6d7c29d053205cc08a4d83812e360a6d6c25503c535366a684449b5709642a34bfd87360c9a5fdc27517491a7e34f829695172a2c5fd833317f936a61ec813d1b4f354c2224da5857623b26d1c29d01da15e26d0c099012e0b2a691c57d1a4533d62cc8cf49b3f13ec29782109b3b09e413d80229b3709fc6cd4d8f80a202946c74413882610242bc4d9b8502008a6ccc25703c50f562cc83d5050215e263cc3c518f1365e2bb829891e30aec4784d95874a30626b6c42b1ad9364e2c68d9281cb039407385789b270a0414c4b818afa2e020b0c18b02c117ee0c985fa9b230aec5514d8f809e028c16582969b1b0be45ca4d8b878635825b2cb6514ae0cd45b04d8985ba0ca23fac3c10fe9361e2cf85a113b933ae28a8cea9ac3358434b4d858b0632c42d54d838136119a6c0c2fb05f2258a1d6c3b1075a02ba6bfc30107e901161e483f5008a0c4c01081c2996332c41ff4d1d835e06dc0114669868a10f2275c50f0af6196c34b8d1d0cfa19a42a7821d09d52dbe17d82f912d927e61e289f892cb0bec4b249f993f210fa351c6a30cbd19ee5b7867a92cb0be44b24d759aea117a6bec62b0ccd06ae21981aa8bc7178c638485d874e1a6a282c85d09fe1414280885e8be717cc23645ad8b5a13ae24084ea972b16845ca4d7b85f232026bcc3a91a8935de17c8d2e8c770be431d4b798b0e2de26bac39f18dd27e64fc83fe8c7718ec6a74d738cce18ac1a14d718af634726b7c2fb190234142524d6d885e10944b7497f885a10844bf4d6b8136119230bc5c10c2d35a621688929acf357c2354d198b1e16da1e9c3d31a310b261a282c88aa3097c2a84d6587a615e26b1c2d10cf12c7e12f8b1e9ac3191c21f4d4383022dea325c3a71a8518ee325863b1901357e32c86849abb0e9c1d1897a9ab70e8c6a24d59868e11026abc25f0a9d355631a867a970311ac32986391701354e1cb835c9aa3003c0108310840f12141034d4f878610fa6a6c39708c9352e12f85ce962f01bc03a809301422c5a687c115052d32e66878cb886bf0e5c1af4d49890614542754d47885e10944474d1387523082431cd1306f5140e43185030a0a13fc41f4d45885e1a826a1c3a3106935061e4843307e134be2d18d2e9713097c0bd8b8893830c6c55048639a82270428888629a831424285883c93f3190c325485d93f2142c283885c93f327e428788629a7f00ec0424b9583362e52248c597092215e269ec03b019602125e4c3a308d50c761e583f1063a0b7c5e44d3b8796011402083f49a7309f42c685789a6f143c32d4d3585f22b545adcb5b0ccd34ce17d82f912d534c621482f907c134be1e18b049a5b03240424d279a4e199a28fc4830a3e33aa53ec5970539035606a8a7c960b15f45824d2b807a022a5e6c2eb179934a617d8c869a4f18fc1f34d2585da125a676c35d071a33b2691c13907cd34866098c0d065e302268fc17f139134762d084810a02346e0cd849e89d31684240850109d134662c885789a2f0e341dd4d158b12133a689c363071a0df2688c3a908e1343e32480de9a1b007c00881089a170f4c0114d0985da0d8a683c3e51a0b18fc3334d038732094c6814cd18a263342681c21900420d8a680cbd106c533fe23f8507163933f61d4869a99f7106c2964cf98b02146c2d5499d93b6146c4ea45178a2e147c4ce49d78a2e147c4eb4cf7988a15e267ac3d50af133ce070829c99e3011418a4cef8c8e1942676c3990ab5186e30d82d693b314544ec4ceb863612d2672c2f918bd333e66789a0864b0c942674ce3883616722dec5850b7916b633886ad0b5933860dd84ac9547146c5514cdf82fe1a6a0d6c57b0359093e0ce824f04312e7658782cf162106b62d08501090206b25c8c2530a8522162d285a111092bbe57288dd09fe237a572c5070a0223a22fdc1650bf52a862c08aa0847b2bbc572407b847a01ea025c0d300952b562808b9c9523092c548467582d62b5211fc23f0ce929c62808a70816713fc5c840678166019a5d6c2511759309e1278c2699bb12cc0004cdb873e094c0574cd984fa0a6266ac4370b39334615c8bd89983141c24e40038aee0a72000c001000526e66608cd10a12141c4dc4cd1998227e428689c0998313fc28185011375267e6678cc1133d333e28d85171335333617d82f90fa1332e28384a5170a153a019c0c700651d464d3817d0ea1063601a818c8e171c2438782fb0e15330e0b880e2997f0b746184cb389822d62630c19d18c1328e12081d09937033c0324af189260d4c27a453f81aa2bc40c1453d8a7a02b429f4c95807e0212648c039187d2fe60688bf899130194031809b00220c92643c50d09392fb62598bec99030f0c1f04c698c72316632984708d371a6c2384bad8552089a5bec3db0af1186632c86188ad7) (ReplayFast.packedGroup 6 0x2a9c0f0829115660594034818f042a2aec1c182cf05a22ac455481e903da12c45558a2f0052011a10ac1e105222acc11b8ab7003a078c10a8abf0026005c1758ca90b8d0856009801705d6085455d8239015e293406c82d884730e4455d421583e228bc0f78214846f078407580ed052a15e4088801f09960ca20f0c0ed01d600740f382eb0232165425e8578831f08c40f08abf003a08ec0c784c303cd063e0f08abf0476130c11d8231003a078c0f78ab1046e2acc1488aa50242063a0f0c239156208ec118801d048607bc0f04243848a2acc11d82910a4909061578c61055508ee556824104762acc55782a9155a0bac1208ab304762abc1218abf0b6a02ea05fc0bf01860e72291c011187d03060558097077502f606080bd073b2aa402c8a2e831f28bc02c818f15510bae0bb82ea85a70b4c55442eb8b9205ac55442d385a62ac20e6c4f705d506461ce832c831f07b4560416980b2148c5544059831e2adc02c8168831f033c0c78aad03e2184c008805c831f06440b4cab3031e326a02cc059157e0734556839f02d1073606781cd03e201720e6c1f1001e09540f184c709862adc02c8abe83230e6c0b4418f83f20b3c5584169819e01340b4818f156e016455f82591989063e02680cf0d262abc61c8aab193607e4558823b031e05a40e685f10bee06443418abf09ce2ae426b82708d070964659839d003602ba311c2a10275187661f8a2e8a4b2a94091811f02422af45548525145d184e2638683064d181e02680d1015d17261688ab28b8f0b4455445c385c21a3a292c47502d63792291cbf915810fee0ba811485b32b04554405985b2016455842d983f2326a02cc0cf19222ad416c83fb186a017402c8aba87f7033c6488ab507f600dc5558523155a07c40324523936612cc3118c8b17e50fee06783f907f62a942928c9105b22ad21fdc3fb17f20e445588523157514960678167022a003461a805d157601640fc8ab087f70fe41fd8abd19ce11d46218235087107160ca81c48a47339c55a82d900b2326a258c335065e28bc6738ab480b31a2402c8a2e84c70314121833519b9086e1678ab2842b2ac402cc239018a0cd466e8aad0a960e0c50081eb155600a402c85c30b8e172430e86070c26098c10a821b0a2208741678aaf18c2138c2918525096219e2344c1f103ee2ab45558689065e2ad467389ec95830b5455849ed85aa2aa24d9c4b305b20e2c19044bf897e2cf205bc0af016e0e442ad49518b42254249ec755136626a46e7893c91ef1de44e9895b0bce27b23f9c7f305761f2247ac2bb1289205615d88f4881f0aec47b4407881e101c2bc48119022205253acac114ea04845a54ac1825e303a10fc21f04420874562421f9582087c5a749518b4616944a84e19825604845a14a5b94b62cd259dce1916760dac55d4e1986da0d9c55c416f853605bc0784dc9830205ec3804c4995b202ba620c0ef028524e62cf85a51271290657e8a411891062604e809303112db61d3847095db05ec34e85e902a52b361e180f507c51b9e101807500de01cc038807915da2b341a381330dcd0c1e1838dcc96371b1c00b800b18812b660508dc894f7088410f8b1a89d315ec2744a5f82662dca521cad9029e2db251cc0a1013a1b1c21b843308bd28de5218a5e946b28dc53d8a35043a28e253dc21f044229ea70bc09f013a0b12540c07500e613ea53cc3ef062928de51b8a7904462a0256fc30715be055270ac01f07ae384e6f68444853f01cc03a829e99c30c346704e11891606c40aa4c59883630f215ec2bd18b11dfe3bf849c9c1f079c0fd4e0d88fe2c725cac5011729382e246853709ed2f562678bd5051f0a3c2bc4bd584aa2f52704c2c302290bae175844306c52ece14c829d02e6368c5d981149c0f330c2224e05833e095414781e09c0700ec0454cf5860e0fc2658ccf50045321e1cf839700ad17362e68c6e98e3160c6588c708d470f0c24082fb190e0d1c3514e0180860fc2635cc47078231aa2a1c39f0a8514a629480569b2f15bc6cb4cdd871633726ffc39f0a810e3e1c7832a96e30bdc6434add8afa196a568cad1029e052c56e4ad195a205445b84a5f94be2ada584cb07029a2c4a52fcb15029a2c222a1c2590a8504b608f812b025a297a6fec01b062537ee07281029bf3068c1084df7872e2f6a6fac1a318c537ce2858507105d37c604b80ab077137be0a18de9801a37a26f6c171028537ae0ba8118948304940bc8afd148137a600f83129bcf034c032476d83021db20b6c0e902d93796067818a8bfb046408b80970bf90b961ca82e506591dce0c0817b0ee5378e16f8d529bc3038408b41e584ae07926efc0f507cd37762b9844505da354a6edc39706b52e161d282f70a9a2e146434087810e12d26ecc37d07760d3c1bd4dd78cde1ab2646caa3191a29fa2ebc65b0cd50eae2d28cde842b03141d54047808e175a0d2c2150422069427a4b9189e62e426eac52b09ed189631c862486df14241b746898716063c3444dd380a2013c2ba856d053901ee0b2807a9a0713cc68149558b3e25524afc59f12bd1a1e0108686989715ec625468989661a245f64d378af634da57dc57b15f537460218c5d0209373e0bd85e68623010c1884ca981ae32a2299c25f05ad02de29980b68bcf0f0c07a83e30bce31ea6e6c06f00ea)))) (q (q (ReplayFast.packedGroup 6 0xc861d483a710490bae3c684df109d0b965b7897b05ee26ba16cc40d1bd50b4e1aa8e06859b14046c641e589860792155ca9d06d22a6a124cac716c5090e12182490fc90aa60218d0d06290a8603b821f169a088c5a94295801e0074082429384aa1a62131c0990d4d0926573824305ea1f6a122c0430c01090e6668ae6847f169432d423b82e609541624239871a0d6a11bc20301b908ae0738d0a8437330c65a40f781ee31ea10acbb906d62b8a109cae90651083e0108211042e094c5784209803a00340e141ed8a5616da0f4c52f0455078618483f483a70ab416541d1855a36820e7c0f50291064e00f80110205064607a871e831f063c581812714b9063e08e8121149d05a600f835a82cb15bc2bb829a82c702a40f1413b98ee204a009c051002504b606c8c3a81d704b453a40e9879233d206ec4ff1a9102fe28a854c817b008c24a820f01230d5427d408d86ea0dec03fc0cd010901ee2be8d8a80d315d42b6829880b314f42a2839909f500060008524802706542e140018002103455e8169002501260cf81e2808f0344032400180020bac08a4029890e12b2009c12f145d00161c8847308bd0006292801f000a2afc023800103d22ada000c001000a2afc12b8aad04a62abc34a8001000a2afc12b8aad009203a455382591566094c55782a10326093455880bd002602b4034818f01ba007c2f88ca10bee178464e820902760e1c2718028808f001455f80ed01d612fa002c001000a2ac41238249155e2ab402385f100b212bc0e74059808e17c40008005156209245568247155e016411f8ab680b300040568cd6808f03a45538001000a2ac41258ab3048e2abc1508249155a064c00980ad031e037400f85f70bc2082409d84e309ce00a621d8363157100160008005155a095410d4005803e00141c2838b157600a455b4005809202f4009800101d22a9c03480ed01d6063c00f85db19160014559801301d22a9c0348001015a007c2e581ec800b02b41288aaf03262fb40028ab680270004056809901d22a9c07680eb031e007c009801705d602340b1816515522acc18f80591522095455f8a2f15622ab40028ab719ba098c19b8abb193e2af2002c417098a0cb2000c01f000a00042e58ab68053105c618400180022afc00b801305d6001405780b100522ab40748aa7031e12cc1c580471552058c05f40478162016452684b119ba28ba000c01700260bac00280af0162011c5598029155a01240748aa700d203b4075818f003e02440c884e303a22ae4000807b03c215e427882cd155e04440c986950be232842fb862d193a082409a807e80f70bac023807b1565000617580eb01da011c559819103a22ae425784c900022ada0e8c4ef00f615e20c8c091000a011c55980ed01d612fc6d54001802e004c1758005015e02c40148aad01d22a9c0c78387017e058c5548059149a12c40008a2e817f01a40e84091808e16d4559407f89c612341a6819105b62ada03dc5b305260b32002c005017e08e2002c37f00522ab40748aa7031e00140b18aa9073e0e6c1c88059157e2adc55d8a2f096612c4000400586fe00a4556804901d22a9c034818f001a176c64e8c8b0c420e7c55f807b072a0e3455b8abb096601fc0028bec80ff026c03f861c80f703a45538069031e0dfc0148aad00920e7c55f8c9d0c42026c0068ab907360e4455b8abb096619dc30e4047808e0e7c02380ed01d612fc00b801305d602bc0488c93008e074c0748aa702ca00a455680ed01d6037400f801d03c201ec55c823704263134557843b0c4501ee00f804703d22adc0e980e9154e01a40c7816500522ab402480eb01da005c00982eb015e07842ee862f0122184400e82db042a084c2a38aaf0b5201ea10ac04905d6138c1a6843b047615e42788214847716c420c8466846f012427184f3042b17ec55741e185d607a455b8383157607841c38ab883c307841d983b51aa62f142958579083211920f4c4170321024602381d301d22a9c0b28029155a012403480ed01d6063c04881e907060e0455b8ab9082e132417241e9808e03a4553816500d2063c0148aad0092074c048801700260bac1bf80af1576293466382d283c315042a284ef0b6215e20e9c013002e0bac05880bf015e0e4c55d40478026005c1758047157e03a4553816500522ab40248069031e07840f485db193a322c310821507f2105c55b84b3064200140e9421580522ab40748aa700d205940f4801f065207b655b84b3194507a607580e907160e2455b8ab9082a0b920f0cabf00522ab402480e9003e12bc0f485950b1e165c0f081ed070a0e2c55d8c31156d07b627184af157e2a9c0b28069031e176c048864f1926149c643816501ba0bac233843b057604ea0f0c0e9154e00a455680eb031e007410981e1155d07a655f80e9154e05940148aad009201a407680eb031e037400f801d0af212341098aaf03260a840f4820909ce2ae40f68091192604ec21d8c4c83db03ac074801f070a0e2c55d8ab7082a30c20f4c069031e03742ff85f71926175409d838b071210ec55b8c57157107860b282b9009201a40fe82a1039e0aac47c85f51942184464e852100f500a617581e105222acc01481db059e0b44558853f155100a6009801705d600a4023c0b1017e08e40574029803a078c11b8ab701d2) (ReplayFast.packedGroup 6 0x8bc0068097013614ac681814719a503a64a883af01d2220438f88c9112603dc26c88d081ef15ec28082cd01ee0dc445740e9875e2544074889109b2232c2bd850108de2dec19c8b9481d303a43298cfb08d90a9e2bd8b9481d3182c3248d4f087e11042ae8569068e196c28084e5054e21f443d8883086603a2205c40b08a22dd415982af099e220467d8c7d0ca618e45668c7f10f9133e228840b16ea0acc2968c7f0836134c26b84d1006e1ec42d187ab0af6115410587a888ab224c446817f0bcd114626b840b16ea00cc15982af0a5a106c26984d10f5600dc3d8857b10fe2324448844787520eaa205c2b3056e135c37c437181e606aa141c3a70aa5099e6a78cef18f906460c888ae84cb05c40a24219801637f2105c3a919bd03c62ba8573022203c2041c0830e5107a607a887c81070aec39a4033888e114c15782b3056e020c63f8033041622242cf81e8841731fc2d281e98a5a061c20d81e90416227c457888d02fe0e8c6ad8a1903b6137c1db420b8416228c44982f50322348a105cadd0ca631f20f4c7190e3e1c6c38b857d1ab5054656e86530afa0bd41d184291a4611c40a8837081070acc15b852d0866103421a8107030e020c26e840a81070abc15982b70a5a07a421a81870866041c206845106a2162c1e884cf09ae115402f820b04ca32d40418a41195a32940f8822f0346125c10c8579001a0a0a041cdcb055e020c13344cf886a061c2198107081a102e0da8a4084173104633814283d310d421984510b160f446e582b7055e056c1aa84551882050c02f8579001a121c3008633077a08a404084f903d20eea103c17f16f5076e2be87a2806714b4206840b0066081c22a8451088e0abc15b85ab08a616641e88dcb03b6363c13382651882020c65a4207806610342238c7f036a0adc0c382b3020e29020daccad17d6379c1be40378f62141c3d54033840e0adc206845508a2111c2d584530b3231fc29f83d10566041c019803709a61eac05dc507114d00de15982b7020e00cc0c382af04ce09fc01b8065148100de04c8da11b8100ce15b818700be0abc26f89b9148200cc0f88297006e368461f403784ca00dc02d822f04163122041c2af1b1e0adc1a883551b3602ec04181b5045d076e0ed8d8f052e0a746d0831f0aea133a103c2b7081a111c63f82b3020e061c103801109ba018c5204207888e017c157840d08aa16ac229859907a2372c2d68d9b040e099a2d6c2af081a11542d584530b320f440dd84d10b5a15d413345ad888e0adc0c382b318fe041c20684ad09ba2fac52045ab88a60abc15982b718fe14b443282c710ee1c4c15d843510da05fc3898869020e061c07a8b108b2b06040bd873a817702ec1278296843308bc0fd8219013230fa2c4c1ef049e08ba2a8c2b7056633846fd4267853a0a6c6e2821a84cb09941338c488a8f06040bd876e8a8706043a3453f8a7e136429f8509056613743d8453f8a12143415987ab09be237a297c8151249149e4cc842f13e103be07781468a4b0ea41d289b08a43142c6ab44778b0616aa1a8c3511c2905ae0b5847684770a4411d451d8b6a150a1ccc399172113ae00d868689cf0a046d144cb8a0216b2264c5a109d513162858550864b162419244918a1a35ba173c27f09210b7616e82e707e912c66278cbf06f101060208c74800715bc001443b8ada15d410944178b4a186a12ec25d0a3a153a1dacd7d18350ebe2628899087612c41588885075e23742bd88d50cb619f41da88e90752308420b44c589620ebc46e850f082d12ce23886570b823082258c3af113223742bd83b515de23a421d88d50e4a05fc25883a908e2337c32b88850b820abc25944b1896233ec46140df8cb60ea406f44bf96e20bdc6b942a98a360aa2259cc21101912c621d88d508462262257c181085611b2232c42f08d510ee44c87af08762dd42ce88c3083610dc26e84d7116a237462d88e28877163443941498afa052220cc43707e5105e15b880c87670be41d98ce4882b04cc6b043f9859e1a020e7c57d039d066e2bd847f0a1a066c5b843b589be1eba1d9cd0509390ebe26e87ae873b0f340c98d7e87370f2c69d8198807f0c3c18a803f06f1015e29b8056872b164c14c8e0905390e2e2bd857d12e90dae1aa8e0707b20414021803b0c650da623f8cf91bae2a82190c4fb09ea094c2a242a98cf61532150cd6d12fe25cc21389c284ab0fbc154421f808629e20bec2a1043e2b0a098c131100d04ee65d8c3c826304c409d88130b1a09d426c84df18ee0ab415a882f09a6205c418824502fa15cc5f1821b85360a7412a804882fb11fc20d858d104e03cc0728579077e0f8c31e86651a522094383841b104e05ec08285e7007620ac1be83d1075e10e20a9c25503cd04ee09d858b106a04c4413836b102609d41568b75056a205c4168707052a16940c0842b0bce20ac10d8ba517a21e1c26b84dd092e37cc1aa832119bd04ee41a813101e620a4413842107820ab440b85a50f0e209c1b584dd1be60522098c131086e04ea098c369105e03fc38380f306d620b40be813b08360fac15688170b4a0e24415838b0bd6054c0988b7b0a021434419815b10490e2e32e8c7c871331ec2ef846c870b15bc1f5859c87072fac1bfc18714810dae2bd882f06d313743c343638b4a2dea1a6c66d1541)) (q (ReplayFast.packedGroup 6 0x30cc22184d517a9001e00a89b9000e258c494896b12c2259c1c5804f05562e52027c14112da1a342e0867112ce1bac37489690a2a176c12e80b301ba2c8c2a782f305fe0d2410280c5009e01ea003c01507160bb400389711b02015e5ca8988800f0bb400a89b900ae0e2c29086a312f61a8c37786f1068e0504117868d09d206b432385c10a3208146ac8135026e10f460e83c712de112c4b9836f05060bf4130800700d514de6ae89728a430bb400a89b912f234cc1e1814118b22c12176c015071625d44ca8985078630ba02bc935126224ac351892c809f04d409b85ba802b00542218057002a110c2b9804f0716259c4b68507028213d42898b1f104a0acc445404f8a4200541df838b0282013c4b8897b12ea25dc2ca88270bb6352c1b38426809f013c176804f0c42262a176c2fb028218842ed8986809f0bb41c5804f13090bb649882ed125513ce0a08e0c85db0bec30d8936809f265c290804f105e050415b8749026603d45764015871600541a28c330b0e0e5c1ad82ed0af209cc29b84f312c625b44b089670786141c21345378b0e15e429b8d1518de135c70244f38a420e5c1ad82ed09e616f44bd8595104e0e2c0a084f70a262c7a2dec521071605042de8985130e36047064595856616522dec6210a420e2c4cb85bd009e20ba2dec2b3112913ce1cb835b004213cc6378c63056e0acc01985bc802b17dc30985f10c2225b4412850b07160052308c6130be20504308852107161874310897b104e00560a0865b0029188629082fb18b234ba30ec61d105d013e0a08d4b074e263434e863f0786112c4c0842706ce013a30ec4f90a26265c290838b02822c7a2f8c2b30be1186e0a085db1265184e246853709f9005633e801509f117de2fb80570b0e31bc0d1853b09e208442bc82b300660adc13985bd911605043088521071622542de888d02820f0c17d8613082a24da309c6130282105449946138282176a2dec1410e861d043a7874b045e0f042de4611930a25c44c589871b02176a2fbc5871bea0acc02b85f19116165644a888d05f6226c0a085db112d1486284850d132d02f61808309017911a61868bc707e9053e1aa809109f212342e241418b3e05040a782ad113905060a0858719c6161c23485f103d911a62f88c6f0a26053c2fb82af0b2a11a422488930e2e226c4038c7d1abe1482305c039148105062d08595075d02f6001831302b6050405e45ff8bea15e22fdc5a1075d17de158814e8beb000c34845f1829e0afc4338595855a053a1ecc003035e347424983d888d3168c234814e8907124c6ed4469855a22420a7c5a50b4624b449c814f089224ba0a7c5a5029e24e461e85a3125a11a4169c4530871053e2d288790f8e23b4159881709be24dc12f8939187a106c2d089350b4624b41e582b5086e16540c3892f141e12cc0fa814f05a6057a213c5a318590aae26b84d10485029e0708114814b0aac51d40a3890633aa04ac11f14c1017e1e0814880a70ccc5da405185f211fc6728d051981013e2108c46809b15dc1fa40158a261482004c42706362a7c0908b6880070024615858d009e01440018dd31a72363c14e82730d8630f402f8b75086e1ad426f84dd09ae1b4436986c90d9a1afc36283c10b0a15ec283847f0b4a0be43bf40098daa013437180a7014a014c35c84df09ba135c2a286e1002a1b7c5ba851b0db2109c18d8009086e305a026cc3d0d72137c26e84d70daa1b7c00a8b75086e1b6418d8008802b1b5405380a3012a0eec36d8c0080131b5436e8053009e013400a8009062a1b5c17c8a9902422d822f0ca5106662d122efce1914ae177608f8a6c817f13fc05f45db8af633fa2eac1331971172e27a84fb04a637e20a7c14f12520e9c49b414f87460ea449f414b8296053c0a68b18829700040a58ae2899f133c567444388860e5c6d841d3813a074a2e4cc2307e9171e5e18cb08b6b0b4416a8b5687b315e41ebc3d907ae008a124cac704922b241b68b6a8b6716dc23342838a120a0a2d8c74f02fe26422d6cc1f09ed16ae23983b68a7f048408e8a4689cb2bfc0938a54899f0b4415c82cf14862e72237cc2703920a6222ac07319b511464b489ab05f226da148c29102a50d5e1ab8b21164e152c592435794f6000218fc0a106ae111418f857309f911060b981128467310407780a306a23672035c06b0466327221fc2fb1a4e34a2205c379192a0dd21b8c41f18be189419f422f8a121a5a0c8c47f16e103a62838aca80670abc15982b718fe03a45ba8033045e064444388d7119e22dc19cc17f0856179a07bc0f71ad222ba0c8c2670a5a106c0bd8191110221fc43e8879075231a4566419182f60ce40c8837109ba1e9c2f387a2832315ec283869d041617a40c843719196179c458433988aa2242133c5a30b4a21fa11fc57b0a0e08fa0c8c8c9032231ea117c2b301d20adc20582af0e2a1c9c2d286f90e46137438b8c7f0e421c6c2bd82f919fd03a615982b701d2137c37c40e985660abc07484df0f3903a601982b301d204cc26f87a681ef10bc215888c81d32dd401982b7056603a407b817b0e3d03de26c8c7f01ee05fc38e87170e3610a431d40f791a2232c63f8721112a22c4214826681d30acc15b8c7f055e00cc5ba80e909be14b42068187020e29046f38bf9195a329403180650ab6) (q (ReplayFast.packedGroup 6 0x18261d480be895f0ea44da4307800e25f20aac155060e12bc56f460383021dc22fbc923123e24840518914839b0e5c0e645f18a0e29120b5c0d702d5178e00f8da88b9b001c4cc45c9879a35fa20ac5a50829171e2868b848147161405145c382f606043b545bd83021cba2ddc03b10c50f4e17c82f712150d761d683d306b916c602183168b2b15e417083ed0621163e2bb83cf079a080414645698a5e143c40841d3813e074a2b0c5771afe09e412081e1045d150e3b08b510ec914de08b8de1079e0fca207c40f124d14d617d86308a630c14011452982fe1a6a290c5a50b42257209fc2c9027e111228cc2f51375140615682c6895706540f1443d895610f2279c0e5020903b6076829a89d715d410d44d5858214d45ec44778d4a11da265c59f0b4227f2257c48909160902034c56d0aea15cc10d80e1022a02a40b9806889070df415a808488ab2bd46cc84f68897044410d40698916078c034444382f61db221ec3e90af1109e18680b88817319407243d598ca0f521ebc3810815070e0108011038501260b2804887a70e5c1d643c7834a13e21d6c3cb1c0d0e6e04b809b08c50e0604b8d6a86df0f2c2bc431f858202ba0ffc01103fd0906080831e826f09f466c813704810db670083f2808301041fa431f81f6008a0e7c3c1039d0bb6284885c84c3139c6d741fd8576178a0f6c2050af1068e29b896081bb080c26540c381ba37cc4cb40b79b4a2422036c1a3042d00fe2bd8b1c800f001c061858703fa0c7c01f83cb08ae01b41cd879f18ee09d4219815f09a603ec08a821a807f001c061831f05da09840fe806d0f3e31dc15a841b086602dc01f857b03d90d9e0bf83628693194c23641ed82821f646e48b7a816f161c56d81ed05860b0405b431f83fa1eda130c7db03fb137c061406d81860acc03640c584c20a32035c1ed018a01aa09acdff0b6d030e61e831f0836030c0038141026a15ec21b81fd0692081c156889286930ab438b4135826a0c7e00384370186106c0a0831f0af60d242d8899111360acc06e8b7a8693030c1b3857b0282141c10385070af60504497817b1202224c159834910590d9e2bd81410e6e1d3c2a185070e561c5c15983490e0d0c7e00384370866030c18f81411262265c3a4898d120605fc44a87db04ea0acc4178df304be0d2450681f503de057c07d83948693097c20b8cd1163d0c7e00380c3063d07ce04c81f2868f130c25c8bb2863f10dc0c3416782ce046217fc09b0156060a17ec5f509f90bce1248121014b029451f836706da28f2061c2b51136316415a82ed1126060406188930282312a176c00704d310dc61e40c3856a2252003c0c300da001a05bc45f013609a405b400380061722169c00308a90b2600183d68557000c2e3404180060102152c003063d08ae001822a8507000c64b42618006170a05bc003016d02e600180b884bb000c2e64251800636da117c0031b39089600183ac840b000c6cd4201800634720ffc00309d502be00180ae8047000c01140b38006308a003c00701660ab444640b3818602cc44d41fd855e0372059c0b3018607fc0fe871702820e2c283869d0cb2224c2158c7c83ff001c0ff82ad113507fe059838b03fa030c5ba81410a0e1a7431f871701ea2d4444741fd818622520d6c49307a504de0b6829a826b0ab444a40dd8a1e141c41a40c3855a001a059c2b1000d01ee17d873e800f001c03d82d3187901ee224800680af06a4079815e800f001c02b80b3000e01ec26f87d709be1edc63b841b1b9e1bf2059c00709be1f1a03dc007056a01b626f879e809f15c42ba827903da318c6ea403f8a1e14044194007800e25ec44689750a0e0e2c15988270282196c58f86150a2631bc15c853302f6013a003c007071600fc05980dd1122226c44a8df3100e050432d86150d1a180c1e1825f084e2c7c6a5806d068a0e0428983a118de0ae416b807b018604d409b8c3d083634bc17882f305fe0ddc03b822503fe080436085ba81bb0e2c0598891071602cc44d838b016622541c580dd0a0e0f0c0a0841481bb0adc38b40b3856602cc4c2898b1056097c2838141056a1d1458f851318de0ae40bd8416816702cc06e88350a1e0f0c0a082b5082a1d3a06ec5070786050420a81410a0e0f0c06e8c7708360ad4697870705e2352c164842681bb0ad439540b3878605044cb8df3082a02ca01fc931125a24dc43c85070282196c30a869d0c7e0f0c1598817163e097c2898c6f05720b5c61e841b024a0f8a00ac03f06e9001e003801509be1f42062c251034a110c6fa4015800e005402bc4df0fa5013e15a8740802b001c1c5804f002a031417d8056818b0bec28686a309e6134c4cd401585f614342c3801503da137c15c817700d607f412882c5018a037432f86670c1218fc1528c770ad2106c1f040dd85f6143452287dc818b24b44998a450cce18fc62c8c80809f26141e1804f002a0312027c9850786013c062cc2f1329013e4c98931130a161c0f684df057201ac0fe8af5009e15842c282a51302183c2258659095e2632027c52b0b0e07b415c89310786050448180c5009e0a9423e860f09ea193433440c584e6225463b841b053a0434206898113f204cc059c2b50e9101ae54484831ba900565bf85310b1e123400a8528809f19cc596860d068a0a940fe8a88802b) (ReplayFast.packedGroup 6 0x135c231808909770edc16384bb003e0ca421c82a11a4112ee21c82a1020a00d425d44b5855a0ad415984dd09ae118c04482c70202061c6f0853504ed07ce2fa84f100e61a42044c083016e1b94207831b096a0a342ba827904f613f436d8099015207cc0448143146d12d605b86e5081e0c6c297847f0af616144088509076e03cc38d810101f6061c6f087251a6e1a2c3358663096a291428982f10d2201cc2fa84f5189e177429ac381187d118e15984dd0a12135c15682c7056a31fc29682e9030e106c19184630e5214fc146857504f209ec29a8099015202240a18acf0e5616f43978cfd0e6514fe15a84dd055a0b1c26b8c7f06461ca4231852d0836061c15983b701e60a5429f818d17f200d461f86d50bc20d661ac88fe8bc31ca40c385090cb6194c2da85e116f631f430145e18d721b2229fc30f076e0b1c19a8723191e1b82191c0830e7a03d438d42e984e20f1c174832306410676056809b0d2a09b40ce81fa866717845a14095866604ac04a433397622edc1998a7689cb14fc272425796be048454b424d8daa0934375825703f51dce025847a8a330b9428c477188fe12d42f2849e8bf325144e989cf0bf2210a228c45113ae26723b7c9cd13a6146c4e846738aee19ca3b6c1b900510f7e3468d23160a19941ef475b89261b4e10786d28eaf0c8405686da8dab026404d854489e314f42fa84f1013e1b52379c4930de50936126826c8e8f07dc19a42038af6080a372c8f1122d14d626f84d70db511464ef89d913b90e9e25286e514fe0bec22843598282204c3958903074e14d447e42ef86b20bba3a2c57b054e275467f89da8e3714bc38d873d016e103c1f2c57b05f2291433386630c7e0f942b2868a8ce32eac16a8bf4846f14144af868b0d1a19b433885f713262654498882f046e265a3a1cd7118a21bd436182f908fe275239fca25071627fc19e8a208c1f15ec3458d7118a2198c699860e8e7b244c15d88ee8e3b15a438e840e8e772b8441742038afa287c10189ce890305446b886c282a315ec34586630dea17b4240877b13e6183c0a889bc8e3315f43088a22844314f428b8131179e2f941108af68bb302dc297840f0bb21c6239bc56d0de501e62cf85a514061cf44a0807910451a4e27d869309e91cd601482510b951ca60c3857b0b862842392c59f0b4a23ea231c1870b3e1dcc509439b8e46118c1cd80ad0dd51c8e05480970dd51c7e2b98a8101651c7623f86f48e37141c286890e8e3311fc24e819105f2242a2ecc6650bb104be0978b5d02422a52097c123025e295238bc31d07591c56628852e8e0f02640f344bb89762a52370c2c7016e09de13b812b023e295213bcb41024229aa117c277045e083c37046f58af6346a1e3c32716b209c405683c68de7367c27a46f1803e1b62377c2c7029a020c19a46ed952a0ccc60646eb84da383a374c4c309ed1b9e61381fa8b6b152c08f85b48a972e645d5854b174d13f61958db509f91b9625285ed05f626fa19cc50b0a0e207c421885310ae0ce438746e38e222084424885b06722152370c5750da608ba36fc5a30b4a253236ec5a30b4a254a36dc2110d291b661ac8e128553160415446d795020aaa36ac4930d2231542a246d386a613ea368c57b0afa2742366c9d1168e27aa365c5a512b51426365850b0a12141c41d46cb8d96217c28889ba8d971434287883e8d93348c4e546c58a16143c3bb89ef12b2274419c89ea8d8726544cd89a1191a268a1a5c34b00591b0603a806f05e61bb235fc2f313511af64b289728a3314644e8443f90c2211c21f883c8d7327bc17c89ca8bbb1a042ee46b5962e17d233dc0cd06f50e9e48383a711f912ee609833b1811121625d8406866b0cd433d83330676302a19acc07151a0cd4602414d946e1b2c1998ad1000212140a68b068d672f6c19046a794962cd41998b368d4b0cec19a8bf68d472924527469b9676296c599448596260ccc58a4069890a01a233dca8f065e2a4a17ecdf105f913f662784fc8253313c5418128874f0e9c480464796ca19ec32345dd94e6177408f864795a6296228bc5170c8d0b7e187831505be2bc424984fb04a60ab410842fd87720e4c14180a105f913f654184fc8d2b016427b469384a60842348c4f709f201d42fa468f808613ca344c043062919a63c987970dee19a43c546878dea1bb437286bd0d661b9c37945e7803e00440824027903220e438485e7106d0096013802500011a0e542832f150d145e4cf85168d03048433d8b648bbb17745b2467b86760ccc5b346778752154a339c57505dd19a607a865c8407251410188428cbb0be46938ad48a2f145c4d245b98a2a16e2327c9f513c20c6c4c845539ace154a166c57b0599193612685408217260c4bc89a30216263a10fc043043e007c082464992be33f448d45678afa1a3433282f9093a159c5824647999e268a1b8c3a505ea0dc231dc0f5087f11fc21f46318eee04cc4f5461d8796187416f844486a309f41a882048c5b142c312c51b163d153e167854e876332ac04283b108f50c2e12b85b6809b0134146430384f609e425683030616008a311c75b0ebe0c6c3a046218126027c136461d8796369a1bbcc4d06ed186e0bd86028c2326a41d389c8817303f407c80b88c1f27544d6819112f1102e20581048c1b1d343b78bc90ead))))) (q (q (q (ReplayFast.packedGroup 6 0xab401f8233061d00fe26e82b3056a0ab421b81890b3a15b401f82630d2a30dc373403f88f60e44190846106e60c72015c40f00121b92010c05516ea137426b82ad05660ad40158021051a15c42ce803f03f2012c0678184809716fc146827b009a14f4239804a80b32d7c08e8b2e8097045c12d82c71bda2b3c2da8732807f0084146805516ea15c42ce82ad0566135c26e804d04b60b1c01f4021805601545ba82ad05660ad40ea80210b7e012c10c80d280430ab415984d709ba01545ba81d504b600ac1638021071e016423c873f048e08c411b4247980a2a3419b8c08846314f409f82f908a2305202cc4d700aa2dd415982ad058e13740ea825b1bc209da01fc473004100ae02a8b7509ba135c15682b3056a138c01f828d009a09cc2b8857504f2167436d841b015236f401780590b7e11cc0154079848e2e82015c25b058e02a404c8183159e08c41be807901b200ac129854b048e1cc40d2c2f90349091e16a8bee80572b3c015870b047a2f7416a8b9280572cac5e58af300562f820d2c75f0ec6188c1b440d98da21df43bb87610eca11fc2b54059849a16b40fd403f80aa2dd426e84d7055a0b1c15982b5050e075412d8059007e034e01a8105187e039c7038d82807f03640258271193200d40c685bf16ea137423d837d0b3601e40fc84f308fa14242da803f13ee279418d80d2807f0b9401f40d9806a1b5461f405996ea096c163802100b2036427c8c27034a091c0fd40d9849a0e4c24a832080b30b1c5ba825b004201641c680d90ada11cc2ce40d989ee0a0c61383b901b207ea141c4f7184e0e6c0fd425b8a5e103c39e85690dca11fc1d9405989de016412641d5886e0c6202cc39900b207540d342338eb61a2210cc37d0bce354a0c4c3ef19321dca0a1c58f07e904fe19e8331151d034e5d182d517e1022605484668107042c0d581fa80ab0ab415982b500aa06a414581af037206dc0448b1701a6085c26b8083028604fc16382030a7a14144af8923120617e448c84290b8633f209fc50512be1d0a041c5c9000602cc63f832905e20fcc20d8083058e1ca4282895f0d1a19bc09f85f7120504fe163872912be1a3433284a314e211fc4fd85470c921b0a069c08900aa0a140db81b9035e0a2c15982b5055a135c09f80d30c02035e18a856d0da5034e0d480d302820e2c06189030d1a19944838a7f1209034e0d48143017e0b1c3a380c100fe376431980990daa036406b80d312aa051436d814d08fa062437a8730831312d433887750ef2146c3bb4143816e14bc207873d0ad217b417c87150cce167c2b2863f1a62247209fc2b300aa06bc0448b17036e0a2c15a85c9040231fc071c45d06aa04fc6df83d68107106c04180b70a5e103c2b485ed18fe199c37281870c560c6c1a08afd1b72046451b80970109022602a81b9035e06a415682c705660ad41db85090112257c10b84d70a7a050c071830f0902248c48189190bf20ea448682f5180d038e15682b5056601540dc8089051606bc0db828509ae038c10c831301660b842cd83f282871c7429740e39a560edc1fa823500060f341e783c9028e02840c48687065a07dc3774089856601540dc8509056a34ac1db81b7035e0a2c0d482ad058e135c0368089064601e41ac868b0cc602fc3a38903074e23fa05fc3c705d2124c27e40898e3e0fd2036c3131bd20944249875680ab022458b80e3051a15d418184f501c60a340448b170ac2135c29e85710aee0ab4159806d12be09ec13c82c7056a14140a182030b3a106c29680550b7e07e40f8825b05060bc401c8ce70466094456783790d16196c1d086270cfa0d0c3a6874f017e1d2a141c37d06f6030406982828a5b038c146857101122c5c2b084f509ae0ab4159827b04f2257c0a18723058e044c272414399c6050a27ac0e3051a09e42ba8089162e0acc15a82ad045e132426b84f1849a1b6c27b8dbd0dcd13262df803900b6376225dc5670ec112d6283850f0e2109b668b837a81c7135c25a826d01120ab415982b509ba0a542f384390d1206ac391845d0b3a038c2b78d4c896b09b426b8287055a0b1c15a8101030e378429a8277016e37840c380eb07de0fac2cd8579087617740608dbe873736f4085426d89ae0a1c04482b3056a0ab463f84dd0b1609142f3829504da125c2bc84f307a216ea136c1ab052a0dac1cd41ab8b7e012c1be4143816e14bc39e85690acd042e69e826d01b20df2044c2b3056a0ab426e84d70112042c14685770ae209e413d81430a12257c16383b70bb20d6432d86530b3a061c6f681ab08c71c8c0898a408357061c20d82c70b7e2fe456781870a7a0b1c399860d0b7219c20a1c3f50356378c709845c8217135c04482b309ba0ab4079814308c61c6c25a8907021604c44818517099112d615a82ad09ae137407984630e360c3c0a184ba80430cd41958329015a026c01086ea88c70ad40a184dd055a118c38b845c88c70ad40a18089055a118c010835d08b9118e1f582b502860a1c26b808909ba0ab42cd85791a4a0eb422e4143850e022426b84dd056a31fc296853f0bce0a5424b840681130acc26b82ad056a118c044828d0aee15c42ba827904f6167436d80a9015a050c6a686b307ea10e21acc57b0e321b42044c4b501120ad415984dd07160d62044c4dd096a0c3c15682b50566) (ReplayFast.packedGroup 6 0x2fc267872d074a0b3c09282d1161d0496092811d1691009e00f827b04ea045c13c8577004e112437886c7030e0a14143804d0c16008a0e7c0970136117a013c01f050e007c13c85750ae215dc1598339050a172c27b804d0a722f6a00fc027003e01ae61e8449087100e60db8b87062e006c1264027803e009c07d81010b0e0752013c4dd003e0f2c378828d046a06dc189401f8566007c7018039052a179c18885b100d6164c19c8c3d099a10e422780a7053a07ac0f881ef000e10e420d84730c8e073c08f8681146a009a0e7c5dd05e60bfc1ad406b8072007c2f38c45056603cc14a82390622161c2bc847d067230f420d80071bb613e42898509014a01ac0a182e5093a199c2f4863f07ce150c4a389c702f631ea0a1c23d0eed02962d185a50aca1b7c49d81cf128501ae035857b0ace171c58f883680d724f41d28b230afa244201cc01f01f6040401c8231147230f201cc01f020203ec61e858707d610dc2bc85f5013a385c6ba401f85660a340d481b9036e34ac0f3859300d609940a18c77099a07dc0f5841b0072001c1ca8261003e11f405285a30b4a1b7c39c894f127618ec4a140a588721424052434f8ed21d843ac84910eed08f64ac89d11b9e27aa052c41b0dea24f4052814d0ece1d7411e8d2e814b0bfc23c835b0d36049c052414383ce0a340dc81eb072a005c6f4814283cf0a340fb81e7187a10e46f5830b88ea29020f3c28d03ee09a40c38c3d05b22902000cad1161200020a9c1e702a60c2a0e4cc29039216da19ec2c502690c46188876c8673084463180a9015a14ec2d943379bea340c2db43318022003c29d853904220d6c27d432d90c600ec03f808506ea026c684419d84ea06e40af876d090e16542c9804309b60a7c15a8dd1034e0c1412086b3013630fc0ce42e185c22df2191c5770ae2172c2248df68457010c243829f1aa23174115873486431644146857708a6172c22c8bda8467040407d8232863b164c1ca831998ca0982181c49719ed0bbe0db81af04ea166436b829d0532124c08881d3040109461898de904a21bca174c2c905dd08f617a82f90ea9083613a82b5053a32f411e41a782be03ec08085f504ea0ad415683cb0de209040eb81a7041a370c34f8175052d0a0e6e183fb1b8d09c62fa86d3004506366138c631b76063414b425b820203ec11842398a5608e4035855b0ada36ec6ea423980d608e439b4257813a074c54081151b8d08f613a829902be0ab465b823c84a7164c1608cae849b06bc16486d90401091e2cf85a50aca25040e78948847b0a740c6c18d03f508de2bc83f505c6125a119c233092e008c2bc83ed1b9903162c780030af23194062423386022f3404642318b26080e2fa85791766075c05941d58d8e07520a7c27506d60d5414681af0d2615cc2b6815b0062053c6e340578cc218e432d85630b4a1b7c24f80570405088640d88451b22212a099c4b50a0e143c0998854829f37d40a7421f8a12196a10cc2190a0e143c4104219903e142c4ac420f93de142c42b42038b4615941f1894280d714ac03541d58bea0dba029ca7314c60cec02941cf85f6341c69441898842073a025c3ef009504fe2cf856681bb00ec03f40d79b9a050a069c0d3148e04ac58840d3824e0494535407b8e8201ec3a4402189be0082068c50f0a0e216a05fc0bf024a047c57f40bf962204745a040b78d8a0ce43714055809a0fd40d781b70e3d00ae24a81f280430ab4163805509ae008405b802b09ba00fc29e851701a22cbc5ba80be81a32dd429e851705660ad4156828b00860164068830f0d120ec4107822081a306240684059886e087a01fc4dd05660ab401f80590b3a15bc2b883f301a5016601f8b7509ba0acc1568437061e0164069c28d036e00e202cc2b3055a15dc2b8857504f2034a01fc28b007d00ae156802109ae015415984dd00560a2c0d78b75016e0b1c02c853d0a2e2cbc05fc0d1023a17f45af4059835207dc05b82c709ca030c0a0811901521b6c06b89028057008415984dd01860ab405b84d700aa0b1c15a802b00b216742b8857f051a04c429e82c7016e145c513814112062c7c49b89a501ba268202cc53d0a2e2dd421b80d10bfa02fc02c40d1952e095c0938de1165d00ae01082b309ba030c15680b7005616742b7857f07e20e2c33c8908805701545ba82ad004202dc26b82c705660ad421b802b0b7e17f405f828d0aea09e436d80a904c600bc567872a817f16fc0988295006a326461f809901a2084411e817d023e2e4a015c05516ea008426b82b3055a00ac146857504f213c2015cde1016e0b1c23a82768043135c02a82ad058e0acc01081a9035e06e401580bf12be141410b8b7504b6080c3a18236817f00ac0108285036e06e40d784d700aa0ab416382b3017e00e45ba825b03aa07dc123813f0dd9075615682c700420acc0d784d7017e06e40db8285005600e402a8b7504b611cc3a340d788fa1bd201cc60101ae0c3a015c0210516015421b84ec8043015415982b509ba0084015828d0aee09e413d8419061e07542df8039186a09441bc41d5855a0acc26b84dd00aa2dd4015828d0aee106412d82c7030b09ec08b84e481a7172c36d834f06aa0222015c05509ae008426e82b50056012e2f3868880570ab45ba8d89058e10dc0c48537005604ba01fc4dd0566)) (q (ReplayFast.packedGroup 6 0x384a062c0211616057c0db859904ea0bbc1ec81d90222370c0df407b803e00842cc802b04ea1b1c06280fb020201ec02740c58042015404440ad86361dc2052c2c903a6365a03dc6c7004209340d3402b803e00840158599014a02b4055829500f613742f3849706c2137c5ba83b70566142470180f3061e255413a8c7717f6106c20981f1077e052422886bf0e8a15ec307849b024902ae010828b041901ee056828b015a0294015801f0042179c14a8b7509be0acc26e8e0301e616644aa820d031a076403683c718ee11f420d81f101de13e41ad80ab059601ec2bd857d0e520a4447a88f680f70edc28480f3061e087c34e868d0cfa18fc33280c502860b94142813100f630820a1c69d0c7e061c1db830f0b861b3449e805310ba2632077c47d076e0c3c2898bc5024a15ec077838a824b0edc284830f043e1a7434686530c7e1994062812505ca2c8c0e7807b834601ec5668d80824b0edc18785c30d9a24f40778b6d13190316691849d047902b605284dd061e007c010802b0b322554159827502be06a40db84df16ea049463b8503030e0edc20d81eb03ee183c14e82990b86104415c88f700a61b0c1c5873b1325029663f802a811309d40af81af037206dc062402b803e00840158089014a009e2c684dd04ea0a5401340a5803e008463b843708b9022600f802104ea057c2c681eb053a0a640b982cb015a0222015c1430516007c01082b302860294015800f0022063426f858d041a07640b48ddb09f105a61cf85448057007c0108143014a09d415984df0b1a08340ec806d005603840a8cdc30535050e00f802104ea057c0db81258b1a07ac14e8299175a05cc16580ad04b21a440b484f8814b137c00f80550202008407d82570bea008413a82b300da1634130406d83ae076436d405580420acc0ce815f035e06dc02a825100d9007e15984df003d01ae0d78236803f007c2c882cf014a140c26e8c3d18fe001c18783b7083601ac13a845312a2049420582950bce00d424b840705090496052801f187a137463f806b08a60d7c4a882cf08360edc18780070a0604940af406b803e31fc26e80a50b22114c035828b08160a5409dc03501b501ae167801f187a106c1db8c7f09ba0c3c00380a50a0625441af806b024b06a4695815101df061c49e85c302860e9410a8bae80d7007c2c88265014a0b3c0e484dd18fe0a3413c80db195a07e41af8951187a106c1db830f000e140c09280ef0d3601ac49e8513039d04964a8814305ca08e2077c187076e03bc2bd857d02f903be146827b076e1a7431f8c3d083603bc09d8441024904ee1d4852503ce0e9456689a681df04ec0ea40db8b22054c39181fb08b2193435785b6814b007c22980db04ea007c167819d18fe061c61e841b08b206b419380a5061e001c1db815f035234ac0fa81f708a6099413940db803e0b4461e841b08b2036c22980a58bce0c9c079801f04560d6c07785630149046e070813a81df03cc00f822b061e001c16783b70a1216441428035020a13cc61f80e708fa02646fc84f90a26046c07781cf05ca1274333863f0cb20f9c63e89ca8237061c49e85c30286046c1d28a18850b061c02985c30886066c2b3875081b7007c22980db0b46169447940db859e061c00f82d104560edc06d857b0afa1b440bec2910c22286206dc01f0b220b3c168822b04ca116461e841b030e001c06d8cad03f207dc14685770aea172c19b835b09ee0044289853b187e025c1628509099e046c077c17d0975036e00f82cf05a208ac1328459187a106c0c3830f000e0edc17481a91a5607d414280db035a0c9c07742e9859e061c146827904f6118a115c5910372121c3b6822b06410b4663f801e859f2dd400f42918af615f468f875c84e7036c077423d93a22724308875d1456337a11cc5670e8908c6174802281df0534029834f01de079e1d483a50ea5073e0be85a30ac616942e3893a82fb15ec2b38b1f164620dc32588408237142410f867d023627bc4dd87770a52217a08dc54d163e03661d48856809f0d745e683ac803f013c00f80d9187a161c224843906ba0eb41438bcc81b3013c00f84dd187a112421c823508ae37bc30e404f803e013c0c380d904ea164c129811b09ba137c61e84cd063a0edc0f88135000e10e41f781d7052217720aec3fb0535046e06c8275003e057c0dc81eb063903660278b7901b2378402781870202137426f8c3d099a0edc00383ef039e30fc2ee40ef85aa0b44545815d066903660278b79009e061c61e82d9039e022c2c384df05660a3413c8153009a32440fd872302ba35d2027c01f09ba09a42c3804f04ea0c740eb81eb004e0a32027c587187a13740038269061e007c26682d908ea11cc027840b006a1772045c1f71481013e00f85870566072426f8c3d08ea11cc16c8265083613740038269061e26e4266835f12a2177465681f703f20a3413980d903aa1474027806b8d360d5c49e843f0cba20da027c125074a24f40278567106d013e0be825f02360f4c5cd40278bce0c0a00fc01f050e009c035802716f2007c13d8275022e013c61e81f70615013e00f827904ea15c4159833901de013c013827b022e15d413985770b960c8c27b8075005214ec29c8331011630f4003841b08ea11cc22785c51482181c0ea80d98dba036428c800083ab) (q (ReplayFast.packedGroup 6 0x7c062815f035e06dc1ea8b1701190096012828b002a30f463f8025052a009c159827504a6084400f84dd08a6179c02580f30836001c26f8b7517a606ac085802b007600fa015c45306fa0e8461e8b7518fe02dc0c3841b081a00aa01fc0f3030e041408880b7028a0e8403f802b80561b7436886e3146a1a8435c8e18805700ac33b846b1702097c329881b047e210a015c02b0af6015c33e8c21103a21043868dcf10a100ae4ab89e90ed6373c4e44027804a0a2c159801518fe009414a858b09be1374013813b0815009e00a8c3d18fe009414a858b02a6046c2f384dd00962dd40c3800709be0f1c013803503f604b42ee4027803e005426f8b75014a02640414025802a137c5ba84dd003e0acc012827502be114c13281af036e2c5c077808c804b00545ba8c3d030e009c0fb8024804f0acc00a858b09be2dd400f828d04f2114c01380db08b2116c2df833d00c202641dd40278566005461e84df16ea007c58b828d04f609e40c38271099200962068a40802b0ab415a8025002a00ac01f802700ed00fe2c682750566137400f80fb02ca36ba015c027002a163426f8025003e2c5c0448076804f009400a82b30b1a09d423784df09ba007c63b841b0c3e10dc01f853d00b603cc0138059052a02ac01581ef03e207ac20583bf00760df41bd83a108f20d140338517026228d40958b8f172e08745cf40678a0a019c4af807d0ace114427489da80cf14f44af85050292114403389d311ea08ec338405b8b1a09d426e815f03d60c64036403f89ba005463b843704ea009418e844903d6009c0af4015804230f401f8439004a008401f8587187a137400f844908e6005402c840b0bce00ec1bb4015804a008461e82d908ea00fc0458021187a11cc2268449003e0acc2c384dd051a09e400a806102a600446568085019607ea00acc4d08e6005201fc0250042161c61e8a39007e30f41f584dd0096040400f82b304d2161c26f81ab05160a1c11985790342020c0fd8099025a120a01fc01f09ba15842c7806a804b009401f805b00ef10e463b4025803e00fc02d858d09be09d458b802501f60404101402580b6137c00f803f162e0acc3ad802502be06bc0db80e3040100fe012805b0b1a09d463b8437007e02ac0ec807680fb141c2bd85cf0ace1a5c12f8c25044101de0a880e107f5019e3b78094807f009402d82b3003e137c26e8c77086e053c4aa803f1b9a106c2c6875b065209d40af81a9036e07ac0fb8201053a098414c8031021e11f46d08183010a019c061838b0dea030c4cb882f132618940924067829a019c25a849f0cce18fc03b87611af61da203bc1a518a5019e3bc875d0eea1c3c3bb857d0c5900b62858b1e804b30f40b7843902de016c26f8275003e2c5c12d805b09be007c0b78b17187a106c26e8007099a09d412982b30eb61634271815f01ae163c0d481b703ea07ac0fb8201032e0bc42bc829d02d211f4018815b031a144c29c84ef015e02c406c8187004a05f4665861a804b00b425086610cfa199c31585e90af60d940b986dd00ee0e8403f8343067e009432782db070e0d2c05a862f0ba6019c03e850f19bd01de1bc8077016b1b740ce86f5043212d409980b4833b034437a41738a0e097c2a683a902e5063627c839708bd05ce2bd885110b2168c70640d9830e170c0b980d902fb29a40938b0e81b3097c06c8853109a1c3c40f85d510ad05ce4ac89f70c62279418d8b7281b3097c06c416f803e016c13a825304d22d54227822509ba001c266858d09be0acc0b7815f048a06ac085837d01e232ac16a805282df007c26e81af036e07d40fb82df06fa34b40a2c05305aa03c654586a50d05016e159805a814b02146ec405b803e1d6c0108c3d0b0e02942bb8575050e172c03a839706aa0cdc2b0822f09ee10e429d8c3d08ea0b6422780af00b62902052c02109be007c26e80a50016373458b8269062902960108587187a137c00f80a5087203c407d810107d61ad42bc40f1804230f40c380f0814b00842c3801f09ba09a422481450516091414a8c45014a06ac0a9857906f60df40fd84ef04b905160108c3d08ea03c616c808b05190316010859904ea057c06281af036e1b5c2b981f301e205140b4c10f02dd05960eb823280d701ac146408d8556008c1388d2505c602320a1c2e1095903be07882aa814b16fc69e803b03f61c1c042407b885e111a00fc2b5003d01b62c681eb1b5d00e61d284ae803f0ab400f402b9c0e34942bc401f8056007c01082750b1a00e403d80ef00ab02ac0ec8c771b86013e20681be8073007c010858d09ba00ac13a803900aa013c03681b7081501b6015801f0042163413a803900aa013c26e820d03ae076420585e7001a125c2bc8dc307f6059202ac0210b1a09d40af81af036e07ac052829d0af200c46ee4039803e00ac01c828b00aa00842c684df04ea0acc10681d900da370c14d80e10505015601083cb0d8e1bc407d8201034d00e6015801f004209d42c682130566137426f850902be01540d481af036e34ac01c8c77083607ac0fb80a5053a0a642bc810d00620ae46d08bad08fa0a9433a8143093e197c37a86410b3e16942af856507fe252a0a1c125028619e42be855d18e227120a1c5830b02278a092c5cd029a1de2077c02104ea2e941e8815f035e06e406283d51a4a) (ReplayFast.packedGroup 6 0x11fc197834c81772b9446b88b7099610ac2b3889a816b31fc03640a38cfa1aa4077406d804a137c00a849900da30f406c841b09ae001c05a8269110a02ec05181331155028e00a802500da30f420d84d70932001c05a826901b2221426f80bb017a141c2bd80a3075d02f609988b28177231445b8c5b11c902d603684d70932001c61e841b004a036400a857b016a141c44280df11a60ebc05188bc816b005426f802500da036446b8521187a106c05a40b98d3a2dec322811f080502d62bd849915de350a036c0250b1a137c00a806d0b3a135c21b80518af601442cf80b50a0e196c33e86a90a0e03bc1d78897118204dc45940b5816a0eba028c8eb113a239c02888b8816b231445b88e502a6226a042c58d0ae615dc130406d89ae137c012801500da236404288d280db351c2bd806d0a0e02d4048c59f0cb61aa433e80ef012102d644e83a90bf63512036c8eb118a15ec24c8aef0221016e0b6817501c5009626f8015093201b461e841b09ae001c0128b7518fe114c02d80b50a0e15ec05c82f9115a037445740b98be2176c33385a30aca18fc4648d31115902d645b82f9119e34bc05a82af056e221c6e7872680b7239445988cd0a0e35da012c06d09ae30f426680b9017609a401280cd018a126400385a9002a02f402d82f9113e0bc4239837d018e03240658144817b02f42ed85a31175033603680bb04d202e42838499000e135c61e841b002a22cc17c80c51a5e2332062c06d089202ee05c850700da12640038c3d083600542bd80cd0176031445e88c90b0a0c6c1e285a30d1603a432183fc818b30f420d83a901be168c0c0826709660abc40440bd8a0e0c6c0b040bb819a01b461e84390172141c26b84cd0b1a02ec24c80070836137c00a857b08ae02f41db80c505e20bdc11a80fd1146029c0c383a901be282c08f8a1a818b141c52286670c56196406288a31b2a22f2066c0b90a0e1264036800709ae30f420d84df002a15ec46980cd017a233406ec5a301bd033624c800711a60ea4283841b0af60edc45280df05ee158c51684bf04aa049c50440bd987a10e41e584d70b1a02ec26f8015019a056c12a8309060205b405e8205053a04f40f8837e81731264036800709ae30f420d84df002a239446280b904d2316c45b40b9802a137c0368c3d0836126400384d7099a239446b88c50af602e406e88cf0302168c5bd40dd802a235c18d80b5119e060415782b7110e061c1328a5f0e4d02e600a84df00da30f424c80070b1a02ec26b84cd11ca10e4462831b08ae02e417882f7046a03f44538027077a037431940b988720f2c00a8499000e058428688a702b605b405a80b9056e05646208187148207c414e4161883615ec24c8e0d148a28a433382550c56281c0938340819b0ef431980cd187503f611a80fd01f217d4118406d89be01b45ba801509ae31fc0b0816502d2227444b851b0b0203dc44981810be505a628382f9085a05a42f886670c5619640b7813b11b105be21680c5875203120b4c0a511cd059646b889b11ca23ac2c0859f0af60be42168e0d030202e40fe888682c315ec44688b9116e167c2838d79115d042e2cf812c816f167c2ed406d8b1a137c00a806d0b3a135c20d816102ca141c0b4810b016e223a0b4c89d00a30144463416591d6231444d831b05f2160463541618836239c472859f0266225a05bc13b05f217c2052c59f0265024608888c0810b0294449406d8b1a137c00a806d0b3a135c21b808480db135c26f809100da1172052c8bd014a235a048c015010b22cc45b88ab021622e2036c4d709be163400a8499012202dc036888f1136042c44e406d810a066c0c882f70b3e199c315806c810b15ec04288a9114622846a38110816f15ec47388d3114a167c286865b0ca6225c1d1846481230f2c048815b0aea0e040b68c3b053602dc63941538b0a2b542f2851e8147175c051410b8af6141c085415185ee0ed40c8414f8c2e14ca09dc65f0cc2309433e80ee826f0f0420f8d348267141c2b340a58a0e0294337866d0d5a19fc07740278c660d541de8081045203040134105820a1822096c5810a361a341fc8af8824b167c28d8b228237313c258837a81df146c07741118b06167c6b18b7a821f0f7c2b1856516b6128a085c59f0a3611da082cd55014503be2a78aa2812328c4048815b070205c416940e387963532070c1e10055036e5ef815e81b3164c15f813681af29f40708dae81a31f7c17c87f0818b2e341a140bd8166008c2ff830115e20d4c54186728177007413f81d71b5d02e6283850f055e203a05bc3cb017a0ef205ac5070a1e203a058c59f0b461ff2055c59f0d950096227802517b2113418f40a588fe270204ac563048d016e24c805a811b15cc0e6408b8b2e0d1a015c02b17ad02260f58588810b143405d405b85f60bdc183405780b6015a041c57301720fd203ec57309d5019e1e5806706dd01de1278db3053101b644e88e7118e22a460d88d880d716943e7406798823532030cc810f4d016e286850f0f11015e3c985110fc90156037809302c100fe19c82168077006400d8496805700540cc402789f2009629d8539015d00861e187f4802b135c15a82ad0029007e068820e802b007c012802104ea009c00a858b00a9009e63f8014803f009401082750566005426f8b7509ba)))) (q (q (ReplayFast.packedGroup 6 0xdc3d1879f0b460be409c8060803f019c00f858d0b3a00cc21c406780ce0acc00f407581221eca033c01f003612640338c3d000e106c3d482af00ea31fc26984cd056e061c3d48c3d083612640038dc90f4a1eb43ce86f9063605443d081b514de049c0908389162a2d143d38457014d01d62bd8499006e1ec406f85a50f39019e00f808b00e9012603e80670152370c024408b855e006c63f858d09a61ecc04587a90b3a106c3ce818103f9022e2c085830ff101d600d87b300361ea424c80370b1a338c00d857b18fe01ce08887a480df09d415a8095051a015e10480559b5e3214255829b0152045200fc01f00aa01cc2c6859d0836134c00d849900ae1e443ec87ff0a1e11fc2f6865f0cce18d431f806f0fd60be41f380f5056a1c02037c4d30ffe09d42c68c7f0fee161418d84b7039636bc07d82090519015e2c6859d0836134c00d805700de143c3c3878b0f2a0be423f84a1056a199c37b863f1bbd01be0c0806e80af16342ce841b003615ec15a81871b92015c0a087870dfa143c103405798fe134c2c6854904ea006c24c80750a1e015c17587950636084c05b81b5162a049c53740758b1a167420d806e80e701cc02a8275003e006c24c80ad187a001c156841b0872138403a82b9011620043f587cb05f21694629408b80a215ec0c080c50116053c68940ad8036014405687eb10061f64216813e815b060405c81410fbe1f843c38d37015902e6028857b085e02e4062c0d1021e1fc205cc42f03020ea4259808b87520af43c5407380aa007c00d82b504ea15ec24c80511b9201cc61e8007055a106c270808b18de0ae405c88010f221f2c12f8416817302e405e870506ce1f3205ec5330c32344205cc7990dee01ec3c24073856a3724028818704d615ec03988010e021e4440187d904be2e242cf860514d2173c19d8c5080e715ec15a80511b9201cc0a087df0fc21e1c32d80ad84be185416b82bb055a1f1a039c051085e3724037cafb0691015600f801b00aa01cc05c806e80e731fc269801b0f5212640398007099a02e426a84d3003612640e081810f4a1eb42c280ad0636144c5c58c6d02d6156a039c01b00e61ea205cc50f0f0101ce2c6859d0836006c3d980730f3d015600d801f093200dc02a806f81ee15ec3d1806f0f3d015600f8c7f00361ea46a3801b0f62126401b87a915f6194c0c0847107521e7a00fc58d003612640d4801f0b3a106c269805504ea0ab40af82b5009602dc2198295017213540f180bb881a0a7205cc0bb01e602e43f587ff07ca1f6205cc0b901771264287813100ae19a437b878b0f0a0dac6e7878e8173179c65380f30af602e40a081310b4e17ac6e487e10dfa1f1c0ab82bb0446105a05cc1871b9202e4035c59f00d502e62bd8d5b0ace35143f183a117a6014a05bc2750b1a167421c807180e203ec1c2819f1b5d015600f8055003616343c087a90b3a0ac43ce850f0302106c2bd836280ab006c3c0850f0b1a1e7c3d481810b3a106c0c386f9016e31fc02a81070f4603d450240b7830e006c3c0850f0b1a134c3d6859d083615ec3d284cd0b0a0c6c50b80b880e71e04287857b0b3e044402a8c7f0f49007e00f82b500361ea43d881810f3e1e0421783a918421a1432c8d10803f007c61e841b003606a42c68499000e138405b8275055a057c653804b03fe01cc21c829500ea114c242845905860b046318e0b1a020224057867b076d02de3d487b103020ea42598780812b0a54038c0711b5a33cc6d7407185360a640b180a6803f006c2bd8499003e0ab43d480370f621be43d9859f0f3e10bc105401f803606a42c6849900e21ea400f827502be03cc653859d0836012c27081ff00e610e4242807503a234fc05b837d0112025435e8d2312e501c600d81a90b1a15ec24c807104ea057c0798ca70b3a106c02584e103fe01cc21c848500ea074469f80b706fa022404a8dc90fbe0bb43e840b784da0eda044c1871b92014a03ac58d05360a6425e841280e709041c282e680e315ec24c80370f621be43ce807b0f3d01be17c810e80ab159c3d140518a0e143c3cc403b8076299c0908b3e8093163402482968077047c0958a52804b064c16e401b8b1a137c01280a1013e0274049807500de006c00b800b003201c400a849900aa2dd42ce84d717ce30fc5de8437062a01cc01d82af011202d404282cb088a001c23a80050bb900ee24c802500aa135c00a84df0032006c00b800b17ce16342ce843700e600ec0498c3f16ea027c31081c703f60144224813507b60a3a028c0250016015426f80150032135c00d801717ce16342ce843700e62dd402840738932002c00d8315002e0424049809f013a02845ba8bbd187e01cc5aa82fd01761b0408e864680ab135c012809d0b1a028400b800b00e2005424c80b700aa167458d82550212350422f40b7804a137c049801b002e002c00a8499020602f461e8a3918762ff461f80b7000d02f656c8024816f0c5435880b68177024c0058c3f013e005c0398b5505fa1b0405bc6a70d4502d66c98d0e80db10dc63b4025802a15ec24c84df004a01b45ba80b5187a31fc003841b15ca02ec05b83af0b42037c45740bb916e02de16683ae816b009403684d716ea137c00a857b15ca02d405d80b7028222740968896816f15ec0b488b91b0e22cc05b81250d16) (q (ReplayFast.packedGroup 6 0x14014c275002a1634030807104ea005414682b300ad00762b6807c800b012400e8033003a0adc2c680390b3a011426c806d003a00143d287ad0f621e7c3d1831b0052113c028807500e602d41608037089e11cc1be837501020e5c0574051800a1eb43d2831b0b0a00e403687a30b1a167420d82f118d500a600287a5007201b43d183c10f5a1e7c18d85850df2076c02284d90f62041c2c6859d083600743d9859f0a36304417882f500ea1e841578029037612a40288077057236b457c826109fe081403483ae80ef0abc14d829705020d440f1822d028e098c08d8a3680a31e940868d84805312b4014847d0aea01f421d853d010e01dc0b68be917062ce415181e88073011426c801d006616342ce801d008a00e403a848b011601446a8408b803a011401c8e11087100060008a37065e020e0a58b7702962b5c58640739b5a3664637406982520d4c3394039807201262688044807300143d687b100720124020c7a901ee1e7c1d48439187a01043d94039800a1eb43d8879f0f520ea42c68045003a01cc63f8d4700821ecc61e803907ea01a42a840238ae612242cc82050896008a03ac48b036212b2039c57319c202ca024c033003901160398005803a00cc26f80048073164c2538044800b1374002402781da15e2002c01d056e006400288bf00da22c41e084d711b616342ce841b17820f8c31b8641004e2cc42e64027803216342ce841b117e01b445883c117820f8c31b8c2511b633e446f4005803a0adc26e8005030e006446888df117e170c21280490b52135c1db85cd11b6133401c831b1769001626e801d0032234445f85c3084a012446885c311be001c1d484710caa189c45f8187187a10e426b839d0652236c082831b18322ed417880c1000a009c1d740498032238446888df08da19446128cf909ae236a01bc3710f410076041801d089200dc0418593003a167403a879f16ea1e9426887ad0f0213643d882690f46106c3d385a30091020e03a8037003a1ecc3c0806d09b2167c26887a30f62142c56e86a919f21eb203ac03700e700643d5403789ba00da02fc5130742131201bc01d16ea017c0398019006e137c26b88df117e22c403a85cd056216342ce841b0032202c46d88830b4a012203ac019014e237c2cf865b0146236a02fc4df00e6006401b801d0b1a167426b88df117e2f04053841b00be238445883c1029200642d184491195017e2cf868d0d2e017c2e08c2501de2732039c06d00390126285857d0d3a1914598404188d6107467c401d808200743cf87810f52016c3d88c3d08360ea40454041803a30f400c84dd00b6029c46f88d1000e106c405825f0ced007600c80750f56007463f84d10f52076c3cf878100b61ec43d983a90a1604943d6401d80ea1e0402d87b10f5200740ed8d470a1601cc3d9401d803201d43d584d100b6012403a80190f56007402080828117142c12f85528107163402d8075009200643d58083011600643d5808f0aee09fc1f8836d0a61023e1b7845c8107109c041408b8b1a01442568055190615dc0544041811e03e456f85e308b900762c68487003a01442ce401d890e00742c680291906022c04280408117065422a401d8b1a007422a84e680eb137426b805b0092006446880a70562022a02dc01909be13643d5404981221344024809109ba1ea2024c0a50f661be43d8859f0f02142c0248c7f03b61e7c07b820a8093029437c817f014a1ec40248187054210e450e80748093163422e805b0796012403e8d388093163402d8048815311a410240a589ba024600c87ab11a2135c00c80a70b86061c052809118fe00dc0838bc1140a02a4293842b1166042c4e840a98e42237c1058894812309f400c85c3030e163410980a9015a163404840ad8b3e285c0a088e70636279a054ca1511b622fc18d8894814f202c28588de814b00642e180a50432030c21788e11016237c15d80bc814b0064045409199c62dea045c8e1112a237c46d888307520aec154406f891a309c37440678fb6053438140518b1a011618683e9060a07b201bc57d116100860ff8240803f0f2407080448037165c06b4019803e005c005801900361264010803717fe036a01bc58d19aa1b1c63f80a1013a117a010c01f00361ada00fc01f0b1a167421b841b16ea006c24c802109a601843d1879f0f5a1e9401b82f907820c6c2c2863d0c6e18a432083410242100201bcce50f490086010858d003e167421b8b7500361264270806708920acc20d857b00a20ad4156803700dd01ae2c684b90986098201bc06b006d01be3f8878b0dfe05ec12f87c90b4a00b420b8513057234643f94067803e16342ce801b004210dc20d87b10f461e7c05284490f6500de2b386fd03121f52010c58d003e167421b8b750036126401b84d300420186159806e8043007c5ba801b0b1a00dc26980610042167420d87a70f3e1eb417c83e10c6e1e943208c7880c316342ce843700361e8a01bc01f003600dc159858d0b3a1264270843708360ad402882ad00c21fc43fd87051b9e1f32030c58d0b3a10dc13a849916ea0ad4156841b0af601840108067000e0be41f0863d0cca129466081a908fa057c2bc80e503fe0f6a033c0b10ace052407a86fc80c31fa437f87e70f920f1420a4037803e16342ce8499003610dc20d857b0f4e) (ReplayFast.packedGroup 6 0x540068ca716ea37ac13484490002003c270801b002215d4246848f056a09141964011800e000400a84e1089a09a4009803900aa30f42c3800d194e00445ba841b08920ad414a85e70d1e00fc2e88e0b064a008c4a8805f0cd1003e00a8007001a000413580390b0e2dd41348449001e0a1c0728142801f001c5ba84d1099a30f423a8015001a329c2538473028900360038b751bd630f4000801508ea0034007828d09c215d40108a40801b001c61e847516ea37ac6528a40800f30f4001801709a2001c0068001002a015415683a9083600543df87b50af6141c1d582b50df5005e000801509c20ad400b402384d603c402a825f0f05005e0018029187a005c2ba8021030e290414480310959008600a801d97d632942564017802a30f400082b304d6005c21c84cd003a0a340aa8ca707de0edc0258038803b161c0d981bd095215e451c80b2802f005400082b3000600a40068c3d083610cc229801d051a329c00b401d8b0e12a42028578802f061c02a80391b9229041d480f308e2194c32b86390b8230840244011802a0ab400b400d802a000c3de4001803a329400683a1003a134c01b82ad005a2c0400a802119d2326c0298beb194e018c03282b5051a004404b809b036a00bc1938ced0002008a01bc015008900a616c8c3c80370c3c00d401d856a136461e803b006e015c02c803b055a30f4016802907de0072014c00d07422c0426c803b05e200a400a87ed054e1fba01bc4d9007630f421a8433006d00ee156800d074230f4029803b000600b40a284750097061c0a2403b89a6187c61e4029987a134c30f83dd09b230f42c38029009600ec5ba80599bd60164185404b84ea0914532815e80770f7426c8029006f332461e8003006e0072016c55718de092c016402989a6014c00184d900522dd400a87bf0f82016c3dd4029802a00341d0808900a500360068555187a31bc0bb84d909a6161c00a8c9f1bce00a416c803b056a012c5204029802a09d40148405081a086a01dc00d187a155416c801509a6379c6378177193e11cc30f84d900a629043df85df05f2010415a8c7f0566372401d4061856a061a011c0230e590036001801500c2326c653806319d20ab400682b51bda020c37d406180a630f403084d30c3e000c16c806708ea1772033c2b5030e1772030c00309b230f400a8beb05b201846648037031d018661e801517d60fbc0c7405d8846037a019c03307ed016e20f8c5a80771e0c0c38de102020a2c07583ef0bba0ccc2ac807f00760484519822314d1015e269802880ab000c3e1405389b2001a028c47f0a0e146c35486ab0d5a198433685c10be22a84197854c809f000c43640498f1e2d1c3c540458c0a329c0af40438f86005443a404180061ee201ec0f510d100e600187b6806f010c5ef8d648067041c08180e707e100c62ba857107de1a3a016c5870d3216da015c00310cd009e15a82b301a9009600181790042329c05f402180ca018c04b800d0225007e08c8117012e2ca200bc1e5002d003e15984d309a20ad4156801f08a6003c61e8b75003b0b641bf400f84ca11640038cad1bce018c0328beb06fa003c00680110132025c00e80cf06b608440898c6f0c26144c26089510002008c3aa87590af6008200fc2b5003e134400382ad187a0a3416c843904f611d42248147148232b46f38beb1912000437d40238d3604741244021805a1c2200fcc3d009a09a416c8382803b026404b82c4803317bc3e24017852631ba009c57b0afa1fb2005c32b0652026c2914005804a0ca2001c00b00061344002400384ea005400180a1013e0274049801717761a7c0e98593187a02ec1ca400b800a1344001805b000a0a7c050809f013a024c2a080130f5a09bc3d8800b16ea1ea40c583bb0f3e0ea400c8515075d006660182d5177d002e001805b00261ec43d6809300160174050809d013e2eec00b8bbd016a021400e8d39059630f451c810906160102009c4dd000b000c00c86cf002a1aea001c0050026000c2cc859d004212f42028bfa80270014001859904ea167405d8005000616640098023056a31fc14a80150b3a09d400f402384ea005414681b3037a008c1554013800616642ce80130043000c2cc800504ea02ea009c0030b32004c63f859d000a00540018275056a0a5400fcdad009d004e0018599000a09d400a8019056a0ab414682b3003e070c5ba859d030e18146788013053a00c42048411005600f403340138032001400a8275051a181415a800316ea061c2cc859d055a0714642803d037e00c420880668007000c269801309a2000a00dc2430bbd004e00282b5000a000c2cb8275004e30f4009801b004207fc25e84390af211246224013804e00640028015000609d40358c6f0582001c1568c3d0b2e0a341598209194a089c0e18daf0026071425e84c7007a15e4046837b0b5600cc036844907b500ce2e1818700a5009e00c80050006165c13a802701e6006c01082b3002a1fb4156859d015612f4037841b0af214141df81488043000c0028275003607740104027800a0054001859704ea0ab414682b3041236bc0ef8dc302b9000e00282b50066001401380150b1a000c13a8094804f1634019800504ea005414684a900aa098464280268007005403680b70b1a09d414681b3037a000c21e859c8067))) (q (ReplayFast.packedGroup 4 0x4c01280611681004e0078009025e139413b818701fe10e2004c00f00060004280800300122dd400a828b001b003400f816701a500362728431017d002e08b8de104f60a32004c003055a0004163801116ea002421b8537001a04ba004c003055a000400a80190022000c1568001058e2dd400582b50011002e0c2828c801300540088003055a00041638b751bc200241318015052a000416382b3001632ac1088aeb0f05004600a800300020ab41638605194e326c5f58047051a06d40268575003a00641218078801f0ab4006c0030002005400c400b802a009a004c01904ed001e0008500800b000c00687130f36137c26e817b0056010c43785070af60014027807b075210bc43284b3055e2012002c003001a1e6c01584dd10de137c021850709ae21c4003800b086e2dd429b886b000a0022005c00b001b000c3cd84df09ae1374015804310e221bc283857b001a30f420d82b110ca1694007813310d1003e0018c7f04d221ac02e804e801b000c43b805119f1002e001879b0e26137c26b84dd02f600ac021887110de141c23f857b000e002c61e887702763304178800c800f21a400383e48017106c4388433086e21ac0058187009e0c6c50b8cfc801b0fdc01a8032800f00f438940018006003414582b3000e30f42c382ad08ea) (q (ReplayFast.packedGroup 1 0x10ac15a8dc9030e2ea400882d904ed001e0038013001e00546f0800d0015004e0078009000200543de8013023e048c3dd85af0f89004e0078009002a) (ReplayFast.packedGroup 0 0x140018001055a0b1c0038c7f001e002400a80410f7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20737 : (runProg 6 (evenMask 217) (s20737,get4 s20737 0) p20737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h111 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s20737 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5175 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1028,Z6029,Z1028,Z1028⟩,⟨Z2213,Z7719,Z2213,Z2213⟩,Z3524⟩,⟨⟨Z289,(R Z5333 u26 26),Z289,Z289⟩,⟨(R u121 Z1277 121),Z6818,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),Z3829⟩,⟨⟨Z486,(R (R Z5447 u27 27) u100 100),Z486,Z486⟩,⟨Z1743,Z7047,Z1743,Z1743⟩,(R u62 Z2777 62),(R Z4914 u20 20)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z5674 u100 100),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u7 Z1981 7),Z7364,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3029 57),(R (R Z5057 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5232,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z6569,Z1082,Z1082⟩,(R u12 Z2246 12),Z3645⟩,⟨⟨(R u71 Z326 71),(R Z5364 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z6869,Z1461,Z1461⟩,(R Z2584 u52 52),Z3878⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5495 u27 27),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1791,Z7107,Z1791,Z1791⟩,Z2839,(R Z4946 u26 26)⟩,⟨⟨(R u65 Z853 65),(R Z5702 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z7453,Z2030,Z2030⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5077 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z6731,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2319 u46 46) u47 47),Z3716⟩,⟨⟨(R u7 Z342 7),(R Z5385 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1597,Z6903,Z1597,Z1597⟩,(R u116 Z2645 116),(R (R Z4265 u26 26) u100 100)⟩,⟨⟨Z644,Z5541,Z644,Z644⟩,⟨(R Z1842 u52 52),Z7193,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2874,(R Z4992 u100 100)⟩,⟨⟨Z912,Z5747,Z912,Z912⟩,⟨(R u57 Z2086 57),Z7495,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3335,(R (R Z5097 u20 20) u27 27)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5303,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u32 Z1202 32),Z6763,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u111 Z2450 111),Z3776⟩,⟨⟨(R u65 Z415 65),(R Z5407 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),Z6940,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R Z2715 u100 100) 116),(R Z4358 u27 27)⟩,⟨⟨(R Z700 u110 110),(R Z5653 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1922,Z7265,Z1922,Z1922⟩,(R u57 Z2941 57),Z5018⟩,⟨⟨Z964,Z5799,Z964,Z964⟩,⟨(R Z2157 u46 46),Z7652,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3443,(R (R Z5137 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5200 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,Z6151,Z1049,Z1049⟩,⟨Z2219,Z7772,Z2219,Z2219⟩,Z3589⟩,⟨⟨Z297,(R Z5339 u26 26),Z297,Z297⟩,⟨Z1322,Z6833,Z1322,Z1322⟩,(R u121 Z2541 121),Z3837⟩,⟨⟨(R Z490 u76 76),(R (R Z5453 u27 27) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1756,Z7061,Z1756,Z1756⟩,(R u62 Z2786 62),Z4926⟩,⟨⟨(R Z808 u96 96),(R Z5683 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1993 7),Z7400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u124 (R u121 Z3046 121) 124),(R Z5062 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5249 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1110 94),Z6603,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2253,Z3656⟩,⟨⟨(R u71 Z330 71),(R Z5372 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1475 94),Z6886,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u116 Z2590 116),Z3882⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5521 u100 100),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1815 u100 100),Z7122,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2852,(R Z4952 u27 27)⟩,⟨⟨Z864,Z5711,Z864,Z864⟩,⟨Z2047,Z7457,Z2047,Z2047⟩,Z3211,(R (R Z5081 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5274,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z6740,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u111 Z2430 111),Z3735⟩,⟨⟨(R u71 Z362 71),(R Z5390 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1602 u96 96),Z6911,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2651,(R Z4278 u26 26)⟩,⟨⟨Z652,Z5550,Z652,Z652⟩,⟨Z1885,Z7197,Z1885,Z1885⟩,Z2878,(R Z4996 u100 100)⟩,⟨⟨Z916,Z5768,Z916,Z916⟩,⟨(R u121 Z2112 121),Z7516,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3359,(R Z5105 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5317 u26 26) u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u96 96),Z6782,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2454,Z3784⟩,⟨⟨(R u65 Z424 65),(R Z5412 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),Z6965,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2740,(R Z4469 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5658 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,Z7274,Z1928,Z1928⟩,(R u57 Z2947 57),Z5033⟩,⟨⟨Z997,Z5817,Z997,Z997⟩,⟨Z2164,Z7672,Z2164,Z2164⟩,Z3456,(R Z5149 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5208 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,Z6313,Z1070,Z1070⟩,⟨Z2224,Z7783,Z2224,Z2224⟩,Z3610⟩,⟨⟨(R u7 Z317 7),(R (R Z5355 u26 26) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,Z6850,Z1384,Z1384⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨Z535,(R Z5467 u27 27),Z535,Z535⟩,⟨(R Z1760 u100 100),Z7073,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 Z2792 62),Z4934⟩,⟨⟨(R u1 Z817 1),(R Z5690 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7417,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z3056 121),(R Z5066 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5253 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z6715,Z1129,Z1129⟩,Z2269,Z3675⟩,⟨⟨Z334,(R Z5376 u26 26),Z334,Z334⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6890,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2630,(R Z4060 u26 26)⟩,⟨⟨Z599,(R Z5526 u100 100),Z599,Z599⟩,⟨Z1820,Z7145,Z1820,Z1820⟩,Z2856,(R Z4960 u27 27)⟩,⟨⟨Z897,Z5725,Z897,Z897⟩,⟨Z2071,Z7467,Z2071,Z2071⟩,(R u111 Z3254 111),(R (R Z5085 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5285,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z6749,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u111 Z2438 111),Z3758⟩,⟨⟨(R u71 Z366 71),(R Z5397 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6924,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u124 (R u116 Z2694 116) 124),(R Z4294 u26 26)⟩,⟨⟨Z663,Z5562,Z663,Z663⟩,⟨Z1902,Z7221,Z1902,Z1902⟩,(R Z2902 u64 64),Z5002⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5776,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u121 Z2121 121),Z7572,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3378,(R (R Z5127 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5322 u26 26) u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1234 u96 96),Z6787,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2480 u46 46) u64 64),Z3801⟩,⟨⟨Z436,(R Z5422 u27 27),Z436,Z436⟩,⟨Z1712,Z6986,Z1712,Z1712⟩,Z2758,(R Z4475 u100 100)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5664 u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1950 u46 46),Z7299,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2957 121),Z5039⟩,⟨⟨(R u116 Z1006 116),Z5842,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7698,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3500,(R Z5154 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z6329,Z1075,Z1075⟩,(R u111 Z2234 111),Z3618⟩,⟨⟨(R u71 Z321 71),(R (R Z5359 u26 26) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1389 u92 92),Z6856,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2560,Z3874⟩,⟨⟨(R Z544 u76 76),(R Z5488 u27 27),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1764 u100 100),Z7077,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2828,(R Z4941 u26 26)⟩,⟨⟨(R u65 Z845 65),(R Z5697 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),Z7435,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121),(R Z5070 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5260,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z6720,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2290 u76 76) u100 100),Z3708⟩,⟨⟨(R u7 Z338 7),(R Z5381 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z6895,Z1553,Z1553⟩,(R u116 Z2640 116),(R (R Z4130 u20 20) u27 27)⟩,⟨⟨Z620,(R Z5531 u100 100),Z620,Z620⟩,⟨Z1829,Z7157,Z1829,Z1829⟩,Z2865,Z4971⟩,⟨⟨Z905,Z5739,Z905,Z905⟩,⟨(R Z2079 u100 100),Z7474,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318,(R (R Z5092 u20 20) u27 27)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5293,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z6757,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u111 Z2444 111),Z3762⟩,⟨⟨(R u71 Z370 71),(R Z5402 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),Z6935,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 (R u116 Z2703 116) 124),(R Z4334 u27 27)⟩,⟨⟨(R u94 Z684 94),Z5574,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1914,Z7242,Z1914,Z1914⟩,(R u116 Z2923 116),Z5009⟩,⟨⟨Z948,Z5782,Z948,Z948⟩,⟨(R u121 Z2128 121),Z7618,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386,(R (R Z5131 u20 20) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5328 u26 26) u100 100),Z267,Z267⟩,⟨(R u121 Z1270 121),Z6794,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2498,Z3824⟩,⟨⟨Z473,(R Z5427 u27 27),Z473,Z473⟩,⟨Z1726,Z7022,Z1726,Z1726⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4905 u20 20) u26 26)⟩,⟨⟨Z758,(R Z5668 u100 100),Z758,Z758⟩,⟨(R (R Z1974 u110 110) u118 118),Z7314,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5046⟩,⟨⟨(R u116 Z1015 116),Z5857,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2189,Z7706,Z2189,Z2189⟩,Z3517,(R Z5160 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5177 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z6067,Z1032,Z1032⟩,⟨(R Z2214 u47 47),Z7726,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3531⟩,⟨⟨Z292,(R Z5334 u26 26),Z292,Z292⟩,⟨Z1282,Z6823,Z1282,Z1282⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨(R Z487 u76 76),(R (R Z5448 u27 27) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1744,Z7048,Z1744,Z1744⟩,(R u62 Z2780 62),(R Z4915 u20 20)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5676 u100 100),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u7 Z1984 7),Z7382,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3030 57),(R (R Z5058 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z6581,Z1088,Z1088⟩,Z2247,Z3649⟩,⟨⟨(R u71 Z327 71),(R Z5366 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,Z6870,Z1464,Z1464⟩,Z2585,Z3879⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5496 u27 27),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1802,Z7112,Z1802,Z1802⟩,Z2848,(R Z4947 u26 26)⟩,⟨⟨(R u65 Z854 65),(R Z5704 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2041,Z7454,Z2041,Z2041⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5078 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5271,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z6732,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u111 Z2332 111),Z3719⟩,⟨⟨(R u7 Z343 7),(R Z5386 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1598,Z6905,Z1598,Z1598⟩,(R u116 Z2646 116),(R (R Z4266 u26 26) u100 100)⟩,⟨⟨Z646,Z5543,Z646,Z646⟩,⟨(R Z1844 u52 52),Z7194,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2875,(R Z4993 u100 100)⟩,⟨⟨Z913,Z5754,Z913,Z913⟩,⟨(R u57 Z2089 57),Z7503,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,(R (R Z5099 u20 20) u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5307,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1205 u20 20),Z6764,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u111 Z2451 111),Z3778⟩,⟨⟨(R u65 Z418 65),(R Z5408 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z6941,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,(R Z4366 u27 27)⟩,⟨⟨(R u7 Z707 7),(R Z5655 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1923,Z7266,Z1923,Z1923⟩,(R u57 Z2942 57),Z5020⟩,⟨⟨Z966,Z5802,Z966,Z966⟩,⟨(R Z2159 u46 46),Z7654,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3446,(R Z5138 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5202 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z6215,Z1053,Z1053⟩,⟨(R u111 Z2220 111),Z7777,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3591⟩,⟨⟨Z298,(R (R Z5352 u26 26) u100 100),Z298,Z298⟩,⟨(R u94 Z1331 94),Z6834,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u121 Z2542 121),Z3839⟩,⟨⟨(R Z492 u76 76),(R Z5454 u27 27),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1757,Z7062,Z1757,Z1757⟩,(R u62 Z2787 62),Z4927⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5684 u100 100),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1996 7),Z7404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u124 (R u121 Z3047 121) 124),(R Z5063 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5250 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1116 94),Z6609,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u12 Z2255 12),Z3658⟩,⟨⟨(R u71 Z331 71),(R Z5373 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1499 u125 125),Z6887,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2596,Z3883⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5522 u100 100),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R Z1816 u100 100),Z7137,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2853,(R (R Z4954 u27 27) u100 100)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5712,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2053,Z7460,Z2053,Z2053⟩,(R (R Z3232 u47 47) u64 64),(R (R Z5082 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5276,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z6741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u111 Z2433 111),Z3737⟩,⟨⟨(R u71 Z363 71),(R Z5391 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1603 u96 96),Z6912,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2655,(R Z4286 u26 26)⟩,⟨⟨Z653,Z5558,Z653,Z653⟩,⟨Z1894,Z7198,Z1894,Z1894⟩,Z2888,(R Z4997 u100 100)⟩,⟨⟨Z917,Z5771,Z917,Z917⟩,⟨(R u121 Z2115 121),Z7531,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372,(R Z5108 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5318 u26 26) u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1230 u96 96),Z6784,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3786⟩,⟨⟨(R u65 Z427 65),(R Z5416 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),Z6973,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2741,(R Z4471 u100 100)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5659 u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1931,Z7278,Z1931,Z1931⟩,(R u57 Z2948 57),Z5036⟩,⟨⟨(R u116 Z1000 116),Z5825,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2166,Z7673,Z2166,Z2166⟩,Z3458,(R Z5150 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5210 u27 27) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,Z6315,Z1072,Z1072⟩,⟨Z2225,Z7787,Z2225,Z2225⟩,Z3613⟩,⟨⟨(R u71 Z318 71),(R (R Z5356 u26 26) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,Z6851,Z1386,Z1386⟩,(R u121 Z2550 121),Z3866⟩,⟨⟨(R Z540 u76 76),(R Z5472 u27 27),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1761 u100 100),Z7074,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2825,(R (R Z4937 u26 26) u27 27)⟩,⟨⟨(R u1 Z823 1),(R Z5693 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),Z7425,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3057 121),(R Z5067 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5254 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z6716,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u124 Z2271 124),Z3677⟩,⟨⟨(R u7 Z335 7),(R Z5377 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6892,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2632,(R Z4076 u100 100)⟩,⟨⟨Z609,(R Z5527 u100 100),Z609,Z609⟩,⟨Z1822,Z7146,Z1822,Z1822⟩,Z2859,(R Z4963 u27 27)⟩,⟨⟨Z899,Z5726,Z899,Z899⟩,⟨Z2072,Z7468,Z2072,Z2072⟩,Z3255,(R (R Z5087 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5286,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z6750,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u111 Z2439 111),Z3759⟩,⟨⟨(R u71 Z367 71),(R Z5398 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1614 32),Z6925,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u124 (R u116 Z2697 116) 124),(R Z4302 u26 26)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5563,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1903,Z7227,Z1903,Z1903⟩,(R (R Z2904 u52 52) u64 64),Z5005⟩,⟨⟨(R Z943 u27 27),Z5778,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2123 121),Z7582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3380,(R (R Z5128 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5323 u26 26) u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z6788,Z1235,Z1235⟩,(R u111 Z2485 111),Z3806⟩,⟨⟨Z440,(R Z5423 u27 27),Z440,Z440⟩,⟨Z1720,Z7001,Z1720,Z1720⟩,Z2761,(R Z4484 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5665 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,Z7300,Z1951,Z1951⟩,(R u121 Z2961 121),Z5041⟩,⟨⟨Z1008,Z5843,Z1008,Z1008⟩,⟨(R (R Z2185 u110 110) u122 122),Z7699,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3501,(R Z5156 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5225,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6331,Z1076,Z1076⟩,Z2242,Z3619⟩,⟨⟨(R u71 Z322 71),(R (R Z5360 u26 26) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1390 u92 92),Z6857,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2570,Z3875⟩,⟨⟨(R u12 Z547 12),(R Z5490 u27 27),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1773,Z7084,Z1773,Z1773⟩,Z2830,(R Z4942 u26 26)⟩,⟨⟨(R u65 Z847 65),(R Z5698 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7436,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u124 (R u116 Z3105 116) 124),(R (R (R Z5073 u20 20) u26 26) u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5262,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z6723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,Z3710⟩,⟨⟨(R u7 Z339 7),(R Z5382 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1557 32),Z6896,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u116 Z2642 116),(R Z4168 u20 20)⟩,⟨⟨Z625,Z5534,Z625,Z625⟩,⟨Z1831,Z7158,Z1831,Z1831⟩,Z2866,Z4972⟩,⟨⟨Z909,Z5740,Z909,Z909⟩,⟨(R Z2081 u100 100),Z7475,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3319,(R (R Z5093 u20 20) u27 27)⟩⟩,⟨⟨⟨Z179,Z5295,Z179,Z179⟩,⟨Z1177,Z6758,Z1177,Z1177⟩,(R u111 Z2446 111),Z3763⟩,⟨⟨Z386,(R Z5403 u26 26),Z386,Z386⟩,⟨(R u1 Z1672 1),Z6937,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2705 116),(R Z4342 u27 27)⟩,⟨⟨Z689,Z5576,Z689,Z689⟩,⟨Z1919,Z7259,Z1919,Z1919⟩,(R (R Z2928 u118 118) u128 128),Z5012⟩,⟨⟨Z952,Z5783,Z952,Z952⟩,⟨Z2131,Z7619,Z2131,Z2131⟩,Z3388,(R (R Z5132 u20 20) u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5329 u26 26),Z268,Z268⟩,⟨(R u121 Z1271 121),Z6795,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2506 u110 110) u128 128),Z3826⟩,⟨⟨Z476,(R Z5430 u27 27),Z476,Z476⟩,⟨Z1729,Z7023,Z1729,Z1729⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4906 u20 20) u27 27)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z5669 u100 100),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7326,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62),Z5047⟩,⟨⟨(R Z1017 u92 92),Z5863,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2198,Z7707,Z2198,Z2198⟩,Z3519,(R Z5169 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5193 u26 26) u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,Z6111,Z1041,Z1041⟩,⟨(R u111 Z2216 111),Z7769,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3546⟩,⟨⟨Z294,(R Z5336 u26 26),Z294,Z294⟩,⟨(R u94 Z1319 94),Z6831,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u121 Z2535 121),Z3831⟩,⟨⟨(R Z488 u76 76),(R (R Z5449 u27 27) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1746,Z7059,Z1746,Z1746⟩,(R u62 Z2781 62),(R Z4918 u20 20)⟩,⟨⟨(R Z806 u76 76),(R Z5681 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1987 7),Z7383,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57),(R Z5059 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5247 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u30 30),Z6585,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u12 Z2249 12),Z3653⟩,⟨⟨(R u71 Z328 71),(R Z5368 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1469 u30 30),Z6884,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2586 u52 52),Z3880⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5498 u27 27),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R Z1813 u100 100),Z7113,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2849,(R Z4948 u26 26)⟩,⟨⟨(R u65 Z856 65),(R Z5706 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2042,Z7455,Z2042,Z2042⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5079 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5272,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z6733,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2346 u110 110) u125 125),Z3722⟩,⟨⟨(R u7 Z344 7),(R Z5387 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1600 u96 96),Z6906,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u116 Z2647 116),(R Z4274 u26 26)⟩,⟨⟨Z649,Z5545,Z649,Z649⟩,⟨Z1871,Z7195,Z1871,Z1871⟩,Z2876,(R Z4994 u100 100)⟩,⟨⟨Z914,Z5755,Z914,Z914⟩,⟨(R u57 Z2095 57),Z7506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,(R (R Z5101 u20 20) u27 27)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5313 u26 26) u27 27),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1209,Z6773,Z1209,Z1209⟩,(R u111 Z2452 111),Z3780⟩,⟨⟨(R u65 Z421 65),(R Z5409 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),Z6950,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2729,(R Z4376 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5656 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,Z7267,Z1924,Z1924⟩,(R u57 Z2943 57),Z5026⟩,⟨⟨Z968,Z5804,Z968,Z968⟩,⟨(R Z2161 u46 46),Z7659,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3452,(R Z5142 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5204 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1062,Z6305,Z1062,Z1062⟩,⟨(R u111 Z2222 111),Z7778,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3593⟩,⟨⟨(R u7 Z304 7),(R (R Z5353 u26 26) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6848,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u121 Z2544 121),Z3840⟩,⟨⟨Z493,(R Z5458 u27 27),Z493,Z493⟩,⟨Z1758,Z7063,Z1758,Z1758⟩,(R u62 Z2789 62),Z4930⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5687 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u71 Z2007 71),Z7405,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u124 (R u121 Z3048 121) 124),(R Z5064 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5251 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1119 94),Z6611,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u12 Z2257 12),Z3663⟩,⟨⟨(R u71 Z332 71),(R Z5374 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6888,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2611 u118 118) u122 122),Z3884⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5524 u100 100),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1817,Z7139,Z1817,Z1817⟩,Z2854,(R Z4955 u27 27)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5713,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2058,Z7461,Z2058,Z2058⟩,(R Z3233 u64 64),(R (R Z5083 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5279,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z6742,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u111 Z2435 111),Z3739⟩,⟨⟨(R u71 Z364 71),(R Z5392 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1604 u96 96),Z6920,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2656,(R Z4290 u26 26)⟩,⟨⟨Z654,Z5560,Z654,Z654⟩,⟨Z1897,Z7203,Z1897,Z1897⟩,(R (R Z2899 u52 52) u64 64),(R Z4998 u100 100)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5774,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 Z2117 121),Z7533,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,(R Z5112 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5320 u26 26) u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1232 u96 96),Z6785,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3787⟩,⟨⟨(R u65 Z428 65),(R (R Z5419 u27 27) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z6976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2744,(R Z4472 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5660 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,Z7296,Z1937,Z1937⟩,(R u121 Z2955 121),Z5037⟩,⟨⟨Z1002,Z5827,Z1002,Z1002⟩,⟨Z2171,Z7674,Z2171,Z2171⟩,Z3491,(R Z5151 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5221 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1073,Z6321,Z1073,Z1073⟩,⟨(R u111 Z2226 111),Z7793,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3615⟩,⟨⟨(R u71 Z319 71),(R (R Z5357 u26 26) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1387,Z6852,Z1387,Z1387⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨(R Z541 u76 76),(R Z5475 u27 27),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1762 u100 100),Z7075,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2826,(R Z4938 u26 26)⟩,⟨⟨(R u65 Z840 65),(R Z5694 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),Z7428,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121),(R Z5068 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5255 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z6717,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u124 Z2274 124),Z3696⟩,⟨⟨(R u7 Z336 7),(R Z5378 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6893,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R Z2634 u52 52),(R (R Z4126 u20 20) u26 26)⟩,⟨⟨Z615,(R Z5528 u100 100),Z615,Z615⟩,⟨Z1825,Z7147,Z1825,Z1825⟩,Z2860,(R Z4965 u27 27)⟩,⟨⟨Z902,Z5732,Z902,Z902⟩,⟨Z2076,Z7469,Z2076,Z2076⟩,(R u111 Z3257 111),(R (R Z5088 u20 20) u27 27)⟩⟩,⟨⟨⟨Z141,Z5289,Z141,Z141⟩,⟨(R u71 Z1172 71),Z6755,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u111 Z2440 111),Z3760⟩,⟨⟨(R u71 Z368 71),(R Z5399 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6926,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u116 Z2699 116),(R (R Z4322 u27 27) u100 100)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5565,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1905,Z7232,Z1905,Z1905⟩,(R u116 Z2910 116),Z5006⟩,⟨⟨Z944,Z5779,Z944,Z944⟩,⟨(R u121 Z2125 121),Z7599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384,(R (R Z5129 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5324 u26 26) u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),Z6789,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u111 Z2487 111),Z3818⟩,⟨⟨(R u12 Z453 12),(R Z5425 u27 27),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1723,Z7003,Z1723,Z1723⟩,(R (R Z2766 u118 118) u125 125),(R Z4500 u100 100)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5666 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7301,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2962 121),Z5042⟩,⟨⟨(R u116 Z1009 116),Z5844,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7704,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3503,(R Z5157 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6333,Z1077,Z1077⟩,Z2243,Z3620⟩,⟨⟨(R u71 Z324 71),(R (R Z5362 u26 26) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1391 u92 92),Z6858,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2581 u52 52),Z3876⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5493 u27 27),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1788,Z7089,Z1788,Z1788⟩,Z2832,(R Z4944 u26 26)⟩,⟨⟨(R u65 Z849 65),(R Z5699 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),Z7438,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R Z5074 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z6725,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2316 u46 46) u47 47),Z3712⟩,⟨⟨(R u7 Z340 7),(R Z5383 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u27 27),Z6897,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u116 Z2643 116),(R Z4208 u100 100)⟩,⟨⟨Z632,Z5536,Z632,Z632⟩,⟨Z1833,Z7182,Z1833,Z1833⟩,Z2872,Z4978⟩,⟨⟨Z910,Z5743,Z910,Z910⟩,⟨(R Z2082 u100 100),Z7478,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3321,(R (R Z5095 u20 20) u27 27)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5299,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 Z1191 32),Z6759,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u111 Z2448 111),Z3764⟩,⟨⟨Z387,(R Z5404 u26 26),Z387,Z387⟩,⟨(R u65 Z1689 65),Z6938,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 (R u116 Z2707 116) 124),(R Z4346 u27 27)⟩,⟨⟨(R u94 Z690 94),Z5581,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1920,Z7261,Z1920,Z1920⟩,(R u57 Z2936 57),Z5015⟩,⟨⟨Z958,Z5785,Z958,Z958⟩,⟨Z2136,Z7634,Z2136,Z2136⟩,Z3390,(R (R Z5133 u20 20) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5330 u26 26),Z269,Z269⟩,⟨(R u121 Z1274 121),Z6800,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2507,Z3827⟩,⟨⟨Z484,(R (R Z5443 u27 27) u100 100),Z484,Z484⟩,⟨Z1731,Z7038,Z1731,Z1731⟩,(R Z2771 u125 125),(R (R Z4909 u20 20) u100 100)⟩,⟨⟨(R u12 Z771 12),(R Z5671 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7337,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z2971 57) 62),Z5048⟩,⟨⟨Z1023,Z5870,Z1023,Z1023⟩,⟨(R Z2210 u47 47),Z7713,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3521,(R Z5171 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5196 u26 26) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z6143,Z1046,Z1046⟩,⟨Z2217,Z7771,Z2217,Z2217⟩,Z3550⟩,⟨⟨Z295,(R Z5337 u26 26),Z295,Z295⟩,⟨(R u94 Z1320 94),Z6832,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u121 Z2538 121),Z3833⟩,⟨⟨(R Z489 u76 76),(R (R Z5451 u27 27) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1755,Z7060,Z1755,Z1755⟩,(R u62 Z2783 62),(R Z4925 u100 100)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5682 u100 100),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u7 Z1990 7),Z7384,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u124 (R u121 Z3045 121) 124),(R (R Z5061 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5248 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1107 94),Z6597,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u12 Z2251 12),Z3654⟩,⟨⟨(R u71 Z329 71),(R Z5370 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),Z6885,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u116 Z2589 116),Z3881⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5502 u27 27),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R Z1814 u100 100),Z7117,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2851,(R Z4949 u26 26)⟩,⟨⟨Z859,Z5710,Z859,Z859⟩,⟨Z2044,Z7456,Z2044,Z2044⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5080 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5273,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z6739,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u111 Z2428 111),Z3733⟩,⟨⟨(R u71 Z361 71),(R Z5389 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1601 u96 96),Z6909,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u116 Z2649 116),(R Z4276 u26 26)⟩,⟨⟨Z650,Z5548,Z650,Z650⟩,⟨Z1879,Z7196,Z1879,Z1879⟩,Z2877,(R Z4995 u100 100)⟩,⟨⟨Z915,Z5765,Z915,Z915⟩,⟨(R u57 Z2100 57),Z7513,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357,(R (R Z5103 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1220,Z6779,Z1220,Z1220⟩,(R u111 Z2453 111),Z3782⟩,⟨⟨(R u65 Z422 65),(R Z5411 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),Z6953,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2735,Z4408⟩,⟨⟨(R u71 Z736 71),(R Z5657 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1925,Z7273,Z1925,Z1925⟩,(R u57 Z2945 57),Z5030⟩,⟨⟨Z969,Z5806,Z969,Z969⟩,⟨(R Z2162 u46 46),Z7661,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3454,(R Z5148 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5205 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,Z6307,Z1067,Z1067⟩,⟨Z2223,Z7782,Z2223,Z2223⟩,Z3595⟩,⟨⟨(R u7 Z306 7),(R (R Z5354 u26 26) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,Z6849,Z1378,Z1378⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨Z531,(R Z5461 u27 27),Z531,Z531⟩,⟨(R Z1759 u100 100),Z7071,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 Z2790 62),Z4931⟩,⟨⟨(R u1 Z814 1),(R Z5689 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z7410,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3055 121),(R Z5065 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5252 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1125 u118 118),Z6713,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u12 Z2260 12),Z3670⟩,⟨⟨(R u71 Z333 71),(R Z5375 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6889,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2613,Z3885⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5525 u100 100),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1819,Z7144,Z1819,Z1819⟩,Z2855,(R Z4959 u27 27)⟩,⟨⟨Z892,Z5714,Z892,Z892⟩,⟨Z2070,Z7463,Z2070,Z2070⟩,(R (R Z3234 u47 47) u64 64),(R (R Z5084 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5282,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z6743,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u111 Z2437 111),Z3756⟩,⟨⟨(R u71 Z365 71),(R Z5394 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6923,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2665,(R Z4292 u26 26)⟩,⟨⟨Z657,Z5561,Z657,Z657⟩,⟨Z1900,Z7204,Z1900,Z1900⟩,(R (R Z2900 u52 52) u64 64),(R Z4999 u100 100)⟩,⟨⟨(R Z940 u20 20),Z5775,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2119 121),Z7538,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375,(R Z5114 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5321 u26 26) u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1233 u96 96),Z6786,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3789⟩,⟨⟨(R u65 Z430 65),(R Z5421 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,Z6983,Z1706,Z1706⟩,Z2757,(R Z4473 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5663 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1945 u46 46),Z7298,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2956 121),Z5038⟩,⟨⟨(R u116 Z1003 116),Z5840,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2177,Z7697,Z2177,Z2177⟩,Z3498,(R Z5153 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5223 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,Z6323,Z1074,Z1074⟩,⟨(R u111 Z2233 111),Z7829,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3617⟩,⟨⟨(R u71 Z320 71),(R (R Z5358 u26 26) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1388 u92 92),Z6855,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2556,Z3873⟩,⟨⟨(R Z543 u76 76),(R Z5480 u27 27),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1763,Z7076,Z1763,Z1763⟩,Z2827,(R (R Z4940 u26 26) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5695 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7433,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z3059 121),(R Z5069 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z6719,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u124 Z2280 124),Z3707⟩,⟨⟨(R u7 Z337 7),(R Z5379 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6894,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R Z2637 u52 52),(R (R Z4128 u20 20) u26 26)⟩,⟨⟨Z618,(R Z5529 u100 100),Z618,Z618⟩,⟨Z1827,Z7153,Z1827,Z1827⟩,Z2862,(R Z4967 u100 100)⟩,⟨⟨Z904,Z5738,Z904,Z904⟩,⟨(R Z2077 u100 100),Z7473,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z5090 u20 20) u27 27) u100 100)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5292,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1174 71),Z6756,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u111 Z2443 111),Z3761⟩,⟨⟨(R u71 Z369 71),(R Z5400 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6927,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u124 (R u116 Z2701 116) 124),(R Z4330 u27 27)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5566,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1911,Z7239,Z1911,Z1911⟩,(R u116 Z2911 116),Z5008⟩,⟨⟨Z945,Z5780,Z945,Z945⟩,⟨(R u121 Z2126 121),Z7612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385,(R (R Z5130 u20 20) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5326 u26 26) u27 27),Z247,Z247⟩,⟨(R u121 Z1268 121),Z6792,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u111 Z2489 111),Z3823⟩,⟨⟨(R Z465 u26 26),(R Z5426 u27 27),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1724,Z7008,Z1724,Z1724⟩,(R (R Z2767 u118 118) u125 125),(R Z4904 u20 20)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5667 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1973 u118 118),Z7302,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2963 121),Z5044⟩,⟨⟨(R u116 Z1012 116),Z5854,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7705,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3505,(R Z5158 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5229,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z6457,Z1079,Z1079⟩,Z2244,Z3642⟩,⟨⟨(R u71 Z325 71),(R Z5363 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1392 u92 92),Z6865,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2582 u52 52),Z3877⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5494 u27 27),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1790,Z7101,Z1790,Z1790⟩,Z2836,(R Z4945 u26 26)⟩,⟨⟨(R u65 Z851 65),(R Z5701 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7443,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z5076 u20 20) u26 26) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5265,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z6726,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2318 u46 46) u47 47),Z3713⟩,⟨⟨(R u7 Z341 7),(R Z5384 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1592,Z6900,Z1592,Z1592⟩,(R u116 Z2644 116),(R Z4258 u26 26)⟩,⟨⟨Z638,Z5539,Z638,Z638⟩,⟨(R Z1839 u52 52),Z7188,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2873,(R Z4991 u100 100)⟩,⟨⟨Z911,Z5744,Z911,Z911⟩,⟨Z2083,Z7482,Z2083,Z2083⟩,Z3326,(R (R Z5096 u20 20) u27 27)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5300,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1197 32),Z6760,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u111 Z2449 111),Z3775⟩,⟨⟨(R u1 Z392 1),(R Z5405 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z6939,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 (R u116 Z2710 116) 124),(R Z4350 u27 27)⟩,⟨⟨(R u94 Z692 94),Z5583,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1921,Z7264,Z1921,Z1921⟩,(R u57 Z2938 57),Z5016⟩,⟨⟨Z961,Z5787,Z961,Z961⟩,⟨Z2145,Z7637,Z2145,Z2145⟩,Z3415,(R (R Z5135 u20 20) u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5332 u26 26),Z270,Z270⟩,⟨(R u121 Z1276 121),Z6812,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3828⟩,⟨⟨Z485,(R (R Z5444 u27 27) u100 100),Z485,Z485⟩,⟨Z1732,Z7044,Z1732,Z1732⟩,(R u62 Z2774 62),(R Z4911 u20 20)⟩,⟨⟨(R u32 Z774 32),(R Z5673 u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1977,Z7347,Z1977,Z1977⟩,Z3018,Z5050⟩,⟨⟨Z1025,Z5993,Z1025,Z1025⟩,⟨(R Z2212 u47 47),Z7718,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3522,(R Z5173 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20737 ok20737)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s16564 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150639015030982262860) (lf 286725) (lf 286725)) (node (lf 93696104730989123407855638) (lf 6125057710773940551712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15772475619) (lf 918820093407363100)) (node (node (lf 10403094675) (lf 1117021358502314090) (lf 10403094675) (lf 10403094675)) (lf 15369609413) (lf 2023651) (lf 963886874261880872)) (node (node (lf 1826977) (lf 8781623031379431981064) (lf 1826977) (lf 1826977)) (lf 7449862223) (lf 3375389) (lf 9150611975841031946284)) (node (node (lf 90068884478223274941366282) (lf 6272631656766815633428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709622509781) (lf 3408231) (lf 9150566947541339553850))) (node (node (node (lf 2483134469) (lf 8634112170965712289876) (lf 2483134469) (lf 2483134469)) (node (lf 32439015923739) (lf 6789149506826970382372) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 8634103132980131954716)) (node (node (lf 3691175955) (lf 5903633718300100444168) (lf 3691175955) (lf 3691175955)) (lf 1630405) (lf 2023655) (lf 1026943867054456872)) (node (node (lf 2885984291) (lf 8781316788803793485836) (lf 2885984291) (lf 2885984291)) (lf 14698586323) (lf 3473719) (lf 1116998268757737526)) (node (node (lf 1351106279510458404) (lf 7453178242589612261398) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122610379350219) (lf 3408249) (lf 918839884616663104))) (node (node (node (lf 9740061023700435124228) (lf 9150611998930776129622) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11806208975238511067168) (lf 7453313359374526644262) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1630363545429098570) (lf 1026915279751708712)) (node (node (lf 3825475593) (lf 7674566185375712411656) (lf 3825475593) (lf 3825475593)) (lf 99740291179273090748661770) (lf 15973728446) (lf 7084387488397454164012)) (node (node (lf 10773096719422698307588) (lf 6051252709085342334988) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 121510330671253) (lf 3227975) (lf 1035951066443415606)) (node (node (lf 4228243499) (lf 7969741119849947774998) (lf 4228243499) (lf 4228243499)) (lf 14832738461) (lf 1035947767908483083) (lf 981890279399964736))) (node (node (node (lf 918828892453707908) (lf 8634103170363527299168) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161600707) (lf 7453367412465659838520) (lf 14161600707) (lf 14161600707)) (lf 15906726061) (lf 102262098051112)) (node (node (lf 15944730714125) (lf 7969741112153366380552) (lf 15944730714125) (lf 15944730714125)) (lf 1495239061920104516) (lf 3227913) (lf 8265060173910305767468)) (node (node (lf 15436406946) (lf 5682272796012252938260) (lf 15436406946) (lf 15436406946)) (lf 8191327264458147414166) (lf 3490135) (lf 8486421110491804434490)) (node (node (lf 3959873587) (lf 8781478923887937257494) (lf 3959873587) (lf 3959873587)) (lf 123709890961569) (lf 7084324429206577840156) (lf 1116998268758130752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679184486756958292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737953558569) (lf 6789149504627947126816) (lf 35737953558569) (lf 35737953558569)) (lf 15772442787) (lf 8412679153700431380508)) (node (node (lf 1220629) (lf 6272523563778688778248) (lf 1220629) (lf 1220629)) (lf 117111747289221) (lf 1859763) (lf 1053958868151468072)) (node (node (lf 1564823) (lf 6051198665889813790732) (lf 1564823) (lf 1564823)) (lf 12396644407632502292496) (lf 3309863) (lf 1116987273641852972)) (node (node (lf 129205167038635) (lf 7969741118750436147220) (lf 129205167038635) (lf 129205167038635)) (lf 136904298930391) (lf 3441003) (lf 8486529196882861523002))) (node (node (node (lf 11074084997) (lf 9150639019429028773972) (lf 11074084997) (lf 11074084997)) (node (lf 104466155454634) (lf 7969759141945038684196) (lf 104466155454634) (lf 104466155454634)) (lf 16040911075) (lf 9150620974244193681436)) (node (node (lf 2214780949) (lf 6493929528659879837704) (lf 2214780949) (lf 2214780949)) (lf 1630345) (lf 1693419988264353848) (lf 125351842578472)) (node (node (lf 12013838499) (lf 6272568601973985820684) (lf 12013838499) (lf 12013838499)) (lf 14430134467) (lf 3440955) (lf 963886874261880886)) (node (node (lf 130304007577771) (lf 6789122477532624715798) (lf 130304007577771) (lf 130304007577771)) (lf 999920078253867162) (lf 3187075) (lf 8265096213702441074752))) (node (node (node (lf 352267) (lf 9150639020528540401750) (lf 352267) (lf 352267)) (node (lf 106115288670369) (lf 8781478932684030279718) (lf 106115288670369) (lf 106115288670369)) (lf 131407546245347) (lf 116553870131240)) (node (node (lf 1269787) (lf 6272631650169745866760) (lf 1269787) (lf 1269787)) (lf 129207314784459) (lf 925793) (lf 8633913990591875072044)) (node (node (lf 15369347237) (lf 7969714092754625363980) (lf 15369347237) (lf 15369347237)) (lf 990909030104334484) (lf 3457357) (lf 125351842578486)) (node (node (lf 1450033) (lf 7969759134248457289750) (lf 1450033) (lf 1450033)) (lf 1576312652513853518) (lf 126451354222603) (lf 8634085138372831739968))) (node (node (node (lf 3288473613) (lf 1035951067114553440) (lf 3288473613) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 8191291218610912624696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1067481769849749676) (lf 981890277923356712)) (node (node (lf 88521223397525) (lf 7305703361494888349704) (lf 88521223397525) (lf 88521223397525)) (lf 130306155323533) (lf 3293453) (lf 954857686519414828)) (node (node (lf 31339370061863) (lf 7453160227091591118868) (lf 31339370061863) (lf 31339370061863)) (lf 9076798001593970114710) (lf 3473755) (lf 7896161328929044070458)) (node (node (lf 12550824099) (lf 7969903249436533407766) (lf 12550824099) (lf 12550824099)) (lf 1013431976714698912) (lf 864776894657511452) (lf 9150548943038434689100)))) (node (node (node (node (lf 1335443) (lf 9150548947436481200212) (lf 1335443) (lf 1335443)) (node (lf 66524279136297) (lf 7969741125347505913888) (lf 66524279136297) (lf 66524279136297)) (lf 195719848542276) (lf 981870488190664732)) (node (node (lf 10537312403) (lf 7674476113383164837896) (lf 10537312403) (lf 10537312403)) (lf 12027664488512300269574) (lf 8121147495) (lf 1008923970718318632)) (node (node (lf 4362346525) (lf 6789068428839538032652) (lf 4362346525) (lf 4362346525)) (lf 15034097868) (lf 3195179) (lf 1008908577555300406)) (node (node (lf 128655344107691) (lf 7453367392674450538516) (lf 128655344107691) (lf 128655344107691)) (lf 16711950553) (lf 3482023) (lf 8634112156672061128762))) (node (node (node (lf 11074183301) (lf 8634058128869695373398) (lf 11074183301) (lf 11074183301)) (node (lf 1564735) (lf 6789167522324991524902) (lf 1564735) (lf 1564735)) (lf 135805726941351) (lf 94561624227880)) (node (node (lf 3825475607) (lf 7674521149379438624776) (lf 3825475607) (lf 3825475607)) (lf 1777873) (lf 1941725) (lf 128650377510952)) (node (node (lf 15235080355) (lf 7453160222693544607756) (lf 15235080355) (lf 15235080355)) (lf 8043744303020015894674) (lf 3350935) (lf 1117009263874179126)) (node (node (lf 792728653582860428) (lf 6125057705276382412822) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853205) (lf 126450682626059) (lf 954868681635692608))) (node (node (node (lf 42334217805837) (lf 1026940569324912730) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115221553312) (lf 8781587019075087368230) (lf 106115221553312) (lf 106115221553312)) (lf 131407411765419) (lf 136347495350312)) (node (node (lf 14698127515) (lf 7674584199774221926408) (lf 14698127515) (lf 14698127515)) (lf 128657491853515) (lf 3187075) (lf 7896071249239915102252)) (node (node (lf 30239724216359) (lf 7453232280287582666764) (lf 30239724216359) (lf 30239724216359)) (lf 48934106488855) (lf 3375445) (lf 128650377510966)) (node (node (lf 62125695672361) (lf 7305703369191469744150) (lf 62125695672361) (lf 62125695672361)) (lf 1843423) (lf 85765531172892) (lf 8634103152771341254720))) (node (node (node (lf 5435957257) (lf 1117015860944175200) (lf 5435957257) (lf 5435957257)) (lf 55531042021381) (lf 16040943847) (lf 105560632983592)) (node (node (lf 720662262378037388) (lf 7969849198544423469064) (lf 720662262378037388) (lf 720662262378037388)) (lf 8707800064226900869260) (lf 3260687) (lf 9150548925446248644652)) (node (node (lf 31338833158153) (lf 6125012668180596998164) (lf 31338833158153) (lf 31338833158153)) (lf 5973401685) (lf 3514795) (lf 8634031091878768312378)) (node (node (lf 12416491669) (lf 6789122479731647971354) (lf 12416491669) (lf 12416491669)) (lf 6913040483) (lf 837755300114546716) (lf 8486511192379956658252)))) (node (node (node (node (lf 1089541) (lf 1008922872280514644) (lf 1089541) (lf 1089541)) (node (lf 8120639529) (lf 7969786161343779700768) (lf 8120639529) (lf 8120639529)) (lf 15369789605) (lf 8634085118581622439964)) (node (node (lf 14295474325) (lf 6051198663690790535176) (lf 14295474325) (lf 14295474325)) (lf 15503777987) (lf 7986798647) (lf 1117010363385823272)) (node (node (lf 15100813469) (lf 7453151215494289850380) (lf 15100813469) (lf 15100813469)) (lf 6107619411) (lf 3457325) (lf 954868679756480566)) (node (node (lf 26941055131685) (lf 8781623037976501747732) (lf 26941055131685) (lf 26941055131685)) (lf 1558297154224275482) (lf 3506547) (lf 9150639005135377612858))) (node (node (node (lf 188423) (lf 8634085150467459645526) (lf 188423) (lf 188423)) (node (lf 12953575611) (lf 7969786164642314584102) (lf 12953575611) (lf 12953575611)) (lf 2040037) (lf 954857684640038952)) (node (node (lf 5973155863) (lf 7969687068957837836296) (lf 5973155863) (lf 5973155863)) (lf 1663051) (lf 16040845503) (lf 981879282806997036)) (node (node (lf 1351717) (lf 6051225687487578062860) (lf 1351717) (lf 1351717)) (lf 1531270608053633044) (lf 3195205) (lf 1117010363385823286)) (node (node (lf 3288719399) (lf 7969732112650693017622) (lf 3288719399) (lf 3288719399)) (lf 15101305037) (lf 1035933474257109003) (lf 8634040102376557953088))) (node (node (node (lf 94568470126724) (lf 1053962167089184858) (lf 94568470126724) (lf 94568470126724)) (node (lf 13624713411) (lf 7674674293757002055728) (lf 13624713411) (lf 13624713411)) (lf 1062978719843958954) (lf 981886979388424232)) (node (node (lf 981886983818403986) (lf 6494001586253917896712) (lf 981886983818403986) (lf 981886983818403986)) (lf 44535388921925) (lf 3547567) (lf 864785693971841068)) (node (node (lf 1368226) (lf 7969786150348663422988) (lf 1368226) (lf 1368226)) (lf 119311441748119) (lf 3490133) (lf 864793390553235514)) (node (node (lf 1450156) (lf 7305739397988488773654) (lf 1450156) (lf 1450156)) (lf 1827031) (lf 1035913683047612444) (lf 1035933474928508992))) (node (node (node (lf 1812111379) (lf 1117018059967430756) (lf 1812111379) (lf 1812111379)) (lf 15369543875) (lf 811091) (lf 1035940071326973992)) (node (node (lf 990879889489035404) (lf 7969903241739952013320) (lf 990879889489035404) (lf 990879889489035404)) (lf 6376005711) (lf 3490073) (lf 8486511174787770613804)) (node (node (lf 10920724719606218145800) (lf 6125039689778361270292) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 66526963769429) (lf 3457381) (lf 8634040099078023069754)) (node (node (lf 12349374612) (lf 7969741122048971030554) (lf 12349374612) (lf 12349374612)) (lf 6913024035) (lf 8486367050803601473564) (lf 1026932872743518284))))) (node (node (node (node (node (lf 548869) (lf 1117004865827897420) (lf 548869) (lf 548869)) (node (lf 93696104703966975552176150) (lf 6493992592248802672672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15504007363) (lf 9150503880653881835548)) (node (node (lf 12013707411) (lf 5460866824533992112136) (lf 12013707411) (lf 12013707411)) (lf 15369674949) (lf 2023635) (lf 981901273039798312)) (node (node (lf 1269911) (lf 5534689831825006821388) (lf 1269911) (lf 1269911)) (lf 62128917192783) (lf 3440925) (lf 1035922479812231212)) (node (node (lf 90068884532267569981440010) (lf 6493992585651732906004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14564384981) (lf 3457383) (lf 8486511182484352008250))) (node (node (node (lf 4630618117) (lf 1035944470044786772) (lf 4630618117) (lf 4630618117)) (node (lf 1414164371814629402) (lf 7305658340891777351716) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029808136231) (lf 1026906484464451612)) (node (node (lf 5838921751) (lf 6051207670890045292552) (lf 5838921751) (lf 5838921751)) (lf 14564335815) (lf 2023639) (lf 1053965465221333032)) (node (node (lf 2886000675) (lf 5682272791614206427148) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 3522871) (lf 1008918473160097846)) (node (node (lf 1351106279510458380) (lf 6051252714582900473878) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 121510733373595) (lf 3424633) (lf 9150503900445091135552))) (node (node (node (lf 1122436) (lf 1035945569556414550) (lf 1122436) (lf 1122436)) (node (lf 106115691389105) (lf 7674674288259443916838) (lf 106115691389105) (lf 106115691389105)) (lf 1630363545429098538) (lf 1053936877918584872)) (node (node (lf 5972959241) (lf 7969714090555602108424) (lf 5972959241) (lf 5972959241)) (lf 99740291233317385788735498) (lf 991345) (lf 7822257251347178405932)) (node (node (lf 11611185315) (lf 6125039685380314759180) (lf 11611185315) (lf 11611185315)) (lf 990910679573217476) (lf 3293511) (lf 1053965465221333046)) (node (node (lf 4228243495) (lf 8781397859094644441110) (lf 4228243495) (lf 4228243495)) (lf 8265136760400524181660) (lf 1035951066443415563) (lf 9150566950839874437184))) (node (node (node (lf 9961593105863934033926) (lf 1026943867859796064) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 15235342531) (lf 7674728341350577111096) (lf 15235342531) (lf 15235342531)) (lf 15906676941) (lf 1116994970222805032)) (node (node (lf 18143888187405) (lf 6494019600652427411464) (lf 18143888187405) (lf 18143888187405)) (lf 1495237412451287052) (lf 3178765) (lf 9150503889449974857772)) (node (node (lf 26940786663461) (lf 5903633724897170210836) (lf 26940786663461) (lf 26940786663461)) (lf 9076798002144061571222) (lf 3359067) (lf 8633995063081749282874)) (node (node (lf 1532083) (lf 7453367393773962166294) (lf 1532083) (lf 1532083)) (lf 123709890896033) (lf 8264916049926136627228) (lf 954875278705459276)))) (node (node (node (node (lf 1204357) (lf 8486466160781729382484) (lf 1204357) (lf 1204357)) (node (lf 4362543159) (lf 7231871362397781671968) (lf 4362543159) (lf 4362543159)) (lf 8634112179769926238370) (lf 963856089681149980)) (node (node (lf 5704425491) (lf 6493884492663606050824) (lf 5704425491) (lf 5704425491)) (lf 125908377182341) (lf 1728691) (lf 116555749425192)) (node (node (lf 1826967) (lf 6124985642184786214924) (lf 1826967) (lf 1826967)) (lf 12396716465226540220432) (lf 3408169) (lf 918836583665713206)) (node (node (lf 129205167022243) (lf 6494019607249497178132) (lf 129205167022243) (lf 129205167022243)) (lf 16711885015) (lf 3457387) (lf 8634103149472806371386))) (node (node (node (lf 10000375941) (lf 1117009263874408532) (lf 10000375941) (lf 10000375941)) (node (lf 104466155454618) (lf 7231916400593078714404) (lf 104466155454618) (lf 104466155454618)) (lf 16040911015) (lf 1053928082228723740)) (node (node (lf 1543675913) (lf 6789077433839769534472) (lf 1543675913) (lf 1543675913)) (lf 1712325) (lf 16712130745) (lf 1117018059967332392)) (node (node (lf 15235063971) (lf 6493929530858903093260) (lf 15235063971) (lf 15235063971)) (lf 14430134419) (lf 3506491) (lf 1008922871206674486)) (node (node (lf 97318390243469) (lf 7305631311597431685142) (lf 97318390243469) (lf 97318390243469)) (lf 999920078253801626) (lf 3219847) (lf 8412670166292385923136))) (node (node (node (lf 614411) (lf 1117010363386036310) (lf 614411) (lf 614411)) (node (lf 106115624272048) (lf 7969876236634862157862) (lf 106115624272048) (lf 106115624272048)) (lf 131407546245323) (lf 119852807667752)) (node (node (lf 50031738724379) (lf 6493992579054663139336) (lf 50031738724379) (lf 50031738724379)) (lf 129207314768067) (lf 925761) (lf 837764096207568940)) (node (node (lf 15369281669) (lf 7969732107153134878732) (lf 15369281669) (lf 15369281669)) (lf 990910679573102740) (lf 3178833) (lf 1117018059967332406)) (node (node (lf 26941189365801) (lf 8781415873493153955862) (lf 26941189365801) (lf 26941189365801)) (lf 123710025195735) (lf 1117019159478976523) (lf 1008911877164236864))) (node (node (node (lf 5435957261) (lf 9150621011627589025888) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 8781587028970692018232) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 1008911876090232872)) (node (node (lf 88521223348365) (lf 7674638242969750470664) (lf 88521223348365) (lf 88521223348365)) (lf 121509793800333) (lf 3162383) (lf 9150539918246993887276)) (node (node (lf 26940786663433) (lf 7969669061156398088212) (lf 26940786663433) (lf 26940786663433)) (lf 1777753) (lf 3490139) (lf 8043735281518988918842)) (node (node (lf 12416606373) (lf 8781623039076013375510) (lf 12416606373) (lf 12416606373)) (lf 1013431976446263456) (lf 1008892084880850972) (lf 8265123241897275113548)))) (node (node (node (node (lf 1597587) (lf 981901274516242516) (lf 1597587) (lf 1597587)) (node (lf 8120639543) (lf 7231916398394055458848) (lf 8120639543) (lf 8120639543)) (lf 195719848542244) (lf 9150566931048665137180)) (node (node (lf 117108525670547) (lf 7969624018563054534664) (lf 117108525670547) (lf 117108525670547)) (lf 12027736546106338197510) (lf 8121147479) (lf 1026938369496236072)) (node (node (lf 6509830173) (lf 7010429357724455305228) (lf 6509830173) (lf 6509830173)) (lf 1728595) (lf 3260715) (lf 1035930175722176566)) (node (node (lf 1053944578930204834) (lf 7674728321559367811092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1117015867454570708) (lf 3359091) (lf 1035930176393625658))) (node (node (node (lf 13221666949) (lf 981902374027870294) (lf 13221666949) (lf 13221666949)) (node (lf 35738356244535) (lf 6789194543922755797030) (lf 35738356244535) (lf 35738356244535)) (lf 9076870067985174806694) (lf 837764092583575592)) (node (node (lf 5972959255) (lf 7969669054559328321544) (lf 5972959255) (lf 5972959255)) (lf 1712265) (lf 1933532) (lf 1117021358502264872)) (node (node (lf 12013887651) (lf 7674521151578461880332) (lf 12013887651) (lf 12013887651)) (lf 48933972254741) (lf 3522881) (lf 981902372551442486)) (node (node (lf 1062946280693907620) (lf 6272631657866327261206) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832853197) (lf 1035922479140667403) (lf 9150539929242110165056))) (node (node (node (lf 80999653353768227677749252) (lf 9150612001129799385178) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1597507) (lf 8191327237512327004198) (lf 1597507) (lf 1597507)) (lf 1071986469458690250) (lf 918836583665713192)) (node (node (lf 102814874558611) (lf 7969732104954111623176) (lf 102814874558611) (lf 102814874558611)) (lf 1053962173263995074) (lf 3195139) (lf 8043645201829859950636)) (node (node (lf 56628540153895) (lf 7969741114352389636108) (lf 56628540153895) (lf 56628540153895)) (lf 52232641372183) (lf 3391829) (lf 1117021358502264886)) (node (node (lf 62126769446957) (lf 7674638250666331865110) (lf 62126769446957) (lf 62126769446957)) (lf 14967070935) (lf 864776894657396764) (lf 1026926275673751616))) (node (node (node (lf 3288604689) (lf 9150621013826612281444) (lf 3288604689) (lf 3288604689)) (lf 11953868503918561476612) (lf 16040935654) (lf 1116998268757737512)) (node (node (lf 990879889489084564) (lf 7453367386077380771848) (lf 990879889489084564) (lf 990879889489084564)) (lf 8707854107422429315212) (lf 3326223) (lf 8265123224305089069100)) (node (node (lf 31339370061833) (lf 6789095454835348815892) (lf 31339370061833) (lf 31339370061833)) (lf 66526963769431) (lf 3375461) (lf 954865383100809274)) (node (node (lf 12349489316) (lf 7969714100451206758426) (lf 12349489316) (lf 12349489316)) (lf 7181475939) (lf 9150422815860589019164) (lf 8634085144969901506636)))) (node (node (node (node (lf 872488965) (lf 9150593983432754987092) (lf 872488965) (lf 872488965)) (node (lf 16711688377) (lf 7674674284960909033504) (lf 16711688377) (lf 16711688377)) (lf 15906676901) (lf 1008892085954936860)) (node (node (lf 14295408773) (lf 6124985639985762959368) (lf 14295408773) (lf 14295408773)) (lf 15503909063) (lf 7986667575) (lf 1026940568519524392)) (node (node (lf 123708011454621) (lf 7674512144379207122956) (lf 123708011454621) (lf 123708011454621)) (lf 6107586627) (lf 3522861) (lf 1008911876090232886)) (node (node (lf 26941055131661) (lf 6125012669280108625942) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224209946) (lf 3539315) (lf 1116994970223247418))) (node (node (node (lf 319495) (lf 1008923971792142422) (lf 319495) (lf 319495)) (node (lf 1581247) (lf 7010591501604692099110) (lf 1581247) (lf 1581247)) (lf 16644882660) (lf 963864884028997672)) (node (node (lf 2214764553) (lf 6051252706886319079432) (lf 2214764553) (lf 2214764553)) (lf 50033081294923) (lf 16510730462) (lf 1008900880973873196)) (node (node (lf 55528088969251) (lf 6125012663782550487052) (lf 55528088969251) (lf 55528088969251)) (lf 1531272257522401300) (lf 3227973) (lf 119854284357686)) (node (node (lf 4228259887) (lf 6272640665065582018582) (lf 4228259887) (lf 4228259887)) (lf 15101304989) (lf 1035940071326973963) (lf 963875880890449984))) (node (node (node (lf 112160656171140) (lf 9150639022727563657306) (lf 112160656171140) (lf 112160656171140)) (node (lf 14161584323) (lf 7969822198936891752496) (lf 14161584323) (lf 14161584323)) (lf 1071985919098699946) (lf 1008908577555300392)) (node (node (lf 1286173) (lf 6789149491433807593480) (lf 1286173) (lf 1286173)) (lf 44535388921869) (lf 3383707) (lf 9150449846254446313516)) (node (node (lf 15436406946) (lf 7231952416195958210572) (lf 15436406946) (lf 15436406946)) (lf 119311441649815) (lf 3539285) (lf 9150449853951027707962)) (node (node (lf 1573041) (lf 7674674279463350894614) (lf 1573041) (lf 1573041)) (lf 53332690018385) (lf 1053928081825529884) (lf 9150620994035402981440))) (node (node (node (lf 1812127763) (lf 1053968764158951526) (lf 1812127763) (lf 1812127763)) (lf 117111747289283) (lf 811059) (lf 1053954470104891432)) (node (node (lf 1319067) (lf 7969930263337716285448) (lf 1319067) (lf 1319067)) (lf 7449747535) (lf 3522841) (lf 1008900882047959084)) (node (node (lf 1400875) (lf 6789122476433113088020) (lf 1400875) (lf 1400875)) (lf 6510288981) (lf 3506533) (lf 963872582355566650)) (node (node (lf 34638307581975) (lf 7305703371390492999706) (lf 34638307581975) (lf 34638307581975)) (lf 15772459235) (lf 8633941003393546321948) (lf 9150611993433217990732))))) (node (node (node (node (node (lf 548883) (lf 8043744303011894837332) (lf 548883) (lf 548883)) (node (lf 93696104730989123407757334) (lf 7969732118148251156512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15504007331) (lf 9150539909450900865052)) (node (node (lf 14161191059) (lf 6051162634893771505672) (lf 14161191059) (lf 14161191059)) (lf 14295801989) (lf 2023603) (lf 1008922871206674472)) (node (node (lf 1564827) (lf 5682263784414951669772) (lf 1564827) (lf 1564827)) (lf 62128917192781) (lf 3195173) (lf 9150620983040286703660)) (node (node (lf 102815948431523) (lf 6494001592850987663380) (lf 102815948431523) (lf 102815948431523)) (lf 136903762043093) (lf 3359083) (lf 1008908578629353530))) (node (node (node (lf 9463472261) (lf 9150621005030519259220) (lf 9463472261) (lf 9463472261)) (node (lf 1414162721943142426) (lf 7674593222366639472676) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13208400242012121219110) (lf 9150611967044938924060)) (node (node (lf 10256777044238822162438) (lf 6124994647185017716744) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1712327) (lf 16577781975) (lf 123152819290152)) (node (node (lf 11208532131) (lf 6051207673089068548108) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 3359035) (lf 112157702848566)) (node (node (lf 97318390292645) (lf 6125039690877872898070) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066955) (lf 3449251) (lf 7896161332227578953792))) (node (node (node (lf 106507) (lf 9150621006130030886998) (lf 106507) (lf 106507)) (node (lf 106115691389089) (lf 7969822193439333613606) (lf 106115691389089) (lf 106115691389089)) (lf 1630363545428901930) (lf 94565516541992)) (node (node (lf 5973155849) (lf 8781370829800298774536) (lf 5973155849) (lf 5973155849)) (lf 120410282221763) (lf 991329) (lf 8043618180232095678508)) (node (node (lf 15369281699) (lf 6493974566855176880140) (lf 15369281699) (lf 15369281699)) (lf 990910679573217428) (lf 3195211) (lf 123152819290166)) (node (node (lf 7449468967) (lf 6494019608349008805910) (lf 7449468967) (lf 7449468967)) (lf 1826911) (lf 1035953265466703883) (lf 8412724209487914467392))) (node (node (node (lf 1140957193) (lf 9150612004428334268512) (lf 1140957193) (lf 1140957193)) (node (lf 14161633475) (lf 7674737348549831868472) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 918839882200645672)) (node (node (lf 1279039888305635348) (lf 7969759126551875895304) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 121510062301387) (lf 3195149) (lf 7896161321232462676012)) (node (node (lf 31338833174565) (lf 6124994653782087483412) (lf 31338833174565) (lf 31338833174565)) (lf 9076770979996205891734) (lf 3391835) (lf 918836586081779770)) (node (node (lf 1466531) (lf 7674728322658879438870) (lf 1466531) (lf 1466531)) (lf 1013431976714764496) (lf 774704905331245084) (lf 9150539935839179931724)))) (node (node (node (node (lf 1335429) (lf 8634040113371674230868) (lf 1335429) (lf 1335429)) (node (lf 66524816023607) (lf 7305658338692754096160) (lf 66524816023607) (lf 66524816023607)) (lf 1876069) (lf 9150548916650155622428)) (node (node (lf 5704491029) (lf 7231754255613330292744) (lf 5704491029) (lf 5704491029)) (lf 8412670172895966150788) (lf 135255098540210) (lf 1117009263874179112)) (node (node (lf 1827007) (lf 6272559594774731063308) (lf 1827007) (lf 1827007)) (lf 12396716473473078771728) (lf 3457321) (lf 954865381221548086)) (node (node (lf 102266125508770) (lf 7969759133148945661972) (lf 102266125508770) (lf 102266125508770)) (lf 15101272277) (lf 3285391) (lf 1026922977138868282))) (node (node (node (lf 11074117765) (lf 8412697199984778100822) (lf 11074117765) (lf 11074117765)) (node (lf 102816283967642) (lf 7305703376888051138596) (lf 102816283967642) (lf 102816283967642)) (lf 131407143526599) (lf 9150638988642703196188)) (node (node (lf 5972877333) (lf 7231799291609604079624) (lf 5972877333) (lf 5972877333)) (lf 1777861) (lf 16711884985) (lf 126451354222632)) (node (node (lf 11476983971) (lf 6789077436038792790028) (lf 11476983971) (lf 11476983971)) (lf 14698569923) (lf 3522875) (lf 1053958868151468086)) (node (node (lf 130304007577741) (lf 7969714098252183502870) (lf 130304007577741) (lf 130304007577741)) (lf 990912328639266970) (lf 3416479) (lf 8486457142587358347328))) (node (node (node (lf 1155085) (lf 1008926170815397978) (lf 1155085) (lf 1155085)) (node (lf 106115624272032) (lf 7969930279830390702118) (lf 106115624272032) (lf 106115624272032)) (lf 131407411962059) (lf 123151745204264)) (node (node (lf 10404224881745549475850) (lf 7231862342004387381256) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 119860459299010) (lf 794689) (lf 9150422824656682041388)) (node (node (lf 1026915284114751620) (lf 6272640659568023879692) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1761367) (lf 3211601) (lf 126451354222646)) (node (node (lf 35737416605737) (lf 6789194535126662774806) (lf 35737416605737) (lf 35737416605737)) (lf 15101321435) (lf 136347495825415) (lf 9150593972437638709312))) (node (node (node (lf 2214731785) (lf 1053965465624068192) (lf 2214731785) (lf 2214731785)) (node (lf 55531042021443) (lf 7969930296323065118788) (lf 55531042021443) (lf 55531042021443)) (lf 62129856929895) (lf 1026926274868150312)) (node (node (lf 121506840682645) (lf 7969786148149640167432) (lf 121506840682645) (lf 121506840682645)) (lf 130305886822541) (lf 3211535) (lf 8265105209906579554348)) (node (node (lf 31338833174537) (lf 8781325800401094754324) (lf 31338833174537) (lf 31338833174537)) (lf 53332287348821) (lf 3277151) (lf 8265096210403906191418)) (node (node (lf 12416606357) (lf 6051252716781923729434) (lf 12416606357) (lf 12416606357)) (lf 1013430876934635680) (lf 85769423601692) (lf 9150566957436944203852)))) (node (node (node (node (lf 1597603) (lf 9150566961834990714964) (lf 1597603) (lf 1597603)) (node (lf 4362543145) (lf 7305703374689027883040) (lf 4362543145) (lf 4362543145)) (lf 1603336999258325028) (lf 8412724189696705167388)) (node (node (lf 14295408787) (lf 5534689829625983565832) (lf 14295408787) (lf 14295408787)) (lf 12027736550504854511622) (lf 8121147447) (lf 1053959967663112232)) (node (node (lf 6510092321) (lf 7231790286609372577804) (lf 6510092321) (lf 6510092321)) (lf 5839167571) (lf 3309867) (lf 102262098051126)) (node (node (lf 128655344099490) (lf 7674755343157132083220) (lf 128655344099490) (lf 128655344099490)) (lf 52232909840411) (lf 3391859) (lf 9150620990736868098106))) (node (node (node (lf 13221798021) (lf 9150566962934502342742) (lf 13221798021) (lf 13221798021)) (node (lf 34638576148527) (lf 7231916401692590342182) (lf 34638576148527) (lf 34638576148527)) (lf 1892581) (lf 864785690750451752)) (node (node (lf 3825393673) (lf 8191029983444245594120) (lf 3825393673) (lf 3825393673)) (lf 1777801) (lf 16577847519) (lf 136347495825448)) (node (node (lf 15235113123) (lf 7969669056758351577100) (lf 15235113123) (lf 15235113123)) (lf 1531272257522516036) (lf 3547567) (lf 1035945568885194806)) (node (node (lf 1062944631225090188) (lf 6493992586751244533782) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832853149) (lf 126450682740747) (lf 8043744292016778559552))) (node (node (node (lf 81000834017446539126980612) (lf 1035947768579670106) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 6789194546121779052586) (lf 4765294659) (lf 4765294659)) (lf 1071986469458690218) (lf 954865381221548072)) (node (node (lf 120407060603027) (lf 8781388844198808289288) (lf 120407060603027) (lf 120407060603027)) (lf 128657491845314) (lf 3318163) (lf 8265006130714777223212)) (node (node (lf 88858040197222780681601030) (lf 7969759128750899150860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103367511432038939215151126) (lf 3424597) (lf 136347495825462)) (node (node (lf 62126769446953) (lf 7969786155846221561878) (lf 62126769446953) (lf 62126769446953)) (lf 14967070935) (lf 1008892084880736284) (lf 9150611986836148224064))) (node (node (node (lf 5436088337) (lf 1053967664647323748) (lf 5436088337) (lf 5436088337)) (lf 11953940561512599404548) (lf 62129856716849) (lf 963882476215304232)) (node (node (lf 990879889489084556) (lf 7674728314962298044424) (lf 990879889489084556) (lf 990879889489084556)) (lf 5436465227) (lf 3358995) (lf 981879284283686956)) (node (node (lf 10920724719606218145828) (lf 7969687075554907602964) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6510288983) (lf 3391845) (lf 9150539925943575281722)) (node (node (lf 12349489300) (lf 6494001596149522546714) (lf 12349489300) (lf 12349489300)) (lf 6778806307) (lf 8265006121918684200988) (lf 1008918474234003532)))) (node (node (node (node (lf 2483101701) (lf 1026937270790029396) (lf 2483101701) (lf 2483101701)) (node (lf 16644571321) (lf 7969903254934091546656) (lf 16644571321) (lf 16644571321)) (lf 15369543845) (lf 9150593952646429409308)) (node (node (lf 954848892909928580) (lf 6493920521460625080328) (lf 954848892909928580) (lf 954848892909928580)) (lf 126458200121538) (lf 2040055) (lf 119854284357672)) (node (node (lf 123158188531868) (lf 7969660049559096819724) (lf 123158188531868) (lf 123158188531868)) (lf 6107586579) (lf 3359031) (lf 1053947873035026486)) (node (node (lf 24741897609229) (lf 6272586621870053474326) (lf 24741897609229) (lf 24741897609229)) (lf 1558295504352788506) (lf 3252619) (lf 8265060184905422045248))) (node (node (node (lf 581639) (lf 9150593984532266614870) (lf 581639) (lf 581639)) (node (lf 1564859) (lf 7231952430489609371686) (lf 1564859) (lf 1564859)) (lf 1925227) (lf 981879282806915112)) (node (node (lf 5972959253) (lf 6125039683181291503624) (lf 5972959253) (lf 5972959253)) (lf 50032947060803) (lf 16510730430) (lf 94565516623916)) (node (node (lf 55528357437477) (lf 6789095450437302304780) (lf 55528357437477) (lf 55528357437477)) (lf 117112149942421) (lf 3162439) (lf 1117012562409111606)) (node (node (lf 7449485359) (lf 6494001593950499291158) (lf 7449485359) (lf 7449485359)) (lf 14832804045) (lf 1035944469373550603) (lf 9150548936441364922432))) (node (node (node (lf 112161729912964) (lf 1117012562409291866) (lf 112161729912964) (lf 112161729912964)) (node (lf 15235326147) (lf 7969876242132420296752) (lf 15235326147) (lf 15235326147)) (lf 15906726117) (lf 1026922976333217832)) (node (node (lf 18143888236565) (lf 7305658325498614562824) (lf 18143888236565) (lf 18143888236565)) (lf 42336231399437) (lf 3178761) (lf 7822338316140471222316)) (node (node (lf 15436406946) (lf 7453313345080875483148) (lf 15436406946) (lf 15436406946)) (lf 135804250415255) (lf 3359063) (lf 8043699252721969889338)) (node (node (lf 12886352044) (lf 7969822184643240591382) (lf 12886352044) (lf 12886352044)) (lf 53332689952801) (lf 85769423487004) (lf 1053947873438023744))) (node (node (node (lf 82814444134824463330082835) (lf 9150639029324633423974) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 125908377182403) (lf 679987) (lf 112157702848552)) (node (node (lf 1319063) (lf 8191291192222633558024) (lf 1319063) (lf 1319063)) (lf 6375989319) (lf 3195163) (lf 9150593961442522431532)) (node (node (lf 58827831877675) (lf 7969714097152671875092) (lf 58827831877675) (lf 58827831877675)) (lf 8120901717) (lf 3539301) (lf 9150548933142830039098)) (node (node (lf 93694038668630720082395158) (lf 8191147086930162090010) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15369789635) (lf 864776897878818844) (lf 1035940071998275660))))) (node (node (node (node (node (lf 548899) (lf 8265105231896812109908) (lf 548899) (lf 548899)) (node (lf 1515577) (lf 6494001599448057430048) (lf 1515577) (lf 1515577)) (lf 15772442819) (lf 8043744272225569259548)) (node (node (lf 7748434236364146507923) (lf 6124949611188743929864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15369543813) (lf 1859795) (lf 1026937269984591912)) (node (node (lf 1826971) (lf 5903624713299868942348) (lf 1826971) (lf 1826971)) (lf 62128917192721) (lf 3162407) (lf 9150638997438796218412)) (node (node (lf 129204227498147) (lf 6789149498030877360148) (lf 129204227498147) (lf 129204227498147)) (lf 15101272279) (lf 3391851) (lf 9150593969139103825978))) (node (node (node (lf 10000343173) (lf 1053958868554301524) (lf 10000343173) (lf 10000343173)) (node (lf 11584834533905444192282) (lf 7969741127546529169444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 13208400238163494748198) (lf 1035913683719208988)) (node (node (lf 14362534034) (lf 6272568599774962565128) (lf 14362534034) (lf 14362534034)) (lf 1777863) (lf 2039929) (lf 1117015860944044072)) (node (node (lf 11476967587) (lf 6124994649384040972300) (lf 11476967587) (lf 11476967587)) (lf 14698602707) (lf 3391803) (lf 1117004865827602486)) (node (node (lf 97318390292621) (lf 6493974572352735019030) (lf 97318390292621) (lf 97318390292621)) (lf 999920078253867210) (lf 3473785) (lf 8043735284817523802176))) (node (node (node (lf 221195) (lf 1053959968065929302) (lf 221195) (lf 221195)) (node (lf 106115691323553) (lf 8191183122324250886182) (lf 106115691323553) (lf 106115691323553)) (lf 1630361895557480490) (lf 1116987273641295912)) (node (node (lf 10330573028833030750228) (lf 6125057697579801018376) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 129206375243971) (lf 991297) (lf 8412553061706957799468)) (node (node (lf 11611185285) (lf 6789122472035066576908) (lf 11611185285) (lf 11611185285)) (lf 972894631594852500) (lf 3244363) (lf 1117015860944044086)) (node (node (lf 7449600047) (lf 6789167513528898502678) (lf 7449600047) (lf 7449600047)) (lf 53332690034775) (lf 1053968763756265483) (lf 8486511185782886891584))) (node (node (node (lf 2214731789) (lf 8634112177562782056544) (lf 2214731789) (lf 2214731789)) (node (lf 15235375299) (lf 7674755362948341383224) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 954868679756480552)) (node (node (lf 1279038238836817932) (lf 7231916385199915925512) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 121510062301325) (lf 3244301) (lf 8265096202707324796972)) (node (node (lf 22542605918217) (lf 6272568606372032331796) (lf 22542605918217) (lf 22542605918217)) (lf 9076798002144061472918) (lf 3440987) (lf 9150503897146556252218)) (node (node (lf 1466515) (lf 7674755344256643710998) (lf 1466515) (lf 1466515)) (lf 1013431976714764448) (lf 9150359765465805717532) (lf 963882477960216652)))) (node (node (node (node (lf 1597573) (lf 963886876006727764) (lf 1597573) (lf 1597573)) (node (lf 3825655849) (lf 7674593220167616217120) (lf 3825655849) (lf 3825655849)) (lf 55531981545509) (lf 8412697168098940895260)) (node (node (lf 5704425477) (lf 7453115184498247565320) (lf 5704425477) (lf 5704425477)) (lf 1630279) (lf 2023543) (lf 981902372551442472)) (node (node (lf 1318945) (lf 6493920523659648335884) (lf 1318945) (lf 1318945)) (lf 15101206733) (lf 3522857) (lf 963872580610506806)) (node (node (lf 128654404575394) (lf 7969786154746709934100) (lf 128654404575394) (lf 128654404575394)) (lf 16711885013) (lf 3342703) (lf 9150611983537613340730))) (node (node (node (lf 13221601413) (lf 8486484176279750525014) (lf 13221601413) (lf 13221601413)) (node (lf 855786745484361882) (lf 7969786163542802956324) (lf 855786745484361882) (lf 855786745484361882)) (lf 135805726941383) (lf 1116978477548830748)) (node (node (lf 2214780937) (lf 7305586267904576503816) (lf 2214780937) (lf 2214780937)) (lf 1613961) (lf 136905708208312) (lf 1117019159478976552)) (node (node (lf 12013854883) (lf 7231799293808627335180) (lf 12013854883) (lf 12013854883)) (lf 14698569875) (lf 3277119) (lf 116555749425206)) (node (node (lf 130303739076749) (lf 8781370837496880168982) (lf 130303739076749) (lf 130303739076749)) (lf 15101305051) (lf 3383707) (lf 8634031095177303195712))) (node (node (node (lf 42333143932933) (lf 9150593986731289870426) (lf 42333143932933) (lf 42333143932933)) (node (lf 106115624206496) (lf 8191291208715307974694) (lf 106115624206496) (lf 106115624206496)) (lf 131407411962027) (lf 7516635176)) (node (node (lf 12550643867) (lf 7305649318299359805448) (lf 12550643867) (lf 12550643867)) (lf 128656552321218) (lf 3162371) (lf 7822284272944942678060)) (node (node (lf 30239321546787) (lf 6789149493632830849036) (lf 30239321546787) (lf 30239321546787)) (lf 52232775721031) (lf 3244369) (lf 1117019159478976566)) (node (node (lf 26941055115281) (lf 7231916392896497319958) (lf 26941055115281) (lf 26941055115281)) (lf 15101321431) (lf 774704900767809564) (lf 8486529200181396406336))) (node (node (node (lf 3288473609) (lf 9150639026026098540640) (lf 3288473609) (lf 3288473609)) (lf 55531042086981) (lf 13503521126143398363182) (lf 1053947873035026472)) (node (node (lf 121506572181645) (lf 7674674271766769500168) (lf 121506572181645) (lf 121506572181645)) (lf 8117504253868195217548) (lf 3244303) (lf 963864885774172204)) (node (node (lf 26940786647049) (lf 6051225691885624573972) (lf 26940786647049) (lf 26940786647049)) (lf 66526426882133) (lf 3318163) (lf 8486457139288823463994)) (node (node (lf 12013838485) (lf 6125039693076896153626) (lf 12013838485) (lf 12013838485)) (lf 1859683) (lf 1116978477548355612) (lf 8412724216084984234060)))) (node (node (node (node (lf 106663500726404) (lf 8486511196778003169364) (lf 106663500726404) (lf 106663500726404)) (node (lf 66524816023593) (lf 7674638256163890004000) (lf 66524816023593) (lf 66524816023593)) (lf 195719848296484) (lf 8486511165991677591580)) (node (node (lf 10537312389) (lf 5903624711100845686792) (lf 10537312389) (lf 10537312389)) (lf 14430036163) (lf 7986798679) (lf 117655261069352)) (node (node (lf 12953329821) (lf 7305577262904345001996) (lf 12953329821) (lf 12953329821)) (lf 6107603027) (lf 3375405) (lf 1116994970222805046)) (node (node (lf 1417261) (lf 7969903248337021779988) (lf 1417261) (lf 1417261)) (lf 1558297154224275530) (lf 3424627) (lf 1053944574903140410))) (node (node (node (lf 73735) (lf 8486511197877514797142) (lf 73735) (lf 73735)) (node (lf 1432179320012849198) (lf 7305703377987562766374) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 2040039) (lf 918828887084204072)) (node (node (lf 5972877321) (lf 8781325793804024987656) (lf 5972877321) (lf 5972877321)) (lf 972891882010476680) (lf 16577847487) (lf 954857684640120876)) (node (node (lf 8338730055520019054755) (lf 8781325796003048243212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1531272257522515988) (lf 3178821) (lf 117655261069366)) (node (node (lf 1062946280693858444) (lf 6789140491931134230550) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305045) (lf 1035930175722176523) (lf 8265105220901695832128))) (node (node (node (lf 112711552966797) (lf 9150621008329054142554) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033730115) (lf 7969786166841337839658) (lf 5033730115) (lf 5033730115)) (lf 1071986469458493610) (lf 963872580610506792)) (node (node (lf 120409073885339) (lf 6272640657369000624136) (lf 120409073885339) (lf 120409073885339)) (lf 1679437) (lf 3514795) (lf 8412580083304722071596)) (node (node (lf 88859811084653856798556166) (lf 6789194529629104635916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122610110882003) (lf 3473749) (lf 8265006138411358617658)) (node (node (lf 12886352044) (lf 7231952421693516349462) (lf 12886352044) (lf 12886352044)) (lf 1827035) (lf 1026906483658653724) (lf 8634112159970596012096))) (node (node (node (lf 5436219409) (lf 9150639028225121796196) (lf 5436219409) (lf 5436219409)) (lf 14295802051) (lf 974899) (lf 1008918473160097832)) (node (node (lf 990878240020267148) (lf 7674755336560062316552) (lf 990878240020267148) (lf 990878240020267148)) (lf 5436465223) (lf 3227927) (lf 9150566939844758159404)) (node (node (lf 10920724715757726105608) (lf 6051252713483388846100) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8120901719) (lf 3424613) (lf 8043744288718243676218)) (node (node (lf 11946721428) (lf 6789149501329412243482) (lf 11946721428) (lf 11946721428)) (lf 7181492323) (lf 8412580074508629049372) (lf 9150593979034708475980)))) (node (node (node (node (lf 4630585349) (lf 9150611997831264501844) (lf 4630585349) (lf 4630585349)) (node (lf 34638576050203) (lf 8781623044573571514400) (lf 34638576050203) (lf 34638576050203)) (lf 1062975421309026468) (lf 8486529180390187106332)) (node (node (lf 1237015) (lf 7969660047360073564168) (lf 1237015) (lf 1237015)) (lf 14027382981) (lf 16712130775) (lf 1117012562409111592)) (node (node (lf 2617548835) (lf 8191020978444014092300) (lf 2617548835) (lf 2617548835)) (lf 14430150867) (lf 3408183) (lf 105560632983606)) (node (node (lf 26941055082509) (lf 6493947550754970746902) (lf 26941055082509) (lf 26941055082509)) (lf 12765570287405265141786) (lf 3375481) (lf 8633995066380284166208))) (node (node (node (lf 1122313) (lf 8486529212276024311894) (lf 1122313) (lf 1122313)) (node (lf 1581121) (lf 7305739406784581795878) (lf 1581121) (lf 1581121)) (lf 61030076604459) (lf 1008900880973791272)) (node (node (lf 5972860937) (lf 6493974564656153624584) (lf 5972860937) (lf 5972860937)) (lf 58829979623499) (lf 16510599358) (lf 1116987273641377836)) (node (node (lf 55528088969221) (lf 7969687071156861091852) (lf 55528088969221) (lf 55528088969221)) (lf 119311307415701) (lf 3211591) (lf 1026943867054456886)) (node (node (lf 3154468903) (lf 6789149499130388987926) (lf 3154468903) (lf 3154468903)) (lf 14832803997) (lf 1035945568885194763) (lf 8265123235300205346880))) (node (node (node (lf 112161730035853) (lf 8486529217773582450784) (lf 112161730035853) (lf 112161730035853)) (node (lf 13624729795) (lf 7305793459875714990136) (lf 13624729795) (lf 13624729795)) (lf 15906726093) (lf 1035930175722176552)) (node (node (lf 18143888236557) (lf 7674593206973476683784) (lf 18143888236557) (lf 18143888236557)) (lf 44535388872717) (lf 3211529) (lf 7896125292435443646508)) (node (node (lf 1884327) (lf 7674674273965792755724) (lf 1884327) (lf 1884327)) (lf 9076798002144061571270) (lf 3424599) (lf 8265060181606887161914)) (node (node (lf 1466419) (lf 8191183113528157863958) (lf 1466419) (lf 1466419)) (lf 123710025113761) (lf 1116978477548240924) (lf 9150639008433912496192))) (node (node (node (lf 10134659219) (lf 1117019159479058534) (lf 10134659219) (lf 10134659219)) (lf 14295867589) (lf 1666396739890462770) (lf 1117004865827602472)) (node (node (lf 1564833) (lf 8781587002582412951560) (lf 1564833) (lf 1564833)) (lf 7449731143) (lf 3277083) (lf 1026915280557473836)) (node (node (lf 90067113590792198824411146) (lf 6125057704176870785044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120967257) (lf 3359079) (lf 981886980865081402)) (node (node (lf 93696104730989123407855654) (lf 7969903251635556663322) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15369789603) (lf 9150449837458353291292) (lf 9150621000632472748108))))))
set_option maxRecDepth 524288 in
private def p16564 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b1e09e85c888270fcc20945158a2a147a562c3cf07cd2b0e24f84ae958303844a44abf805e017209ac133026a12324f5c12502b50f261ed83c8933306944c6c127031910561f9841492db0b6c16c891492cf132c38e44f189e2259c05580bf13d610fc4e449678b9602dc4b3843f12d9172e4c6843f1331081648e80b7120507f60fe847704090e2624f8389079e0d8a2e4c3f10825171e18a836d066d17162b685728b8715d420944e387e2138a2e0c3b7096516fe1db83428b7b0c9c1d440e78a06039a2ddc321068514d620885350b1116e6244841e8b6b0ec4190834488f314242ba841108f20cd22d9c321069115360a481f68a93078c0fb450785060d2a222c18904590ffe2aa8528873f14642a6429f87fe0ff400b4227853e17242e585c30996089c2dc42e38902107a14fc5c9053e15a42c285490b96170c025804508d611142e385b50b760b8c28383b70b7a09bc2e28439073d141e14f85690b0a11ac22285c70b9212cc28384610b6516d62e585c30b630ee427f4507853e15a40d980450092068c0e885b0888b012c0248444873702640fb429f8b96170c283829f0b820f341cd83ab074e120c225c105097d0e6e2e485cb0b860f3422585b5073612ea225c5c908e616d425d439b889612ca14fc5cb0b86141c023804b156e0e6c1ce85bd078a0c4c18c85bf09460e041af83e5053e0d0a283c04700960ebc1db85c1156e16f2280c5070a012af60c48454957715242b445cb899217222dbc04b00922ae2288c5110b11089e11385b5893a0e7e26185ca844f011c0258049097612f41e283cd079e08c411c85c10b7e16d42db831903c2089c295839e95730fcc2234ab7862e0e7255ac3b3075916762ce8424956700bc02d4237843e08da555c4e50a7d137614984dd00812aa6200845292d30eec07c45af88ce0bca2cac4a30979163e035802305be0152289c45d0b1d10be2048512885b10b4217848c835b0f740318539079106ae1248aa501d600ac0d681ab00b616542d5c3bd096513c62d580ab09e116ae4b480b7132d0d6e1df84b284c70d6c053426184c6098424644fd8092070427e45a98486076a2d2c4a3079e12fa2cdc45f08b1166612381da8b2b027404181f28b270954148459188c206d22c7c3fb08b10b9e07782e700b51636094814c8adf13ac2b7458b8a5a11fa2bbc4b308be01722b0c25505250c7625184ba84bb158427a425b84ba096c24641af805a06bc176805c819b128c1e784ba80f3038403c80cc86370c6c18e430b80ee0c2a001c03d000503360e080cc82ff01240bf40a5838602922b8c0450b29010601b804082ab00ec0aa4055808a0152149c03d0525014e02280528583012c1604291807a0a4214ac03d0529055e01d81568587012c16145638b4a158a2afc5a50abd14d62d2857689d716a427545338a6a14ca296c5350a59146e29a851a8a1f14d428744fb8a6a13ea2b0c5710ac115662b885588b0b16442c545838b22160a2a4c5910a9115e62c8857889a716bc269407d8b5e01f22bfc5af0b0915b62d7857e8a6314c42c745398b1a15b2004c5ab001114662d585388a0b16ac282447f8b3611fa27ac59908fd134e2c9847e80fb13d403e400989a60022289c407002d13fe22f84b28367164428c418388ce06ca066c049043e060c06644f1817e27a20c1c1830a2613fa031c4f100c500960128042805300a402145ad801a010a185c4750615168e215815a89bb14f426e459d8aca16022a2c5ab0a890296023807b03f602922cac01b00a913be27780628adf152c18544d189a2014a277c4ef09c20102279c4f300c513ae27580628acb16b42ca847e8a5f163429745538012018c55584d28a77167429d44d189a2018a276c4ed00c513f610f806309fa03320bfc21f02fd149e18c83c7073114562d685268a27163428944e98a2a15bc274405983560162286c5910a1914962d685648a2316942d145098b5a154a27bc11b049d09465528250830306040318aab0a2113862ce84e0814b00e403184f70149141e2d7852489cb16ac27244e38826135623f8aa90ae50166016805889a313ac2d484e28007141c28484d109aa13742a18002956313bc031400380060102557c063052613bc2a0c59d0a812ab6013804289ef13dc2ce84ee8007000c1494aa581d62a9229ec5a90a7913f627e8aab8b5613b2554c5af0b252a9e26a85088b0f16b42c34aa580560162551c12502b1148e1de834289b313642914131825e04c424640e581960392550c129002d2a7e0ea86fe8a3b16bc28e4a9d860a29360a98a4c8b2f0c5c19b456b814608022b1c59708fd140e28185558b4a155227cc49d0979135e26b84f889b7136c2b183968a5715ac2b8852a9537154454cc5af0ac52a5e1cc8a9588fe159c2d28596952715442aec5af0ab92a4600880130815133e24d837501460d5218ec317063a09cc00485370b52133a547c31506692a36093818e951708e41154a8984be0b32095c1e303e504a6094812b09190cc60428330950f01fc04e4a8588ce12ca541c49d095d0d9e12481da86c30d9c24183609503052c0a2801694ff0f042594a7d825a06322bac5ad0ae929ee2338a79877212ca53bc2bf073929d653a881906de20ea53ac37306f2203a539c323064a005a0b0c12d02c129c610682170c9d29be0a9820902e9) (q (ReplayFast.packedGroup 6 0x2f9e05480ab1185099613282cc97cb0c5c27a40d5876a0cbc06a82cf07592d765d48b5d10292f8e06883a88aff2a045ef809103e9110e2bf844297c308740f94bdf83ca079c00b4bdd84fa02645edcaeb03ee079400b4bcb813207e25e3cbcb178d024e1df8a73002e024c1a24bd997b2082e10582150ca12f66390820f0ce5020e0418085091916be1e085ae97af12b45314bd5894e1f325e9c4c314e92f462308bcf877612ca5e3cbc70f652f2e1be8bca900b0df44024bcd865a0b3a5e2c37d17892f2e1bb87a4900b0ddc4024bc990560dc44254bc786e21ef2372c37d06ee1b925e1c37d17852f161bb880c97870ddc26387a497831bac1b886f086bf0d94085835e8fbb1c7405187b8888f130c3ee417b82f60ae42234bbf857e1fa25dec319101d2eee18b831510652ee618a868e93bb028c4ee4bb78b4212a25dac4c709861b623dac317062a1ed25d9c4c3104d2b7e1c38ade882b105458c4bb181fe0f9a5a9c31516a52ebe10d824c975b0e4456f40cf847a033c1154bab8f66132c4154ba9862e0c6440845698ad229da5d3c4c910f1146626488808807100c28c4ba58aa20cda5c0c3c517012e8e26a85c89743133436d4b978aea14242098b97066d2e7e10e812a95770c541f984f486ab0c641aa839894df15f42878a6e882b2ce420a42e195760b8226dc4db0ae52e7626687b0943b033c50e4b9b819203ca5ccc3f10ac92e5e044813903ed2e5605589d497270fdc24c846d16f7054c2124b678146126c18c83c70a4e0d565b3835496e72adc2b48440943b08f456045558aaa2dea06bc0d716e527a609e84168abf0c641e3855f0a4d0986130829c932f27a44cb441784de2c6459c841693d327a40548a1c972308740fa4b8f899620625c6c31509e92cde18b81f7083e022459b4b8b88d60f145aa4b89894212f25c3c46b046213e22b3c329168d15562b385551631133e18c83c7099d2e165c186d503aa18fa5c1c1d303a219aa5c0c46b09752dfe42784c910b92a5654a8a7696fb128c5b44b7b862e0e625bcc31714ed2dde427831710352dd61fb846d08852dce11580ff01e52dc61ba86f096df08c425f4b6d8e8a2dae265871a96d308e425f4385863e0e141a145538942154a2afc5670abe133a5b3c55f0acd2d9633984cd0d4d1016202848c96c705ac4774b61876212ca01ac3b1064200d401883488a17142c0ba4b5f862e2d7618a8834953709bc54d4b5b862e2d6223cc26f08f12d661378b5396a6155c19a4b4d969a15ea5abc26f08212d5624e84ba96a715e45774b51805a0182133c26504cd2d3e0a98051129d2d362ac833a969721941b68840969309bc5474b47894612325a2c4a508652d0e08985f6844b14ac1124b4196821324261881a96832064262882a8f9b1f3426584c7167f133443847cd8f9a131426187ca8f9b1f8426487cc9573161455c47dd898e1f7259ec329002d2cee19c8b398ab215ea59bc26b06712cd60a9820295370c5c55b8a9b066915be03b856e8b13158c2c48446966724fc4be4b3187e225ea597c30f07220f92596cb2b099a132c4364b2b8f9213243ee4511893a12fa1e4c511088d0be617c83c8846f070411b430b85f60c2a02ac02100a90bce1d982f295270c54549417f838205fa56cc3b715b115c6032857085cf00ac173400188460002576c11b15d92ca61c18342964f04f40bb85c90a1715d42854ac183c608aa001c45108e50006000800293e7128c19383d306bd24fe49f8ac113e52c5e1db83449447049c0a64553891a096c28cc405002d0e7e511816b162d09ce16f802300d60bdc12a839f0b2614fc2a085190a9e09cc1bd8308873f0b7c011806b06e20dd4139839f061101ee023807b0aa52c961b8837506ee206a591c54105212c8605d89ac963f02f44504b1d878203e258dc3bd06912c6618b8334927f038c06e893e962f059c5164055833e015220ec41d03ed23de57984a8912323dc16e8890962b118c53f4b138952134c2cf44dd890e12041b2400782a626fa000c00700021372588c3f108212c3e1d984b284e305f44e3400984e20022586c465096528de1a889b09447288c0b78a369617058c0b388ec961326e446980af14092c1e0b580bf13052c1645480ad11392c0e4e080af14212c0624c84d495ff0ed42594afd88ca05242dc81f282af010c00681588007000c0ab4afb876a03e257cc25905992bde098815884cf099c246444d889a099c167436387022b1407e83628ad316142b44af38926125426284c3098e2bca57ac23b0b492bce3a287370b4a08ec38f4a9783c2032c54b4af1894212ea577c3f308212bb61dd83e881eb03d4079802b00b90bce16482f28a6b0fcc29a844095d7079c04a81f695d311b41fb844095cf09e4143801695cb00bc0304ae388da0fdc2ce4ae182a605d2561c17d014626724f2c08d159d24ce0a9859c87170e2c561492f93ca24cc16c892e93cb0b6c16e89e4895f12741c884ae86c70c7c1e784a306c52b7e18783ec95bb11ac2604adb84de13d627a8559066925ee2ac84f492e725ec4b980df12212b661c68342857b25dc06f890885770aec15e855295af04f42094ad583b2093a569c3f302fa110a568c2bf072d15ae24d856a959f0c541b883369527126c0518371011a0d545498336959b12c407a4acb863229da564c5790821) (ReplayFast.packedGroup 6 0x1bc1518003825e246c01c890b00760bdc00c89030212040c08580fd1226241448f89070386011c1ee80751562018c27585410a5e152c03b8883061202941a7891d025a24841608421055a245400f891909de000c0a98236825b01dc09640a58072242c00c89030212244c0e18103120a011c097891b01fa241c03a810b123e00ec17b81ac80ef04bc48d82f70032240c0818905008e00e4485803b01fa241c03a81091226070c03185390216247c15a891d069e0be200cc019120e02bc441815700ed0066097891b05ee00e4485801901f6040407f8883120a247c489807106a602920abc12f12360bdc01c890b06a202cc483801901f603fc4418905122601c4052412f825e0acc441412f856201ba092c135032900e601c8157110500e6092803900de24840af81b908622b42092c12503f6240a092c125124204b601c8882824b168c0068043024a220c0578902824b0494096890d025e056448380fb01fe24141178913043e05844868909121e06c40cc863282b3056400681250086220c01c81c7124107ee00c8907016601da0e3c90902de05844874039807201be48e8205018603f4483403980de00e4483406f815e240c037890b02be12940dc406f83f602bc48182a7122e01b401b81091226071c0818905008e2ac42a0806f05830ab45d0829280df108c151403983f603f407d810101fe240c482891f122602d401c8911121601bc052835305470a9c48b41fb860207ec48f810b040907ee17f82fb122e0a8c48d4039815e241c05a8911013e081401c81fb00df01bc1b3890e83f703fc48981c70202247c18080fb120a011c2798531058207ec2374237846e2432160c367121e11d4158891a82c310ac0ec847302c2164212bc1a503b107ee210815e8373302c0ac40b985ea095c16040198552245c00c890f06ce244415a891d01fa02e4481415b88ca10ea00cc01913d9055623a856e80f701240e08ab080ef0ad448e401982b6242c0dc803d056a0abc48e891504aa00a4021890900320acc08f816312360bdc03b89fb00f6150c4828aa702aa07ec082891282b70c34490842b0b5a056a186c0fd12060f6c186890e87b70ad448e836701722442186c2af122a2ca417f82b5123a0acc2c9891b0a8211d403b854f061a0f6c080891e9743095448a4b29856a24741a889ed81fa240a4e5c031013926563ba837b0f0d25ce5d086fc927b24f44b94963816e02fc0618962924b24940ce819912552496492819b1369264e4e58bc092ef0ed45f1496d92da264a48cc919132a0b7448d491985be0b6448c497590de0dec414496f82c227ac0da422d845a041411445d58baa045408985d28bab19ac08885d492830c541b78336927f0c5c046833691c724fc4ba48cb85062ca2283c3b7071a141a464c19d0336260a28bc46714fd110e0d0817d0886145a15ec2bd12dd03864a089ed01c225da445c0e11285222644488c9110a066444548c9833606744654889911223240cf88e2880b128420249a9935a12b44d443d380b606d218ec3d30639309e0958beb0062309a615c4c509861d12614c3f109ab1354208453d89861ec229bc53d0a6d2d1614d8b44984f06240c5814c96f712645bd4af795ee10ca1abc43306ae2bda55acab5184b041c1d34c2380560182610c1e503e5307e25183d9097d25560838954983b054c0f081fe982f00dc60b407380de01cc03b88c0982f00e401e88ae894b1294568c35915ed136e18b83f304de104415f84da93e30c64568493d982e24f407089f09837020404283a898330efc1a44b29863e2ca260bc0e31279305607180dd1275304e42283711049000617f800080cb01940204b078932054c583497d877a0d2a4a3c947121525d648e897501be25f24a3c97101be25e249ec94701ba24f203cc12300f1304626186a8981f130c327466189861982476c8ed018602bc4ea48ed91da22a25f7cc0f01862fba476c0b311d9303e46980b31145303609a818c98170044053489581662252604c38d162d088e0f08222980f1fa405187268bf3185c08a85f8980b04b40ac425f84be0a725fbc45d17ed300e01c803b040530061d783cd07512ffe03f80a697831bac1bd86fc93970dfc1be86e68dcb1b945e049379396067449b436586560d92295c52b073127f623381dc89df00dc2774131826205724fdc2f706a2164a4cfc9fb133e0d4c4fe4bf787f611525f7c0af1371035e1da80d6975b114416745278196149a597c5c5084d2c1e0f0823303fd2af62308abc8b770ee459745af80ae16ba034c3b917590156034805485e7117c17943cb875e0f2a1b1c3b10b750aee1db83628097012c15d42f182ce2c1a177c2f109620bba5eec3af17b9259e3a88bef086e11cc3a88bf709f208ec4b34bfd88e613025fdc1e703e92fe611d84be97ef1d4c26187508a070c5c04683370a0603925fac23b17e712fc5f8c10104992fbe261875297bb0f341f44b71832a06d24b4c11b12d1295e1458bdc8b7b03fc078457f829615fa0d0c17d03410f2e1e585bc94532dc437e495984fa0c8c1a44955821a08aa4a5c94b14ae25640ce8a2e9297252c0cc819f12a9252e4a5819b14512fb6093819297d7078c0fa4bbf906a2efc4244be984b2005a590c2d307fa096420f496b964225f444f80af12d5205e3428153102d2c865f38b211165))) (q (q (ReplayFast.packedGroup 6 0x2af21c0c3810b7d09b604c8af7162d0026136800894c30784112c17d044927ee1e38a96925b014410980a3125916260be8588844b0afc18c80cb044a0e724afc011016e22224aec0cb16cd256e23984bc835308e456089fb076e12cc0d4824f81f6093a22fc45f0b5514ae1e2852a912308c41844349869227141928323028e050c00b488f925a26dc0ce89c685bb041c2254247848e244a16cc04d061a02d416e888f05b60b644ad488f94c20b7c4ae430d861a224416c82df111d0b764af8a6705ba298a58dc3d117f92c1e08283d1097d03e607c80f691db23b450c4b01893a2482037c06f097d2bde04c848b17212bc618a8ab895cb00340fb459588d608c42ca4adf8b0e1602568c21d17d52b260f1823d12aa144255ec42f15790eae1e68c01179a0eaa562c31506da2d6255cc3f1092e2e8a4bdc479176d25362508bf889eb032c28a43ff87ee25ea073c93f011a039a0dac0cb127e0ffc11141a18342104a02bc46700ae06d20d0c1a10af908861f982bf062e09bc4a68b4909ea155c1108ab88a6b0afc29a4ab581122e9226dc26f057e136c5c58534955f0afc13784db170214d2555ca8915ed2aa65ab81e116012a9e0308ae5005a1292550c42f09192a6e1e68920911b0f3425d4523876613fa274c3cd07cd05fe2388af081f303ec07c412184f6148a010c021033a048402984e902fd163e1a9858e861b0c344464a7d82da269253cc0b5136129d60a481b694db118c53c4a519532149a50fc315088527164e281f6873702641cd848b183108d604c839b09160d120ffc1e102a208d40ff498386fa0234488489d930a22740b38982940f02344b24a0387e22e32500c0a3000d27ee0f1822893e30f0c25949ed86e22a3a2d9c3b10b65263e5ca898e93cf22940b188a2934f08bc47680c301662fbc0b188a4917f22fc4d380b71431278e0b389bc93bb22244a580b7002127162458348936711941ad49ad814626b2071c09901c525f602b81c69273026460c848b03e9150e0ea80a3139914de13785428a3705bc47043a589861314352434b981a116215ec4c90f35038e1df834a81c302344a040dd857a038407180dd1271068628d81a080c70b7c011825500c614dc13a4265874a09924bbc7d5099621e243ac4c510c51fe643a8851103a2de43fc494d857e2a6a035c06b00ea2522498c4c3123924be0ea81d30b9d24a626187d28af3104c2bc85a711ed1e9e1c683b7069517a653983488ba7095401e40a98152263a17fc4c30ce100f601e82ff155d174618c87a6865f130c3b2432d891a0cbc1968016842f1d543f082330f35083610682170bd208442ff42178412085c2f7420d8ba2177c10685d2809b24bc026893105be279a1bcc36f06f21a42492c3ed02020f92490cbb1097d247e1758ab2923b29d4438884b06da20aa204c4610812061c22a491b816e287a48bc0b71421245619780868b1f22ec555858e8e5310ec1538a82845308e411442fb85f60dc41be873885f71ca41bb873082ab0bec0aa48c99192000a126c10901fa09340eb4913820212fa373c6e709921ba2488c26f169a2d5a220c31901961102479c187026d1866089837b0a05145630c851511e5243e2658744921b132c3c2490b88e22aa2484c2810949241e2518905879e2412295c52b044516fe18f85be920b12fc07f8ac48f9f132c3cd46198466088a2d1c87106f620aa0e1c4cd0f9d07060e181c1146111362d187c9022218621d3c44d074d0496242848b0249240e26284c310750d9e1b383ac91eb13244014161878e0c140b042f388020bca479c209160d22ee17b85929107119c587406580360192403c0eb05c116f60568be68b730ee456f45ad80622a82228c4511519150e1f8836f0a85168e08981150bf510c61f8843116722d5a2c8c4991839150e2a18a8e8b1b077c2b2456b83c215aa1ccc3170b2e0e642b7c089173515a61f88b7a8ac30ddc4ee454b84de2d242a1cac90aad00d619080350b19116e1eb8bf887ab0f544bb42f388e22aa422d846114f90b261648ab5065e0274019802b05e5060602481808023004449289288a73054c298c0a30405062e0c581368a0328244df80af11b503960658111046603942808222807711742458323064a2a0401d833d03ed110615f8569088114be065822289e70fc45ab44ef88be29fa275c23917e22da2252c45d007511d625c8a5088df05cc46f444383c21592218c36d169110ae05780b3112510861f8849708fd0f6e215815e86cf309406c430d91ea0b6c479404d925e278a008c04d124a26cc0cf89c4801b0034008809c8613128425f430197fe042460f42f9810a2cf217ac29f029204ba170c02b00b50b06028817d02a625320acc4b102b20a8e2dc81f685130cbc1968a80846f00540c6422f845e08dc45f8167140d08de0b78163117908be50188bb02d62802005c0110016053210fcbd714d906e604b81b8840b2f7c0fb41fb85122c6a0e3c467036d06e60a38548835b1c2437e83050dc50666592819906fa0dfc4034199964a20f4592837b1021058615f82e113e1056613e828b06822f6a048c1e7012215320abc27f12f904be232841e825b0dbc5a440a5828e026c0fb407788da0fdc221406f820a16f2031c2f70ac100ee1fd841e807311840db401984560652001c003122e006415488828033) (ReplayFast.packedGroup 6 0x18a21fc8e5120210fc47c427b90961c243aa80a3111d07ee19f827b03f516ae23185aa8a0f07dc2458346897f028c3a5447b9022028c39843ff8212042c25f43858cfe0afc34f435581461d1a192c1e107fd0c7e40787730a4e204a0fec061063d06a60f981f500622a1a030c06115ea11ea030c385109207f4316875301461acc0d4837106ea20a44378325062620045c6887d02a610ec0bd85070e0e026c028806102be249a0d4c38503fa1acc4248753014618b43a1882908f60c9418981a910fa054c36c41a98b820edc3a9849b086a12845c884691242216c0d483c506aa032c3cc4743814602344f28a930ab60f1427d80c7022621bc5c6838784762ff20fec385110207f41c386ee83fb0e1431686b30ea61d0c0fe447b870a1c720fec8490936028c414839313ca2a4c2ab8551078a160c28e8b8d10fa054c10181fd08f608c456e8b7a8e870e3438e438584362a0c10d838b17820e4421b815f070a1d44423887b14021ac21c2cbc102be0e12396c72d0d12054c410471d91021bbe264886e8d471434290438589921d0c43386a3140220e218fc7df16560c7c1b583850f5e17ee1db849d093f0f444904385886e0dc44a387b8863f2cb42fd843707221f5c034879f08721f442dd87af0dde0edc1c8831f093e0e14150835e8ddf1f5c38e866f02a61f7419286d982be27022ddc08d07e22442034c5bb020201a2311c62301962142368c27f0b6519ee3ce826f0f5104be1b7812e8ba304e40ba44e9875e13a22d7c36f12f50a8e2cb8b19011209ac151458d895216841f9858d172d15361fb8317170114f65c987c688fb08444bd412f829204bc547428b92b227141458bda888f052457e81f304f20a1c5ef41e989420b24246412f928209ac04481e9025d10b63da85d086ef050c102436987e613520f4c4890a9906160f4818504590d160a480910a9a12240f28ae7025d07ee0fd81f486270edc187892482f7052414185ae80af015c0bd84c706fa14f20bdc4c702f508d61df809915ee0d120bdc05706ee129c2618bb70f75015e2238b3d0986015a04fc1130da9015e263817b00ae125410984a90b3e14742d085090bfa13143e582350f620384046893f066e1eec3e0831308fa128c4e580cd079e0b2404f842d06d108d6253821d076e0e3446583250469158608885f682f7131c0bd4381839a1bba0bdcbd500ae0e0426181dd094e08740bd801500260ecc3388213094e08743dd80a7014608d44e682b5086a22ac0ae816b137d0e065ea805708ca2f3a17fc1d10da109f649c827d02f5015e2df84c709860bfc24a82130952168402b8bd50a121ec42fe80e10cf61eea17fc4c317aa125410984a90b4215d4577826b098e0e04253821d0ac21eea02bc4c71252125410984a90b4215d42098139094e08745e582ff027a130c25485a10aea2bbc135841302720fcc2c38b6f00ae1b625b7c7b112f61e82100c1e10a71027e04f810b16de08025a1c4c30e912cf626384c30e3d2a46046862a94af2a445a349cb894e193e4a387cc8c2b121459e43b387760eca14bc485167a0a5c5ef45f78bfa045430d45af95d60bd409784890149112e2fb811116861f120fdc48b03f50ece251864e84db295c13642c9890a112a06ac01301a906f61d982c882ab06f40aa457f87aa304a000c1c5000105ee2bf89ca80af015c0bd85ae8bef17dc08a861497832ffc5fd80a696d30df41bb8768859f0b3c1d64ad989862e52225c48b08950a3612d80330519298e08c80f2880712842014553850a09dc5758b6917b60cf42a9496992d22b62201c40314c52ede15d87cc97630c642214ba58642112e1e6844b18012e8e109857883f707944ed81fb17bd2e861b583ed03312e6e560810706112036051880c8f4b08f44aa83088ba317443d24b4d879a2f7458bc0ff097d25a6142827713b629cc6044561871a0c942b0482d8b2e20b2482c14515c91e9e262874484db02641cd8c1902962d3211ac5610f7506be1c683bf013209b411a87a712d206bc259421984260862327c3871209086610c864e8ac3084c2b04325814e2ffc1928b1694e329c433882110e3d2e561bb837d101d2e46250887494cf130c533467b8cf6251a5c6c3d11299251e23980cc8cf70a6c2d283cf070e04241b044938926125439b464387ee187a2edc5db0c86014433d488b928e305444589ee97170fdc5c0c2bf0b111cd6248873496e7026449c81f516d30a1413b8bde86530ca41af4b6785f20d7a59ec48b06bd272e0f981f9012e2f7a005c1f303ea002c4e54ae583ca2b922f5c4c50bd516260f085888e6b124c24a87348c2f014459e4481898a185a1d3c3af09020e9a5a6c14514e52d2623385aa967b02340014b39898e19c2446c463161d121e1958a80874f121c1e683a711191d66263875896530b342894a75810602721bfc37d06fe20621bcc46514e90dce1bc8372964b04442fc480986ee0df440443d586fa0ddc4054117875e12ca07ac2bf01962dca068c117076a034407a4327864e0f521d6c32107620d9e1b380810759298e539848c86e71a041b9868493b7026c53140af93b602bc4774abd8102036254dc4c510d1299e262861a90770dfc1bb883a94c7025400b4875875e2a6a2dfc4c3098e1f4a1f3c3bb07a20f9a222c4c310e906e6040809c81a7078c0dc844501a6)) (q (ReplayFast.packedGroup 6 0x203c49f860a84030c6449c839d019617742f682010c4d120e419881301c21842043c98d17ed00ee01d848303ee04e404385ab02ae0dac470408783ea120c0fb8139040e021c46a830d0969021e0fa821d00760d1c0fb8387010d0d1e084810b17f9021e0a2814b14e6021c1a34387820e0e1a1a3c283028a052c539834715020a7c15382d104d1251e34f86990ca2177c4ae866280ef1a9c435878703a201da447c7350952168429284c3098a299c41089030fea21343c280cb159500ee0fb81f5090604e401d888f061a2352447c207096a23522f4c245122512d639a84c30952168426285750d4a218c4348ac70df500ee0fb81f508be120c4c6820700760fec1418b290a262fdc246834700260ae412f84b5091e0dac05380d90bd2191436c81d909921a9c41e8787109e223c30e45e98952168429284c3098a299c481884d128e1e12241c3b718120e34241849e879705140a582830bd1044602b8bab02222d7c2658ac30e421f6c3ad87df0ce6123c0f0815315c509c640d826f0fed04162d281050795082e10584cb11e21c2413888808b171d544258881105614bc0f0831509360fcc2c543ab89420eac561c3ff03220b740888af715861f3a57bc6e515ed2b0e26585ff0e421ef43e187df01962b0a584c3d102fd08864bb822109961e6c3aa884b1792220455dc82b11860784368c49b1575088639087a30f7a1d6c3e187df178e1ecc24d82208b67154c2d941b58bfe1c840da875a8a6b1e8c3e185350fbd101619086d1080a276a1d5c30f16990c261e683af075604141844b0386aa20f24aac1e312aa2ff257ec30f01d12bc64358af11079272638488f1110205f44e448878c52211442b852710d51f3e3e7875a8a5f18bc3cd82170eaa14bc42e433996be0ce2088c7e10c5e2f24088888687730ee448341b5836a1f0a1d4c875079a13a424180fb07512bde35f86cd0bce1bac36d86f7046606d2074c0e917b90896112879495bb1e54314884510ae1d3c3ff8a610e09230e461880295b72b6c26584cd10c50896314884510ae1ffc112870495b71f1426487d295732114412836d10d511664c68458875b0b3c13383ac950f2a1c2658a2e94af1e543b387750f1e16ec2f9432b8656295a512c26f09320fc45f240e9879a03a45128b16885b1b6c39087db0f461d6c21687c30fbe12645c54a8f87e20c5456d4a8d875e03ec1d54a878db617fc39087a30f7a1d6c3e18a610fbd12fe25f884094f3132c3ed4a2f9102200c3aa884b0e1218bc42e8a610f35289e2368440944b120c6004a0190ca21bc40d8b7716b1115e053819908ad272e2d982ad0b69157e43288531082157c3a549c5967e1f8222bc39312d5101e22a8457080e0b324d8c18d002a0b324cfc4cb0f4524d623083d308b2003c1664893912624d40558002933b06345944981919226024c8c48b090a0d2c12c82c90599114e25a82cd08a5263e015809c928f0c644a34989874212ea416c941105904b63fe8843025a208a2f1c1150bc510961f8842492db131c2618b3d0f421f043d887d903c20c5c1378c288eb3130c3ac4949890603ec600494781960e721d8c471094205fc08684bc86cf0c841d8809906cd24e63b98901066d24b6261874c8bc704442f1437d86fa0c5c5894929831e08b244cc26f16762d5a41dcc1b01390c36261883a809b226418680ab0099249e13b89da91132e545e44011802202ac44449258f3618bc3aa882b036a2172480c5f1011a1dca476c42b1612067c47642c78136240211bc407046e0b1a491c31518510c1640d882b060a1f9248cc4a508ba2fa41a5490194e625a2478c7550146212a472c6050eea1bac3f2881508f60144065892291c3235446bc4c3104213143a28ba310c5235632288d3899220f43c3874710ca213c43581e111a51916322887106ea212a469c319157122e6261890314ce13143a286fb125a1fd237ac6190de9221e415862f10ba140c3cd459b8afe22e220ac82b10ba105443c42d9910e0b6405187e8858f0b1c2cd48d1904a0dec43548c384de20aa45cc8570b2e209244fc62f105621743cd861910e1226e264884e8c8b18bc42587550f3621c44ae885c82e319140b8816d14491916468816511bd185e2618644887f1a3432386170cfd0e161c286b280d722e447888fb1126239446988c300d6037c0104079887e01e22b3cb0902ce2c0a03cc89f11722384472889300f223c2243cb470ace121a44cc91912da2642145c89902c6226a0acc15905150d0e1a184b1083d07ee0fd8938885724d421589488003059c00048cd89861ab2465c74709921d52463cc0507b62fda447c1d10196267a445c2ef05b21c9a443c04d0c061d9c37187ed02fa032c4ce480185b22002128c05904a11b6637b86bf0d9a1bf4378895d0bcd018e44386d900c5221e0b8816d14f122162618218818b031452280b7137d031606280b5138106764d889bb033a249a433cab306f120e60a9888a8a37146c58588d302d628ba28dca390a36289a1fec03314e905360a6816b131d05364c480ab138104a60188129091a16b41fe814c9043130c262886c8fbb130c35847d78026003c04e47b98b42142419d8b408f6b130c39247af8d6a1e7e26486a6834b069454647518e121d0e26486fc8db3059446b819d110d018e46788d5110a231c46888cd0846) (ReplayFast.packedGroup 6 0xa1c48c40138016079c164801303de00545408111076e256200ac01316a2002c0f781eb03ce0b2406c848b090a04c422e85c10966014426184c7048a17f453883e11279004e00580150592004c0884015891211744c884a480270794245896880170054094800b028a04a40098015010e07cc09c803b011222344c68085044a094448e8269067109465a0871d16be09a419b885d10e21e6c425862f14a21542112c735098a130c4108b4118560a0c3c2886917760c92042c3fb010a089404141458252005400581290076021c00a801303e60944018813915460b4c16c814517da0b043d74339909221bc1b6882885830b9438e82690e121e6c43f8755058218ba16cc3c309661174517841d0ddd0b4e094803b00260b1e0448735058e08de11b83a4858f24c415cc4a90b421424141c90312822d020a2c1f3028a0fec196818d044908de1088c2a825304a42d5843a825310ec11b808700760054188801303e600a44c68bff012a09440188145050629cc0948225070e0ae420d8b6085730b4440082d9111508de04380150076004c5ff81f304a222e2112cbf7096e0764125420d80ae1d4c3ef84190c59021e01d87cc810b08dc540890880f313a44a48874807710ec00a801303e600c40a282c70372027401d8085180100ee0098abd00f200540f98145058e09445368aa301122ffc3eb808705a6083422b8a2f0572089401d88e4857301841078966841b221415c408787f611740438459175a2ca2028c2cf00a208261d086da80a30b3c0ee8051041a1f3c10487a30e421f6c21f87c28413132c104875480a301443d185ff0e422d3c3ed4051839a132c4ab880300a218ba167c14d0d6901e653682cf00f20f341d78a8d07520ac41f442cf88ba045c22e83fb002a004c0f984590b821f5c4d88b28833b1bf43a3886b160606720d9c55f10a61e3c06586248347251c353406b959e0ce413787e8802b10ec00981a3043a0054006815d03320e4c0f88bff040e06cc0c980e100c20a041c3806b111a1b64264874710d61e1c3538b0302a605f44dd428193921e6a035cbff0726066461187af001a05743a1894b0492090c556831100d506ce006815d03320e4c0f88bff0112129401982af05020aac0dc8c2303661ebc278824904860634035c56700d506ce252826b0332081c3dc88f6802b004c0f8821d03462ffc10385ab0506308c25281b300c21ebc20e82cf002a11cc0ae819300ee21fc3aa870911e2067203bc743099221ac03b8b0308da24da20eca2f15ba0fdc23683a385ca132430e883d0f0e110442741b3984607c45ff8207074a06cc167801502ba064c14fc4c3098a240c37d874510d2028c0cec153033906ce186888e8347004c10e829f0a260e7201dc03b083a179a01dc03b0e0a1b3437886f70dc60fdc513403b96be07441d1817d0346155c4f2859b0e722efc01d41a3836616140d18b7508ed144e00687d714da117408b899c853f07c4575809b0b820b1c14f845d0322057c09b44f586da1d1a22bc4570c8d0dce1b986a70d320db434644f1894a0ab4157851a89830fc44fd44578d3e1acc2ef86990ca2198c530867e883310643cc441d8c26180c30685f30c5217bc3168ba9057e125c01d441990b613d443e43a38f2a1c5c3c087670f32054c15f805100be25421d0c6bf0e0a1b342f384f50ded0b2e1b6860c851321743f086b510fe1e6c3aa84f50c5d09162618bb5098e2cf45e186710bfa1e843ec805102a6254a0a6c4cb0ce501e602b8a86802707d421d821d03ee004c44689cb0c020e4c16580790332081c070806116a204e420d84b308e60e8c1d084c1048a238c134862e80f31074009821d03ee272c1448601072606641658347040e2234070806117da2d440a5814513d604e420c8079122a041c23984c1048a265c2e5814d04d3132403b86fc80f3005c13482a900f105364e4890081f7132447840e183321cd425485a10a122d0453380e1120501e60cc8393043a115c4498249048a03ec239807909e205342ed42cb83ee052c0a283fb010e117419684b70966263428982cb07462a0448a80fd15a9180620d8116896b18bc18fc4c90c390b9647a87f680770fdc2c44013807607d40fb813900260c7c44f88d303ea081c10e81f7027200ec009898d063e12d41728600896b227c0cc84b50db10b9623184b3050207dc0a583930a26097c1728043056d18060cc86d9113e04e41e184b308ba12d603084c900ed0c7e0cc820709861cd425485a114ce142424185250a1224fc18f8818802710ec0fa821d00260e7223bc0510ffd089623b8225092e126439c439d84762c6a15cc2b90986222215cc735095216842cf85090a4a147426182010906099c49f862b057e1802133c827057e1f8a009c03b03ea081c53681f716a227ac4c68b290a26004c15c8267014e0364247839d0dca0bec444857f098623941b884b50d3218343f4877d087f054c065805112750e765a889eb02720e74472843f096a1e6c31788f1019602344b0443f91ca12d421f86bf0e0a1b342f386f10c8e054c05180cb133510fe21f85df0c1a17cc31485ef03a207840a980a302ea1a8c101443f887e023449f81d10006155c028850d0ffe2b8439344b58d3e1cf442b88350c26054c0518a06873b1cd425485a10b3e1424292851d0986080639a84830402)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c4178b931065080656c84c30e6a12a42cf851d0b421494284881304ce0802109c14908ca1cd45e28967095207842d0859f0a12147410982a3025e20c2109c72d101a080a102ca7b16d21cd4102821300c20924128c4c30e29092610884a90b42169c2c182490f1211e43b0424987ee2e4c480876512221e32109c7710f161d8c3c885370ef1081639a84650292111c08b8207095216842d385090b060814109812f05461dda109c7730e1a2e4c3b742058ee204bc3bc414581c2004c0a280770d661abc32886630d321a342ef83f703c20c54269855113c905161d28c0f001629ec00980e10fba1cd4124814518220fcc10282130bb2260c33c421384260c5426186968427084c1064145828a1972124c7dd08ca111c08b82070cc20814122820d1199091618b8bb8841b0fdc22184c30b422e5447b420589861a2a0fec77d0f321e3c3c38775158a1d9a0cec7cd01c2004c0058a7b033a0b241e683af043a07cc0fa81471075067602b807716ba067410681ff07ee07f439c87170bde1d543938a270e7907f63e781e103f907fe53c887e83fb054c1fb859d0ac611b4294852e833b015c167419390d6132443f407d841e07f2035c15d13d6308202fc65b08fa1d7a009c00b08c2004c08b80e100be01ac03b807d032606740ff81e70e6107fe2308117110607e60f0891d16821324172886b107a09bc491419d9696207a0c9c07d00d601dc00584610026045c070805f1196118408b8883030f07845a080e7030e21fc42588c31405061e26482e510d62a3c41e40e7974e219203ec00b08c2004c08b813100d70384005801308c2045c5e9800b0026118408b8c2b0016004c230811701ce01ac39a800b01c2004c230811700be01f4441812d8952168428484c3088a11e409687e707e2287a03ec461022e2d02035c00b08c2004c08b806680bf11840a483fb118e017c252826b050e111c13c82ab055a0f4c103820517be061c044832d091e0664035807d03260cec2a8855b0a3a13ec0ce85df0c3a18a42f7862f153a180a0cec8cb03c2067426488f10226031a0cec6a710d620f41aa8b34832720943988305149a1a3203ec7950cc61c5c3c3879b153a1d9a035c199088e081c15c401381c2002c009807d00d604c40d98193035a0dcc0ce82cb0c3906760c981e7123a01dc5ae819d0b022dfc264886b107a0fc40a98a97069e109a0f3c4f50e7106b6098819316ba06b410384b5119601dc0f081e710d62bc41f8813909a62ad40fc41ad896a067428f8581119601dc5bf81ad03cf079c264884a83cf01dc5bf80cb078e2a5c2aa83f1081e234c43f41ad83c21a9c435883d02a60fc4213820306a62a5a0cec0770a4a221c1f884430e721cf42938746832701dc5ae882510361814398881109822052098c2bd0f0d01ae070801317a6002c070801300fa01ac222823701b1039e10883a481b31cd425485a11682036424083f101ce110c2f540e7862e0c5430340d98e6a12a42d0852509862eec06c84430e8a1cec293873681b30fc454d407d88c2017c4f8406b8026019e26184c50f090186261877280bf0524484404f843a111a009c0e10b6204c4009806101b2013c398874f0bde1c9c17d85ba809f01dc5ae81e1009e15fc1f884d309aa15440c9833300d5013e0f0807716ba064c033805f041e013a033c7ed0c061ffc598893e809f0784137847909aa0cd428f83f107ea154460181ff0c52211442b8a990196023407380a30a062adc03e804f00ce012a0c9c077104a2044346847b0842054c10784d90405036603b881f0d56189443988410e96054c0f089e5041e12fc2a8851d040501863be877506e2295a009c1310b62038439a80d90026018417d888502b302144bd87b4810b130c397406195b201841088085010f130c33e408589861a2c34b85370d5901860f084a90b42142403084c3025a2eec5cc4061898614240968813010e203a009cb4301b230441088809010a1cd4254859f0a3a168428481e100c2004c49f861f0a72182206cc5b102b2051406c870d0e1e1c4c29b870a81b31cd42d881930422077c5b480d8828b195432f86570a6e194a06cc1450952168406c831712f615941f8876081b31dbc06c8768832716c45b48193040e08440f986550cb2194c09c841683272da439a85b102e312a426185a10ee611e43b2415989861e320a2c76b0eee16bc3ae4131801616c4070846102920fec2528935030e04c4143844704f20aac156820507fa114c1f5824910cd04c60a484a50262079c573413182922f82094c25d099d0446264878681c3002c0bd843a81b30c645cc408787e22ec2042c4c310a101de03b8739092e1d3a03bc49909362112031c31506d10186261881c80bf19fc357868d0b76177a028c82d00a20c5c269893f0c861882028c08d0c1d004e343869b127e175a005c43b00161214009805103d62fd2028c00b03ce0794573848b090a04c42448015083e064c231805100c2018c053839303320a043cf805f09920672031c2c703f2081c070406180a2002c0f3801303ca2b9c244841f08c600540c9840d09161214098815906862ffc0f68c23056a0a9c1588473010a1ebc030817100c606b2030c06100ee09ea042c29f074901460058013002a0e72009c013007729b43e6401380261f3200ac1e703ca1224242848b094a) (ReplayFast.packedGroup 6 0x8d2003c43b0076002c08b8006820b0e4c0cc8104800f002c10e827d01ea015c223842d00c601ac5ec8347099623c443f80070ea9045e1d987cc81eb0ec407a410596ca2f644e2821d03ba25cc0e88a5a81eb1f340058bcf08ba10ea01ac49902a62cbc563400b801600d425180e187b22fe206cc6c90d8a1b1c36183170b1903361f9837c818f100423882f3168901f614d84a3080211c41ab817e80ef1324437886b0fee213c15f80d880c71abc32886630d661a3434f83850c8e12641fb83170b11014626187a7092a13144108b410df621a43c2884d0a9a1fd201ac00b006a018c02883b100ae1f8426688710576085c08283b906d62492028c063006a01443f083b100ad01460318035001601441d8805711021e6c317880310f20fcc2668871019a0aec082846b105603d442e40638016130c03b84cb0f9a0aec03187b280ef002c01a80510762130c26587d50f9a1e8c06682bb020a11ac3d9826f0a69018e2d28105077208c41b581b480a310d401ac0350875013e26686a4806b013c005864f0f9a002c08280350512002c08284a305ba057c0ee814d041207440ff84cb0eb61c842ff87c302a6032c4fa40358016041415d875900a22bcc01a896d0b7d014600587590946041416e815f09862ce401a8aa7176a131c59e87d90f8217f421f87a0806b128c1e78b170b71002e03b811700fa014401a800b086a220c06381fd0e3a018c48e88790eaa2aec42540638e3a039c5a084c90e8e20f413881e10936018a063c4a108c211c40ac890a80fb01dc01a817b0016038402881170942067411f81570272050c3d7818700fa0dac0738131025a1d54317887111e2044c10784130af6135c0638089139504b609c8413099215cc3a3883d0a3a083c2b5823117e607c44e54051801601dc08b812d02622d740ce84350366014438e83f3034221743aa862f109621c424d89fa83432d74028871d07e6226c264861d0e8e20f406581e1093611fc54b852d078a2244111419d822e1f32096c077001600d4070817b022e128409681b30f9a08fc5a4819d00fa191444d831f07e613241d18747107a11ac24d831909760f1454b412d80ee04c408bc035001629ec08b8309025a01dc005803514f6045c21a84a103421e643ba87810ece2abc3c741a183422e340f3858a8343002c25082dd006a045c53d82d1086a01dc43b862510a61fec06582bf07fe12fc4d0412d801600d403b8a7b02f60edc0d0812d06d607a425081ad034607e442e87550c5e212c10b892101960c6429541f9806a29ec00581a1022e079e26581e70e4107a65c6897683430c841d381e8825b01dc01a8a7b0016045c0bd82d109420b740d0812d035a21743aa862f1096220440180cb0632078424d83f3152904b603b803514f6002c25082dd022e0b440bd81a1035a002c25082dd006a045c53d82d1099607e44b385ef0e7a04b439341f9801600d408b8a7b171a079e0f0899f0bfe1ef43ef87c309360fcc0658319152906b65c687ce834321dc3c7862510a61fec096c0cb057e0e344ff407780ee04b40fc41718986124c26283a518562d04431847d0fe905664c484b2825b002c09681e700ee2b6401a8a7b0016045c21a80770986124c10c88f70b42142429281a102e205640d683f308862eec5de8482835b209c42c8a910b2d045e53d84a108021184238817f1216045c1328aaa825b2c2402b4077806a002c0bd80e100ae04b40ab80e1025a050c0c3836b027201dc46b418786c6249c2da4157969212842d983ad03da2fd2096c0e100ee0c34009c4450986124c00984c5104230ac48185a10f0a21341f98bb081c31284200846108e2242c22a8409180a10cc15082a705320d8c4ed8157151101de2e0846100ed00d601a81ad033200d409681ad01c2002c2508187086a1ebc0c8823f0726039c03e820107fe0a02100c1110e8507e6096800b086a20840cc84c3092608642628b411206218c18a858c83cf0f344a641ad830e068e5c6800a83431e3431187f8830f1f3401a800b1612015c25083ab06122b0a01ac0e1025a002c0c381a3047e10d401a81b30c8a06740d0811100fb01f43a941a194521b62088c13d03a2068408841a3830e1f320cec6a70d320dd40d1418780162e3400584a1025a03845d28a87028b0e34189412f8db61f7c0e8817d14a9038600580e1025a015c21a84a1028a11ac097414598560c3424a8445002616842c38067098a130c4108ad30df500d6250803516c216cc1b3846901360b145ef8404825f08ec25e412d8762002a070cb0900ef2e3402b405188e208ec5c44013846e12a2005c0e100160144096820100261cc439c874f0e8e079c3a58431035a220c393401380160384028812d040204c4009871d00ee05140f0812f08ce2c3c5ae81b3035a24741f98ab908da24ca097c07701ce07e40c3412d80260e740ce40d995d22b7c5c94051825e03845e9812f185603840a28013025e0804005806716821cd410881e1025a12a42338b0f0b42167c06c850900a108060a2819d01c2004c00584650292111c58683930332057c4828b71004a146c121891f05c6256a097c43b0016004c0708145040a29ec39a84650292111c08b82070426080412482fb09521684284812f05461cca124c2490afe201418b820c8493052423284a90b42169c2848583025e)) (q (ReplayFast.packedGroup 6 0x2fd40fe80790726029c21483db00ce03ec4e089b902ce058c45989d5004a2ab41238afa80f3194433f86ab0d321a3435981e104de1b4203bc013009601740058007076a035402f8199005a05c2033c143028e07ac196406380ba1f32030c3d70975017e04c8349050a09dc1bb801680bb004c025800706120146016843a8097002c003846115fd00b60058007076a2c34009401590362194437883d04e22d4a009c0130016034400340138f9a002c028800b000e087416481f500f20ac407440078026001c005801507822c5428b84ff005a014402f804b16ba039c098871d07e61ebc02e8ad7022203d42b9885d0eaa212c2ae84ce80bb1afc37e86f70de2078403b404b89420382016c00b00ce0056005800700c20054009802d0096018c049804b168201741724077893604a202ec4a101ce2dfc02e8aaf0a322802031c00b000e004c0308015005a012c21d405d8332128c557897480971194586809102920d144d98447086a2c8404b830101de03b455682f506f225bc13582ad0556090c4ad84a30332045c215856711f623e445982db180d00b61d8800b002a11841ad802d00c2004c025813100ba1ffc39387ed0fca1fec1f881e102a6126418b820f08fe159426c858104060534603405d800e004c030800b002a11841ad802d0262012c5bf805d01ce09bc0c9846106b62c442b9857b0a3a15b42ac8b190332128c5fa8207029a0dec3a3405d80260184005801508c20d6c40d84c91055012e32886630cfe1a3434f86ab025e1aba016c8c7010d00560098061001600b400a804b00ba1b8c37586f70e0e264c5ad870080bb012c00a800b00c200b400987af00ba22042d18879118604f420a405d81ce132407a404b8016004c030802d002a10d446580630ea204c45bf8077110220ac43f812d100500560058061005a004c02e843500c2004c465801300c21d44042801300c2002c003802d0f5e231c03e84b116fe2d0400a85a310fe200c2e6820f02a6031c06684a3041e072c0e7804b0a3e0362025c499062e142429284430b2e0fe4047808b02ae012c1cb40c790e2168c1c9884b11e20f1c4e0810b14a500560098061001600b43d7808516822dfc0f083fb00fa12c40e880c706d623440cc81530932083c00a8487166e155c2a8850d0a3a05e405b8202802b00540a58296818f02140098061001600b43d788c700fa12c406384c910d6083c0a980cd819a03662c88231183d033628f85210a1214342e882a2818f0e4c264886b02a6076451c408580260184098407d8016018401680130966117402ec3b111961ebc02e81e116fe039c03e86e30dd6264c512870480fb078409e8b41062e0b9420b826f11a21264614405d8ece1dd43c0878f0d9a26544f4402d81320efc07c805d157e00b2030c00700c22e34005815b179d0186005800700a308ec0ec84f680272214003800b00260f0427f851700c2014403e8c2a80bf002c0038b1500be10ea03ec3c1023616e40a2830f12ce2e8457688f70af20f142d085090a4a01f409e86490732192a03ec6b907321ada028c061000e002c00983c109fe2c5428b82d700a201f402f83a5010a20840ac83f303c2125447b85790b42167c09e813f027615d42c384430a3a2bbc2db8c03063613143794085874a1254410815901b204f42bc4051800e002c028801280fb002c0098067962a10ea030c0070016004c58a80510889017e25083c101322dcc16e85e901e5014618780668027221426280851856021403080510016024c009807d088a056424a88f700be16840f08b4108f21fac06687f280fb0a6c25080c700fa0ca41664013810a002c0288061012606641d88012812702641df835b076211a41a48553050a09dc0a182ad01250586264872e82b3130c1bf4157878a2fe20a6c5910b2a15a202fc49500be1db2016c02d073502160038b8d00c1019e1e88aec80c310ec028c435000e002c030808500ce014423284b3068a111c04480ef06f2090c4ad84a304490146033806100160214028406780c2002c04283a500ce0534261837f15361314426874502a608440f0849108ba23dc2d085a70b3e1424286851d0546165c1018139015605da0a6c00b00c202145a0408787f6111c0488149068a12940f688f315cd021604c826d077e0f2a030c00b000e2bd40d78bcf08ba1cd423283bb0236021c030808502ae24b40a683d5042223dc2d085090a4a130c5dd88550ffa0cdc2b78a7682af130c43d414d8986208a042c085029a259c3da83f705f6130c35e873b043205f415f83c911ed05361088153029a130c5dd820c810b021426187e2829b078410884c3108e0dbc47b859f0a3a14c2042c0851766130c1fb880f102605343744061865e2bd45e7845d08ca021c0308251179e11741dd811b0422130c3cb877f0ef60dbc47b85a10a1214944a0856f16f1021e33088cd010e1cd40ab8c0f048a1cd430b84c30d622e2c34e41578d1218e432486830d020fdc0a6c2bf06321622097c3f1062e2aa2096c3f7062e0afc24c8588822f1ad433f86a70d3e1a640b086b2800f001c3e640f590e221bc37e81110d4d001e00580f500ae001c08b84a117b208745e78a7b07660ffc0c889fd0259045e3e6812f0016045c07a805707660882097c435000d04b616787cf041604bc3f04117843a2dca01dc21d03f6) (ReplayFast.packedGroup 6 0x86c01140598a3a15ca02ac90d0ead014e00383af079a03b2023c0030c7101162b485c5162100de1ef8b16805729bc2e4402380d60012010c685171e1ea43958b41086e086c40b815f003f083c002401b922e22f200cc007002f127410d8bf4800b0014504801911b6006c00b807a8033005c1598a42802f005c00c802511b5006600c8017000a282407f80fd003e26fc08e80ab049606ac4c3401f802e00940028a0901fa26fc00b88db0156261c4038a7b1549006600b8005141203ac4c3801f0032236a00fc025002f005c51e82af11b6001450482ad003703f40624017929e005c00d80051412236c0ec8197020203f452389bf018a163c07d401b802e236c4a78a33003e14ec00b88db1466253c00d801f85be139c2a3854f0ae201541858197033628845248a31024e11440c78a41087a02e200dca3311b600dc16f8023008a0014504854109c201940b7801b147e03f415380c48037095417b8293117609d424b83f10b8616040aa8424803302ac07e89be802f253c15a82a9148a09cc51f4005800a236c00b8987017a0ad45224017800a2ab446d4005821e00fc05d80c30a02261c522807f04c6005c01f810f0186291407c80bb130e140451f8081004200140d4833f147a007c0848a3b13ee011c03f806d006e2b040f9801900b209344cc894f032e070406f84d080330954023806d006e28cc0dd8ab10a820a441a680a6800b042403f806d01b607cc053835906ba03a451e8a3b13ee020451f807f006e0d341ac835d0036253c0158005154204d400c4021807e043c0818500802f005c4a7803f021e030c52280f90176261c280807f00da04240818bff04c627dc1a68a3f0102037c4fb8a3b148e006c51e803303de078c5ef8a2104a609640108291148228c429f8395024a151421e82c2803728ec00d8045006e164c29f854109ca2ac402981bb032e0764519407b8562290a00bc489090a00fc08780c3148a03e405d89870a0201fc03680370056042408189f717fe098c00b838314e9005e0408a3f069a011c51d802b01b60014099801704a60a442a08ab1037628cc0d381d716fa0632002ca3f146213f403d8005164503ee1538a3e81f3042c28040f583a204f4107815301e7142c56340ef877e02641a44015802a146a076c3911601004608080c680070044001898080fb01f43e9866d03a21b5a074c25b0b59039e25881db036d012e2fc804b02261f1a072c5f7022615843e540e187b6029201dc03b0bf903762668670812310dc0034015812203740708163002a0d4445240e1919e0d4445140dd873e05bc0b58a3681b303fc0808510819f02fc17880b712c9031e4b58963018e16f458f40c792c6225444b409b813607540e886ce81371ba40e687b0812b02544e889d3125609cc4e7409581660252045c05700272ab40458bff03e207b425684ab0436026c21b843903b609840af80c7019e0f0428b8a7f09fe004c0c889dd05d20bb415b40cf84c2033a063c439086e146c06680ed01d60984067851709fe031c0c8895e812302441a889b513c622a204dc4ab095a022c04d80eb07cd0356265868a81a319d434086930d2a136c347409b81362f3a067c28d00cd022e556808a818f1b9c1b8837b0dd9025650b8945142609cc50a408b886e12ac3eb829d17fe07c40f684ad0872086c04580c7056e03442d4811d0fae00340ae80cd019e102c0ca8a75005606c404a40d1823a00340ae895b019f076c06680cf05c20b9c27f40cf8072063404ac0950025031e08e87d7001a0574044828d07fa102c0de84ff05d6076c067408b886e12ac3eb829d001a05745ff81f103da02242568439043621d4198848d081616c414682b701160b8406385a9019f00e40c680cd012a173c31e86350c66039431840cd934e146a063c3d10a21023e04782ff0f75029627c810d16a9026e58381191599025e333866d0cca19bc26d8668812b257c47640938c9a028c3484091802a28b2047c1d50701022e08083e31241021e1e88076810b0eec5e88576810328fc17e8a4680fb01f40e68a9e80fb19040e986a880f3048c0df818080ef11cc5aa406786220ada031c6a5099619aa030c4cd099219c2001c0031192067c4c5405f83be138a01ac3f100690176191812080af2b2400340518776298a025c23f164900ee09e80dc80630aac15683e4805b129c00340138c7e133431a400b804a0acc1774007800e078c06780070016004c0f18229031208e43d289548027002c00381e30452004c12b802c8027001c0f1800b0a9208e45cd8a8b0452004c0dc8ae5006610ec252818e8027001c00582391736004c4aa402d800e078c0058a8b0472093a00ac39f11ba058c4744013800e152404d81e300162a2c0408239173610bc21d84a5118e062c573400b800e287400381e3002a002c01680310026061401d81b9045608f4003403b83c6029404a8402805b2e7c003401595a2001a009c007043a04ac00581490875002e3e6800703c608745f5822d025600c45118127125211742e081b9047a08aa003c00700260c9c00540138026001c441802d000e0054250845a805b004c003888d0875005600a800b0026001c02b821d0076041457e82c903e900560098523000d004e003800b064e01740058007076a004c02580d500c6017c0cc802d00ee005402884a100c2))) (q (q (ReplayFast.packedGroup 6 0x1edc0168461063a01540c4840680270044013800b000e10dc21c8a830436081c0098023005600d6265804e805700841198adb09961fd443484f300b21642009c0110042009c003843900160034000843702be2a0c10d8adb099600643fa886904de054c022802b08d6004c069884d09b621b2013c00700222a0c10d8b6c8023001c541821b0992004400dc4cd0e3d00462648007086e2a0c10d8011099a1f62008c4c90032054c0038a830436000400680270036004401a401b81ca045407787b0802300340008007086e057c541821b003600ec077811d00220acc01282a9141e250c1398a0c8077132401380071506086c5ce4035804e13240068001000e10dc0af8a83043600ac07787b1022a0364505402b823a03945054027899200640058001000e10dc0af84391506086c26687d30e3e1e843ec826f02a60dec525401b800e10dc0af80d91421004e0f1800715060c9c04580d68023006c45e8301017e25e2006c0130992004c003849d150610e400683ff03e204e40058001086e086c1038019004e1c0c35e86ff0b92054c2b9857d0ada143c2b4817708d600fc0088b54804f13343e9871f0fb2054c01a8b27051e00fc0334013800e10e421b8a830436081c031801310c61bec434874500961f2a009c0071506086c031802703a2004a013c0071506086c21c8437001a04e4031849d07fe07c40ee815f004e00ec37c86bb00561b5201dc0071506086c10380ab158e15f4287817502a62daa013c73f10be054c4c28a39015a26f2006c0071506086c0ee8001086e057c00680270736141c08e80a7060200ec02080730baa22fa020c0071506000401385070602086c21b815f03ba00341cd811d019900ee0038a83043610dc0af81dd001a0004013839b0081009e00384391506086c21b803b004e01841bd86e7099a1ec43d587ad01ea1c62025c15300f5009e0058007086e10e401387ef0cee1b843fa872301ea1fc2013c0210076009c006800708722a0c10d81dd000210dc0af806300960ccc137873f10be054c4c288d9060202dc4de404b91ce28d40b38a2a8077009c00680071506086c0ee800b000210dc0af84390a36297401d86a1004209bc33b403b800e10dc0af800d1506086c0ee851b00c1009e00680071506086c0ee843702be00ec28d8026801b2ab4006403b8076006404d837b0df607343e5403b89922e12009c1d50da900360038a830436036415480250566000424e8033001a0ffc009400d8a92001c541821b004a036401980010a0e0aa421b815f0872127401d89f305ba003201dc0071506086c06c8025086e12741ff804b00320394061803b039a032438186bd0a2a1b2a025c007093a0ffc541821b0552009415981dd000201740e881d509921b5201dc01901ca030c04d808f039a0dc459985e48067001c24e80f1020e01ba009c1dd023a020a006c11d00fa009c04d8077011a01fc0e6803a8017001c24e83ff000e2a0c10d80330126127400982a900160004025800d004a0acc08e8029038e020c032805c812700940ee8a850052039a041c095143202a44ea40658106001c54180010066002c02580250436004c08e843702be072401481c7011e026c03283711422058c5024083800e1274541801300660aa400580010096003430a802903ed01fe37d86f50bc901de0e881d50bc21b5436986190d81019607281d100fd017608e85d5004e025450c4027809e1324039400d804e00345b3808a80970d8c02e83bd09fe0b52019c007086e1274019845f00ee04344ad4033800e2a0c10d8013023a00cc06381ed03e2175402784370872022c0ed804b117e0194039cb830c7d01960038a830436018200dc01b1349012e003849d00ca060c041832b089e0292020c4c9014d00ce0038a830436004c08e80c7000e2a0c10d8013023a10dc0af81f103b60332009c013003a2c7401280c6803b03640034013800e2a0c2778a1d0002038c21b801307b201da000c007086e057c541849d054202ec0f881ed060200cc000827f01160d7c1b284dd013a145c50e84ef032204dc17c4001800e2a0c05d830103da07c415582a1055e09ac21b815f0872086c24e828d01320cf41a0811d06be123425983ef018a012c04f81c900e608bc00084c90125000645089a5134626ac00e80410002047c26f89af0a0a11240a0819708d1027e45f80071506086c10381dd08c211cc27c8231013e104406d80dd10be11b443040dd81ba132c3e840dd88da070a06dc8c5123626ba04fc5730afa15b4299824109921f2438d853d0cd5012e08e85d50896012c066841103ba15cc230856d089a2e4c04f40c5800e2a0c05d843903da1274146821b013207c4157843702be076c05340c38f961eec38f8375135902ee00382af093a0ffc05cc0d9018d02ae26587c6814f047400c80e5045d027e2648b6a811b1c543c988390be10206003849d07fe031a03fc5e3013e178203dc1cd027a03ca035c4cb003101a6264801980d21a9400c80dc809f19c40278069803219c403d806900a61a7433e8391086e10e435686a907e201ac2fd868a80170abc005407b898e1ad2035c26f062e2d5c44c857b011a15642ee8b1913da0eec1b589070d2d0196233897d131e06da016cb7b170e1642011c02d0f0e10dc011401f82a6007a011c7110f06196c107805502a6) (ReplayFast.packedGroup 5 0x3628d8015011e002e0678b04801303840034005800e12bc000c007000212b40038437000e002c000849d02be00341ff82ad056a00440348009000a006c00b801314fa2282009c01b07ba004a00dc01b02d205b4454401b914a05cc4de4013803e008c0108075021e001c3948c17093a05b40b288af116a228c17b84b900262ebc4ad801b114d008e4e1816d116d007e394801f00430304452401f80ea05b40e288ad004222ba002c0090002002c0068007002201a424e83ff0e520ad460b82ad02be0dac00289d713b222ac17b807102d6059c4e689b70026271c02481bf002e26a41ee89df003e278421185d2803f001c24e84b9175e256c00dc1dd087a065c03c4017800e12742cc89128027266461381a480130004005800d000e0e3c0088069093a0e2c1ff8729056a305c156815f0046001401380130146007c0a880a1029e089c41f8843060e0c0c2768ab10a820a540048a5e8027001c1c5801306d6001c1c78069004e127400b802b09921af43a683f10a961c9428b88830bda1cec08985030e2a13ac00d4017802e00ae2648748802f0c5409e84c90e9a005c24b857b0ab2171c044805f03e9009e003815f07160584051801f1015008e0058069042a083c003849d17ea132438f40178e922b1c3a6401389921cda008c00700020ad4158849d07fe057c0058013078a144403480230022166400b8027015d004e00082b50562057c005801300d2008e011816916c5008e23780048027001c000800d056a0ac4156849d07fe1ca4005836b0022004c034800708d613e42cc815f002e008c013c02702da02c445840278182237a011c005043e23bc53281c500da008612a8423044e00f2009c00700020ad4158815f00161274264801900262fcc010802302da29a425c8a6a804711d4527402191fa12e447f4017943623040b68a0e8027001c24e83ff00020ac415a81db002323ac4e980b514b1002e0038017000e02440af800b000219ac38d87c7041e054c25680048017000400384ad000e10dc003806b093a0e2c1ff80e10026002c0084013847e076a005c21500160012008c8690e8220dc10a8542801b10e4003400b82a6243a000c0071506086c21b8001001a0044013800b01de0d8c02b8023002600ac01080348057132c43440218a2a132c30d80cb1099004e008800b00ae008c003849d00020d8c00680ef05ba2a0c10d811d004e10dc0af866b0f8e17d43df8153019627bc4fc80bd016625c4180899a8017009c0038439001600440068001086e057c541821b040e008400987cb0f8a19ac3ce87c70cf613cc0a983f1008a292c2b9846b08da0dc428e856d0f92)) (q (ReplayFast.packedGroup 4 0xffc1c4800305660094008821b03b6005415482af095a10e424480530086003c00e83ed006612c4166834b00120064068809701060354497837111c500260028007093a00042568003004a004c0f681e3160e007401981e509160ffc1c4821b03b600540c682a9055e0acc041808f01360dc44a588e30bca24bc2f04003800e001424e8001095a004c0f68003006e0202001c007000a086c0ed8007000202440068007000a1274256801307fe07b400480030a36005c067800b015a279a001c007000a000421c801b000600bc10d805300322acc04284cb012d006e0028007093a0004256801303da024424583ff0712000c58382b7053a003c028805a802f2274145816f02d625fa001c005000e1274000801309160ffc1c48091095a014c008800304be2be415b4011800e0004006c5b1010d000e003849d0002001400981e503c6122c1ff8389002a063458381ed09120024256821b00060a8400b834b0962003407b8031078a004200bc00700020244043401583c607940d880390329000e0028007093a0004009848b07fe0e240f181ed03ca0024256818d002a146c02680030dbe0dc436e401593ba013431b4013800e001400084ad00260f3c2d281f706020d8415280ff07d5004e0028007011607da008c04713ba18c431d8a930b9d) (ReplayFast.packedGroup 1 0xa00040f88007093a12b41ff8029017100060018005000e000424e84ad076e127a001c005000e1274000801303da078c0488b070916)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16564 : (runProg 6 (evenMask 217) (s16564,get4 s16564 0) p16564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h90 h91 h94 h100 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16564 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5748,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1364,Z7398,Z1364,Z1364⟩,(R u121 Z2544 121),(R Z5009 u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z5869 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u100 Z1750 100),(R u121 Z2955 121),(R Z5148 u84 84)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6880,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R u7 Z1997 7),Z3451,Z5301⟩,⟨⟨Z1046,Z7083,Z1046,Z1046⟩,Z2269,Z3786,Z5564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5779,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1464,Z7491,Z1464,Z1464⟩,Z2613,Z5043⟩,⟨⟨(R u12 Z496 12),Z6749,(R u12 Z496 12),(R u12 Z496 12)⟩,(R u116 (R u100 Z1847 100) 116),(R u127 (R u121 Z3055 121) 127),(R Z5172 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6900,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2115 121),Z3577,(R Z5441 u91 91)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7182,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2323,Z3859,(R Z5605 u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5805,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1627 u30 30),Z7591,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z2740 u54 54) u61 61),(R Z5067 u84 84)⟩,⟨⟨(R u12 Z563 12),Z6788,(R u12 Z563 12),(R u12 Z563 12)⟩,Z1894,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5222⟩,⟨⟨(R Z885 u26 26),Z6932,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2180,Z3645,(R Z5489 u91 91)⟩,⟨⟨(R u7 Z1143 7),Z7223,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2394 126),Z4631,(R Z5629 u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5839,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1700 65),Z7742,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2807 126),(R (R Z5112 u84 84) u120 120)⟩,⟨⟨Z657,Z6814,Z657,Z657⟩,(R (R Z1945 u46 46) u54 54),Z3353,Z5261⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z7037,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,Z2237,Z3722,Z5537⟩,⟨⟨(R u57 Z1248 57),Z7256,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2493,Z4924,(R Z5650 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5755,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1399,Z7413,Z1399,Z1399⟩,(R u121 Z2551 121),Z5023⟩,⟨⟨Z440,Z6719,Z440,Z440⟩,Z1756,(R u121 Z2962 121),(R Z5153 u84 84)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6887,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R Z2052 u36 36),Z3505,(R Z5310 u120 120)⟩,⟨⟨Z1058,Z7103,Z1058,Z1058⟩,Z2274,Z3805,Z5572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7508,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 Z2640 116),Z5049⟩,⟨⟨(R u12 Z547 12),Z6753,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u116 (R u100 Z1854 100) 116),(R (R Z3095 u52 52) u58 58),(R (R Z5180 u84 84) u120 120)⟩,⟨⟨(R u65 Z845 65),Z6905,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2123 121),Z3593,(R Z5464 u91 91)⟩,⟨⟨Z1106,Z7192,Z1106,Z1106⟩,(R Z2344 u125 125),Z3866,Z5610⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5812,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1649,Z7596,Z1649,Z1649⟩,Z2746,(R (R Z5092 u84 84) u91 91)⟩,⟨⟨Z599,Z6794,Z599,Z599⟩,Z1905,(R u64 (R u62 Z3278 62) 64),Z5231⟩,⟨⟨(R u90 Z908 90),Z6942,(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z2187 u122 122),Z3675,(R (R Z5496 u91 91) u120 120)⟩,⟨⟨Z1182,Z7234,Z1182,Z1182⟩,(R (R Z2426 u15 15) u63 63),(R Z4699 u120 120),Z5634⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5844 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1706,Z7760,Z1706,Z1706⟩,(R Z2821 u120 120),(R Z5119 u84 84)⟩,⟨⟨Z679,Z6832,Z679,Z679⟩,Z1966,Z3378,(R Z5274 u120 120)⟩,⟨⟨Z975,Z7047,Z975,Z975⟩,Z2241,Z3738,Z5542⟩,⟨⟨(R u121 Z1279 121),Z7279,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2504 u128 128),(R Z4953 u91 91),Z5723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1403,Z7419,Z1403,Z1403⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5033 u120 120)⟩,⟨⟨(R u90 Z472 90),Z6726,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1787 u36 36),(R u57 Z3020 57),(R Z5158 u84 84)⟩,⟨⟨(R u12 Z770 12),Z6891,(R u12 Z770 12),(R u12 Z770 12)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3519,(R Z5424 u91 91)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z7146,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u100 Z2285 100),Z3830,Z5577⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1553,Z7568,Z1553,Z1553⟩,Z2657,(R (R Z5058 u84 84) u91 91)⟩,⟨⟨(R u12 Z552 12),Z6759,(R u12 Z552 12),(R u12 Z552 12)⟩,(R u116 (R u100 Z1861 100) 116),(R u126 Z3207 126),(R (R Z5187 u84 84) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6911,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2131,Z3613,(R Z5471 u91 91)⟩,⟨⟨(R Z1123 u94 94),Z7202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2380 126),(R Z4171 u84 84),(R Z5614 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5825 u120 120),Z267,Z267⟩,⟨(R (R Z1658 u94 94) u128 128),Z7626,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2761,(R (R Z5100 u84 84) u91 91)⟩,⟨⟨(R u79 Z629 79),Z6801,(R u79 Z629 79),(R u79 Z629 79)⟩,(R (R Z1921 u69 69) u103 103),Z3318,Z5238⟩,⟨⟨Z922,Z6965,Z922,Z922⟩,Z2198,Z3707,(R (R Z5503 u91 91) u120 120)⟩,⟨⟨Z1195,Z7241,Z1195,Z1195⟩,(R u127 (R u79 Z2437 79) 127),(R (R Z4906 u84 84) u91 91),Z5639⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5850 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1732,(R u127 Z2862 127),(R (R Z5124 u84 84) u120 120)⟩,⟨⟨(R Z699 u94 94),Z6852,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1973,Z3386,Z5283⟩,⟨⟨Z984,Z7055,Z984,Z984⟩,(R u12 Z2246 12),Z3763,Z5547⟩,⟨⟨(R u90 Z1328 90),Z7297,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u57 Z2509 57),(R Z4976 u120 120),Z5733⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5771 u120 120),Z35,Z35⟩,⟨(R u12 Z1414 12),Z7440,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u116 Z2590 116),Z5038⟩,⟨⟨(R u90 Z485 90),Z6734,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u100 Z1794 100),(R u57 Z3033 57),(R Z5163 u84 84)⟩,⟨⟨(R u79 Z788 79),Z6895,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u57 Z2095 57),Z3531,(R Z5433 u91 91)⟩,⟨⟨Z1077,Z7169,Z1077,Z1077⟩,(R (R Z2318 u46 46) u61 61),Z3840,Z5582⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5798,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u127 Z1583 127),Z7584,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u116 (R u100 Z2706 100) 116),(R Z5063 u84 84)⟩,⟨⟨(R u12 Z556 12),Z6775,(R u12 Z556 12),(R u12 Z556 12)⟩,Z1871,(R u127 Z3257 127),(R Z5214 u91 91)⟩,⟨⟨Z864,Z6918,Z864,Z864⟩,(R (R Z2161 u46 46) u58 58),Z3633,(R Z5479 u91 91)⟩,⟨⟨(R u7 Z1135 7),Z7211,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2388 126),Z4451,Z5621⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5832 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),Z7692,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2770 u125 125),(R Z5107 u84 84)⟩,⟨⟨(R Z650 u69 69),Z6807,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1925,Z3339,(R Z5244 u120 120)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z6988,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,Z2219,Z3713,(R Z5518 u120 120)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z7250,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,(R u127 (R u79 Z2446 79) 127),(R Z4916 u84 84),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5860 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1741 100),(R u57 Z2945 57),(R Z5143 u84 84)⟩,⟨⟨(R Z704 u94 94),Z6870,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u7 Z1986 7),Z3437,Z5293⟩,⟨⟨(R Z995 u52 52),Z7069,(R Z995 u52 52),(R Z995 u52 52)⟩,Z2254,Z3780,Z5555⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7328,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u57 Z2522 57),Z4986,(R Z5740 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5750 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1365,Z7400,Z1365,Z1365⟩,(R u121 Z2547 121),Z5010⟩,⟨⟨(R u65 Z421 65),Z6713,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u100 Z1752 100),(R u121 Z2956 121),(R Z5149 u84 84)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6884,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z2038,Z3454,(R Z5304 u120 120)⟩,⟨⟨Z1049,Z7084,Z1049,Z1049⟩,(R u100 Z2270 100),Z3789,Z5567⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5780 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7494,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2632,(R Z5044 u120 120)⟩,⟨⟨(R u12 Z503 12),Z6750,(R u12 Z503 12),(R u12 Z503 12)⟩,(R u100 Z1849 100),(R u127 (R u121 Z3056 121) 127),(R Z5174 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6901,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),Z3579,(R Z5457 u91 91)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7188,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2330,Z3860,Z5606⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5808 u120 120),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1637,Z7592,Z1637,Z1637⟩,(R (R Z2741 u54 54) u61 61),(R Z5069 u84 84)⟩,⟨⟨(R u12 Z564 12),Z6789,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1897,(R u64 (R u62 Z3275 62) 64),Z5225⟩,⟨⟨(R u90 Z895 90),Z6933,(R u90 Z895 90),(R u90 Z895 90)⟩,(R Z2183 u122 122),Z3649,(R Z5490 u91 91)⟩,⟨⟨(R u7 Z1146 7),Z7226,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2396,Z4655,Z5630⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5840 u120 120),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u65 Z1701 65),Z7743,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2815 126),(R Z5113 u84 84)⟩,⟨⟨Z663,Z6818,Z663,Z663⟩,(R (R Z1949 u46 46) u54 54),Z3372,Z5266⟩,⟨⟨Z971,Z7038,Z971,Z971⟩,Z2238,Z3733,Z5538⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z7266,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2495,Z4930,(R Z5714 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z1400 12),Z7415,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2556,(R Z5026 u120 120)⟩,⟨⟨(R u12 Z444 12),Z6720,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1758,(R u121 Z2963 121),(R (R Z5154 u84 84) u120 120)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6888,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R Z2053 u36 36),Z3509,(R Z5420 u91 91)⟩,⟨⟨Z1067,Z7107,Z1067,Z1067⟩,(R u100 Z2276 100),Z3806,Z5573⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5786 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7514,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u116 Z2646 116),(R Z5051 u120 120)⟩,⟨⟨(R u12 Z548 12),Z6754,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u116 (R u100 Z1856 100) 116),(R u116 Z3106 116),(R Z5181 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6906,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2125 121),Z3595,(R Z5466 u91 91)⟩,⟨⟨Z1114,Z7195,Z1114,Z1114⟩,(R Z2345 u125 125),Z3868,Z5611⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5814 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7608,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2748,(R (R Z5094 u84 84) u91 91)⟩,⟨⟨Z609,Z6795,Z609,Z609⟩,Z1914,(R u64 (R u62 Z3279 62) 64),(R Z5232 u120 120)⟩,⟨⟨(R u90 Z910 90),Z6955,(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z2188 u122 122),Z3689,(R Z5497 u91 91)⟩,⟨⟨Z1183,Z7237,Z1183,Z1183⟩,Z2428,Z4703,(R Z5635 u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5845,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1712,Z7762,Z1712,Z1712⟩,Z2825,(R Z5120 u84 84)⟩,⟨⟨Z689,Z6834,Z689,Z689⟩,Z1968,Z3382,Z5275⟩,⟨⟨Z976,Z7049,Z976,Z976⟩,Z2242,Z3739,Z5543⟩,⟨⟨(R u90 Z1316 90),Z7289,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R Z2505 u128 128),(R Z4959 u91 91),Z5725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5765 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z1404 12),Z7436,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z5034⟩,⟨⟨Z473,Z6727,Z473,Z473⟩,(R Z1788 u36 36),(R u57 Z3021 57),(R Z5159 u84 84)⟩,⟨⟨(R u12 Z771 12),Z6892,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2083,Z3522,(R Z5426 u91 91)⟩,⟨⟨(R Z1074 u69 69),Z7147,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2291 u76 76),Z3833,(R Z5578 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5793 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1554,Z7578,Z1554,Z1554⟩,Z2665,(R Z5059 u84 84)⟩,⟨⟨(R u12 Z553 12),Z6760,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u116 (R u100 Z1863 100) 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5188 u84 84)⟩,⟨⟨(R u65 Z854 65),Z6912,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2151,Z3619,(R Z5473 u91 91)⟩,⟨⟨(R Z1124 u94 94),Z7203,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2382 126),Z4235,Z5615⟩⟩,⟨⟨⟨Z268,Z5826,Z268,Z268⟩,⟨Z1659,Z7627,Z1659,Z1659⟩,(R Z2766 u125 125),(R Z5104 u84 84)⟩,⟨⟨Z631,Z6802,Z631,Z631⟩,(R Z1922 u69 69),Z3319,Z5239⟩,⟨⟨Z926,Z6967,Z926,Z926⟩,Z2207,Z3708,(R Z5504 u91 91)⟩,⟨⟨Z1197,Z7243,Z1197,Z1197⟩,(R u127 Z2439 127),(R Z4908 u84 84),(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5855,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1734 u36 36),(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z5125 u84 84)⟩,⟨⟨(R Z701 u94 94),Z6857,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1975,Z3390,Z5285⟩,⟨⟨Z987,Z7058,Z987,Z987⟩,Z2248,Z3775,(R Z5548 u120 120)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7303,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u57 Z2512 57),Z4977,Z5734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5772,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1433 90),Z7448,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u116 Z2599 116),(R Z5039 u120 120)⟩,⟨⟨(R u90 Z486 90),Z6735,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u100 Z1799 100),(R u57 Z3034 57),(R Z5166 u84 84)⟩,⟨⟨Z800,Z6896,Z800,Z800⟩,(R u57 Z2100 57),Z3534,(R Z5436 u91 91)⟩,⟨⟨Z1079,Z7175,Z1079,Z1079⟩,(R (R Z2319 u46 46) u61 61),Z3841,(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5799 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7588,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z5064 u84 84)⟩,⟨⟨(R u12 Z557 12),Z6779,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1873,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5215 u91 91)⟩,⟨⟨Z868,Z6919,Z868,Z868⟩,(R (R Z2162 u46 46) u58 58),Z3635,(R (R Z5485 u91 91) u120 120)⟩,⟨⟨(R u7 Z1137 7),Z7215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2390 126),Z4535,(R Z5622 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5833,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u65 Z1694 65),Z7693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2771 u125 125),(R Z5108 u84 84)⟩,⟨⟨Z652,Z6808,Z652,Z652⟩,Z1928,Z3341,Z5245⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6993,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2224,Z3715,Z5519⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z7252,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,Z2459,(R Z4917 u84 84),Z5645⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5863 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1743,(R u57 Z2946 57),(R Z5144 u84 84)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6874,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R u7 Z1987 7),Z3439,(R Z5295 u120 120)⟩,⟨⟨Z1023,Z7072,Z1023,Z1023⟩,(R u12 Z2255 12),Z3782,(R Z5556 u120 120)⟩,⟨⟨Z1358,Z7346,Z1358,Z1358⟩,(R u121 Z2538 121),Z4987,Z5741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5753,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1366,Z7407,Z1366,Z1366⟩,(R u121 Z2548 121),Z5019⟩,⟨⟨(R u65 Z422 65),Z6717,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1753 100),(R u121 Z2957 121),(R Z5150 u84 84)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6885,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z2044,Z3489,Z5305⟩,⟨⟨Z1054,Z7096,Z1054,Z1054⟩,Z2271,Z3801,(R Z5569 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5781,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7496,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2635 u52 52),Z5045⟩,⟨⟨(R Z519 u15 15),Z6751,(R Z519 u15 15),(R Z519 u15 15)⟩,(R u116 (R u100 Z1850 100) 116),(R u121 Z3058 121),(R (R Z5175 u84 84) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6903,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),Z3589,(R (R Z5461 u91 91) u120 120)⟩,⟨⟨Z1103,Z7189,Z1103,Z1103⟩,Z2332,Z3861,Z5608⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5809,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1638,Z7593,Z1638,Z1638⟩,(R (R Z2743 u54 54) u61 61),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u12 Z566 12),Z6792,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1902,(R u64 (R u62 Z3276 62) 64),Z5227⟩,⟨⟨(R u90 Z899 90),Z6935,(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2185 u122 122),Z3663,(R (R Z5491 u91 91) u120 120)⟩,⟨⟨(R u7 Z1148 7),Z7227,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2401,Z4675,Z5632⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5841,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1703 65),Z7749,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126),(R Z5116 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6825,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1952,Z3373,Z5268⟩,⟨⟨Z972,Z7040,Z972,Z972⟩,Z2239,Z3735,(R Z5539 u120 120)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z7267,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2501 u128 128),(R Z4934 u120 120),Z5715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1401,Z7416,Z1401,Z1401⟩,Z2560,Z5027⟩,⟨⟨(R u12 Z453 12),Z6723,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1763,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5155 u84 84)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6889,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R Z2055 u36 36),Z3512,(R Z5421 u91 91)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z7114,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u100 Z2279 100),Z3823,(R Z5574 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5790,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7515,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2651,Z5052⟩,⟨⟨(R u12 Z550 12),Z6756,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u116 (R u100 Z1858 100) 116),(R u116 Z3117 116),(R (R Z5184 u84 84) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6907,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2126 121),Z3596,(R Z5469 u91 91)⟩,⟨⟨Z1118,Z7198,Z1118,Z1118⟩,(R Z2346 u125 125),Z3875,Z5612⟩⟩,⟨⟨⟨Z247,(R Z5820 u120 120),Z247,Z247⟩,⟨(R (R Z1655 u94 94) u128 128),Z7623,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2757,(R (R Z5095 u84 84) u91 91)⟩,⟨⟨(R Z620 u15 15),Z6798,(R Z620 u15 15),(R Z620 u15 15)⟩,(R (R Z1919 u69 69) u103 103),(R u64 (R u62 Z3280 62) 64),Z5233⟩,⟨⟨(R Z913 u84 84),Z6959,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2189,Z3690,(R (R Z5500 u91 91) u120 120)⟩,⟨⟨Z1193,Z7238,Z1193,Z1193⟩,(R u127 Z2430 127),(R Z4721 u120 120),Z5636⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5847 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1720,Z7808,Z1720,Z1720⟩,Z2826,(R Z5121 u84 84)⟩,⟨⟨Z691,Z6835,Z691,Z691⟩,Z1969,Z3384,Z5278⟩,⟨⟨Z978,Z7052,Z978,Z978⟩,Z2243,Z3754,Z5544⟩,⟨⟨(R u90 Z1317 90),Z7293,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2506 u128 128),(R (R Z4963 u91 91) u120 120),Z5730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5766,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u12 Z1411 12),Z7437,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R (R Z2585 u54 54) u58 58),Z5036⟩,⟨⟨(R u90 Z476 90),Z6731,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1790 u36 36),(R u57 Z3022 57),(R Z5161 u84 84)⟩,⟨⟨(R u12 Z777 12),Z6893,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u57 Z2086 57),Z3524,(R (R Z5428 u91 91) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z7158,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2310,Z3835,Z5579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1564,Z7580,Z1564,Z1564⟩,(R u116 (R u100 Z2695 100) 116),(R Z5060 u84 84)⟩,⟨⟨(R u12 Z554 12),Z6761,(R u12 Z554 12),(R u12 Z554 12)⟩,(R u116 (R u100 Z1864 100) 116),(R u127 Z3254 127),(R (R Z5190 u84 84) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6913,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2157 u46 46) u58 58),Z3620,(R Z5476 u91 91)⟩,⟨⟨(R Z1127 u94 94),Z7204,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2384 126),(R Z4351 u91 91),Z5617⟩⟩,⟨⟨⟨Z270,(R Z5829 u120 120),Z270,Z270⟩,⟨(R u1 Z1663 1),Z7633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2767 u125 125),(R Z5105 u84 84)⟩,⟨⟨Z632,Z6805,Z632,Z632⟩,(R (R Z1923 u69 69) u103 103),Z3326,Z5240⟩,⟨⟨Z938,Z6978,Z938,Z938⟩,Z2212,Z3710,(R (R Z5506 u91 91) u120 120)⟩,⟨⟨Z1200,Z7244,Z1200,Z1200⟩,(R u79 Z2440 79),(R Z4914 u84 84),Z5641⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5857 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1735 u36 36),Z2888,(R Z5139 u84 84)⟩,⟨⟨(R Z702 u94 94),Z6858,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u7 Z1981 7),Z3401,(R Z5289 u120 120)⟩,⟨⟨(R Z992 u52 52),Z7064,(R Z992 u52 52),(R Z992 u52 52)⟩,(R u12 Z2249 12),Z3776,Z5549⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7321,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u57 Z2516 57),Z4984,(R Z5735 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5776 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7475,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u116 Z2602 116),Z5040⟩,⟨⟨(R Z488 u76 76),Z6737,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1817 u67 67) u103 103),(R u127 (R u121 Z3045 121) 127),(R (R Z5169 u84 84) u120 120)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z6897,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R u57 Z2102 57),Z3572,(R Z5439 u91 91)⟩,⟨⟨Z1082,Z7176,Z1082,Z1082⟩,(R (R Z2320 u46 46) u61 61),Z3854,Z5601⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7589,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2719,(R Z5065 u84 84)⟩,⟨⟨(R u12 Z559 12),Z6780,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1876,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5219 u91 91) u120 120)⟩,⟨⟨Z877,Z6922,Z877,Z877⟩,Z2171,Z3642,(R Z5486 u91 91)⟩,⟨⟨(R u7 Z1139 7),Z7216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2391 126),Z4571,Z5623⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5835 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u65 Z1695 65),Z7708,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2803 126),(R Z5109 u84 84)⟩,⟨⟨Z653,Z6811,Z653,Z653⟩,Z1931,Z3351,Z5258⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6995,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2225,Z3716,Z5534⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z7253,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2463,(R (R Z4918 u84 84) u120 120),(R Z5647 u120 120)⟩⟩,⟨⟨⟨Z410,Z5864,Z410,Z410⟩,Z1746,(R u57 Z2947 57),(R (R Z5145 u84 84) u120 120)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6875,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R u7 Z1995 7),Z3443,Z5296⟩,⟨⟨Z1032,Z7078,Z1032,Z1032⟩,(R u12 Z2258 12),Z3783,Z5557⟩,⟨⟨Z1362,Z7350,Z1362,Z1362⟩,(R u121 Z2541 121),(R Z4988 u120 120),(R Z5744 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1394,Z7412,Z1394,Z1394⟩,(R u121 Z2550 121),Z5021⟩,⟨⟨Z436,Z6718,Z436,Z436⟩,(R u100 Z1754 100),(R u121 Z2961 121),(R Z5151 u84 84)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6886,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,Z2050,Z3498,Z5308⟩,⟨⟨Z1056,Z7097,Z1056,Z1056⟩,(R u100 Z2273 100),Z3803,Z5570⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5783 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1473 u61 61),Z7497,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2637 u52 52),(R Z5048 u120 120)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z6752,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,(R u116 (R u100 Z1852 100) 116),Z3071,(R Z5176 u84 84)⟩,⟨⟨(R u65 Z843 65),Z6904,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2121 121),Z3591,(R Z5462 u91 91)⟩,⟨⟨Z1105,Z7191,Z1105,Z1105⟩,(R Z2342 u125 125),Z3862,Z5609⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5811 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1640,Z7594,Z1640,Z1640⟩,(R (R Z2744 u54 54) u61 61),(R Z5071 u84 84)⟩,⟨⟨(R u12 Z569 12),Z6793,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1903,(R u64 (R u62 Z3277 62) 64),Z5229⟩,⟨⟨(R u90 Z907 90),Z6936,(R u90 Z907 90),(R u90 Z907 90)⟩,(R Z2186 u122 122),Z3665,(R Z5492 u91 91)⟩,⟨⟨(R u7 Z1149 7),Z7228,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2402,Z4695,Z5633⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5843,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1704 65),Z7754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),(R Z5117 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6831,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1965,Z3375,Z5270⟩,⟨⟨Z973,Z7041,Z973,Z973⟩,Z2240,Z3737,Z5540⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z7278,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2503 u128 128),Z4935,(R Z5722 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5758 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u12 Z1402 12),Z7418,(R u12 Z1402 12),(R u12 Z1402 12)⟩,Z2570,Z5030⟩,⟨⟨(R u12 Z455 12),Z6725,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1765,Z3018,(R Z5157 u84 84)⟩,⟨⟨Z758,Z6890,Z758,Z758⟩,(R u100 Z2067 100),Z3515,(R Z5422 u91 91)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z7124,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u100 Z2282 100),Z3825,Z5575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5791,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1499 u125 125),Z7518,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2656,(R Z5054 u120 120)⟩,⟨⟨(R u12 Z551 12),Z6757,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u116 (R u100 Z1860 100) 116),(R (R Z3120 u122 122) u128 128),(R Z5185 u84 84)⟩,⟨⟨(R u65 Z851 65),Z6909,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2128 121),Z3610,(R (R Z5470 u91 91) u120 120)⟩,⟨⟨Z1121,Z7201,Z1121,Z1121⟩,(R u126 Z2377 126),Z3881,Z5613⟩⟩,⟨⟨⟨Z265,Z5821,Z265,Z265⟩,⟨(R (R Z1656 u94 94) u128 128),Z7624,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2758,(R (R (R Z5099 u84 84) u91 91) u120 120)⟩,⟨⟨(R u79 Z628 79),Z6799,(R u79 Z628 79),(R u79 Z628 79)⟩,(R (R Z1920 u69 69) u103 103),Z3317,Z5237⟩,⟨⟨Z919,Z6961,Z919,Z919⟩,Z2194,Z3691,(R Z5501 u91 91)⟩,⟨⟨Z1194,Z7240,Z1194,Z1194⟩,(R u127 Z2433 127),(R Z4904 u84 84),Z5638⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5848,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1729,(R Z2850 u63 63),(R Z5123 u84 84)⟩,⟨⟨Z696,Z6843,Z696,Z696⟩,Z1972,Z3385,(R Z5282 u120 120)⟩,⟨⟨Z982,Z7054,Z982,Z982⟩,Z2245,Z3756,Z5546⟩,⟨⟨(R u90 Z1322 90),Z7294,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2507,(R Z4964 u91 91),Z5732⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5769,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1412,Z7439,Z1412,Z1412⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z5037⟩,⟨⟨(R u90 Z483 90),Z6733,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u100 Z1793 100),(R u57 Z3032 57),(R (R Z5162 u84 84) u120 120)⟩,⟨⟨(R u79 Z787 79),Z6894,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u57 Z2089 57),Z3527,(R Z5429 u91 91)⟩,⟨⟨Z1076,Z7159,Z1076,Z1076⟩,(R (R Z2316 u46 46) u61 61),Z3837,(R Z5581 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1579 u15 15) u63 63),Z7581,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R u116 (R u100 Z2700 100) 116),(R Z5062 u84 84)⟩,⟨⟨(R u12 Z555 12),Z6763,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u100 Z1866 100),(R u127 Z3255 127),(R Z5212 u91 91)⟩,⟨⟨Z859,Z6916,Z859,Z859⟩,(R (R Z2159 u46 46) u58 58),Z3632,(R (R Z5478 u91 91) u120 120)⟩,⟨⟨(R Z1128 u94 94),Z7205,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2386 126),Z4403,Z5618⟩⟩,⟨⟨⟨Z293,Z5830,Z293,Z293⟩,⟨(R u1 Z1666 1),Z7639,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2769 u125 125),(R Z5106 u84 84)⟩,⟨⟨Z635,Z6806,Z635,Z635⟩,Z1924,Z3337,Z5241⟩,⟨⟨Z940,Z6982,Z940,Z940⟩,Z2216,Z3712,Z5514⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z7249,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u127 (R u79 Z2443 79) 127),(R Z4915 u84 84),Z5643⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5858,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u100 Z1740 100),(R u57 Z2941 57),(R Z5141 u84 84)⟩,⟨⟨(R Z703 u94 94),Z6869,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u7 Z1984 7),Z3425,Z5290⟩,⟨⟨(R Z994 u52 52),Z7068,(R Z994 u52 52),(R Z994 u52 52)⟩,(R u12 Z2252 12),Z3778,Z5551⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7322,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u57 Z2518 57),Z4985,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5777,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1461,Z7485,Z1461,Z1461⟩,(R Z2611 u122 122),Z5042⟩,⟨⟨Z493,Z6744,Z493,Z493⟩,(R u100 Z1845 100),(R u121 Z3047 121),(R Z5170 u84 84)⟩,⟨⟨(R u1 Z814 1),Z6898,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2112 121),Z3574,(R (R Z5440 u91 91) u120 120)⟩,⟨⟨Z1088,Z7177,Z1088,Z1088⟩,(R Z2321 u61 61),Z3858,Z5604⟩⟩,⟨⟨⟨Z141,Z5802,Z141,Z141⟩,⟨Z1606,Z7590,Z1606,Z1606⟩,Z2735,(R Z5066 u84 84)⟩,⟨⟨(R u12 Z561 12),Z6782,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1879,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5220 u91 91)⟩,⟨⟨Z880,Z6928,Z880,Z880⟩,Z2177,Z3644,(R Z5488 u91 91)⟩,⟨⟨(R u7 Z1141 7),Z7217,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2393 126),Z4603,Z5625⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5838,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u65 Z1698 65),Z7741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2806 126),(R Z5110 u84 84)⟩,⟨⟨Z654,Z6813,Z654,Z654⟩,Z1937,Z3352,Z5259⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z6996,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,Z2236,Z3719,Z5535⟩,⟨⟨Z1235,Z7254,Z1235,Z1235⟩,Z2489,(R Z4919 u84 84),Z5648⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5866 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u100 Z1749 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5146 u84 84)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6877,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R u7 Z1996 7),Z3446,(R Z5300 u120 120)⟩,⟨⟨Z1044,Z7082,Z1044,Z1044⟩,(R u12 Z2261 12),Z3784,(R Z5563 u120 120)⟩,⟨⟨Z1363,Z7384,Z1363,Z1363⟩,(R u121 Z2542 121),Z4989,Z5745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16564 ok16564)

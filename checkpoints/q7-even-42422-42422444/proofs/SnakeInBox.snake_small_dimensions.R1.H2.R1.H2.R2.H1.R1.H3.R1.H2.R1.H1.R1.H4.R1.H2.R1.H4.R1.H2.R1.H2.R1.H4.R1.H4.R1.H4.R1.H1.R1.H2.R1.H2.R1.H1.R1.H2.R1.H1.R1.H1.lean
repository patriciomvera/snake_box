import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 972891881875308612) (lf 90117)) (node (lf 53328528793625) (lf 119854821228568) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713411) (lf 1053942376416755766) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 8855464061865049227292) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634004080183119200394) (lf 125358553464916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772434634) (lf 5682272791614206427148) (lf 15772434634) (lf 15772434634))) (node (node (lf 14026940557) (lf 918833289358835764) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 126455380754476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 9371900864724097204300) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147479) (lf 7305766418486741418004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910025) (lf 819749693805658136) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 8633995059783214399540) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376788) (lf 1053962167626055770) (lf 14564376788) (lf 14564376788)) (node (lf 3326231) (lf 7305766425083811184672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 6641602571436743295004) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 139650460008506) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 6051252706886319079432) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782921) (lf 8633895973994342301736) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 14630715482) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 7010483400919983849484) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 9371864818334892130348) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 9371981929517390020684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040507) (lf 972865490508840982) (lf 1040507) (lf 1040507))) (node (node (lf 120409073901723) (lf 1026919677798285336) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623157) (lf 9371954894725486215220) (lf 8120623157) (lf 8120623157)) (node (lf 120410617757850) (lf 1080989262948466788) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 972870989006585892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 8855247889082935050268) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 8855464078357723643962) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 6494019600652427411464) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 116557292929048) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 9371900844932887904296) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 15704457322) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171696) (lf 972886380558991372) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117110136348821) (lf 128652189450312) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030800529) (lf 9371972904725949218860) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 9371972926716181774420) (lf 1761367) (lf 1761367)) (node (lf 17114579134) (lf 7674755344256643710998) (lf 17114579134) (lf 17114579134))) (node (node (lf 88521223397525) (lf 14362001432) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424395685918) (lf 720658412006014998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375413) (lf 999917875672891430) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 125354795368476) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 15435874376) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128745) (lf 118756383506440) (lf 16175128745) (lf 16175128745))) (node (node (lf 1695919) (lf 1053928084040663068) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1026940568519524424) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 7231817312605183361044) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 819740897712504856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 8855464093750886432854) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 7231979445490303877146) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 8486421108292781178934) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699579599) (lf 936856482887630916) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 7305793463174249873470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 999917877820375110) (lf 155659)) (node (lf 53328528744465) (lf 1144037459110920216) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 1144014369366933558) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 7305577260705321746440) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 1053928082765594652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 14228062292) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 972859992279531532) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 1026919680415924276) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 139649520484396) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8412697194487219961932) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 855765300443332628) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797321) (lf 954857684640038936) (lf 2214797321) (lf 2214797321)) (node (lf 105015642742935) (lf 8412670159695316156468) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1144034160576233562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 972885282389524512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 7895981168451274506268) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 9371864826031473524794) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7674566185375712411656) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 85771235328024) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 112161460944936) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 131956428636256) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 972865489837752332) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 954857687056285740) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650685304852) (lf 1144026463994839116) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007725) (lf 972868789043773462) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539944263818) (lf 12214255640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3557105689) (lf 1035926878395613236) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034767) (lf 1144040757646000230) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 972881984123027492) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8412535038512355262492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 1035930176930496570) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012121219110) (lf 7231979435594699227144) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 125353654517784) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1026913082071089192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 17046683768) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 118756651941900) (lf 974965) (lf 974965))) (node (node (lf 954862087519248530) (lf 116557561659476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026328720) (lf 9371999926323713490988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419007622332438) (lf 8855491114249139077204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 6125039693076896153626) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 15435874328) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532077) (lf 123157516910646) (lf 1532077) (lf 1532077)) (node (lf 140202833862875) (lf 118757994176544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506485) (lf 972881984525680682) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 10469965852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 17046683720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131956832239784) (lf 6051198665889813790732) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 2214731789) (lf 11275395112) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 125352379449416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1026906483658555416) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187605) (lf 128654940913716) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 9371981935014948159574) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 972886381498515482) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 1026937269984591896) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833759) (lf 954863184614424630) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 5460866824533992112136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227975) (lf 882809987951788094) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 122060287098974) (lf 548883)) (node (lf 88521290514576) (lf 126451891093528) (lf 88521290514576) (lf 88521290514576)) (node (lf 8338874188302428700867) (lf 117660227125306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7010438362724686807048) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 8486322024707362447494) (lf 774711499716657192) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 59928551710733) (lf 126458199326806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 6493947545257412608012) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 100064887242806) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1080958476085690412) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1008918474770874444) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 972888580119150612) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 1053936877918584856) (lf 50031738724379) (lf 50031738724379)) (node (lf 855784546461073558) (lf 954862085102796852) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696388194831515674) (lf 1080987063925211232) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 999917875270238240) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 98966515908636) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 954865383637680186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604257418382426148) (lf 6272631650169745866760) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7527046286980976582794) (lf 98965106622488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824393) (lf 128654135607336) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 972870987395973132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004497941) (lf 15704612970) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 8634058105779951190060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 981901275053113428) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 7674701301061115166742) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236565) (lf 1144014369366392856) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9371999930721760002100) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 118756383612936) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 972891879727824932) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 837755300651417628) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453701) (lf 1080966173204283450) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 855758703373565960) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302667) (lf 139647305891864) (lf 1302667) (lf 1302667)) (node (lf 129204361715875) (lf 9371999924124690235432) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 1053954470104891464) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7010438369321756573716) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1144034160575987719) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8412697199984778100822) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 7305631313796454940698) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (node (lf 1417373) (lf 131953610063926) (lf 1417373) (lf 1417373)) (node (lf 123710025162911) (lf 118758665265194) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440955) (lf 999917875941326890) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 8043735265026314502172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 125358016593996) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 7010429357724455305228) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 1035920282600914984) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 8855274919476792344620) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 1144042956669141064) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 7305631310497920057364) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 963870385950048390) (lf 85769960259608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148170901) (lf 918833285130944564) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571222) (lf 1144031961552978006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 118757591466010) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 116556286296088) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196232862) (lf 9371909859828724056118) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 6272523563778688778248) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 972888582937722942) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 123156108132496) (lf 131949449314328) (lf 123156108132496) (lf 123156108132496)) (node (lf 55531042054213) (lf 126456320278586) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 972859992011096072) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782949) (lf 774711502937882664) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 139652339056726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 7453178237092054122508) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 8412634126500250615852) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1026932873280389196) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 5903651740395191353366) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 837768490630152216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220062870) (lf 8265123228703135580212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 9371981942711529554020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 7010510435711887654948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8634058113476532584506) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 972867688592605192) (lf 15369789637) (lf 15369789637))) (node (node (lf 647185) (lf 196615) (lf 647185) (lf 647185)) (node (lf 11879653541) (lf 1053934678895558696) (lf 11879653541) (lf 11879653541)) (node (lf 7449747535) (lf 128658296356966) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 972881982512414732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83417800140907063963435012) (lf 983051) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 1008900882584829996) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761551708308) (lf 9371954912317672259668) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204310257855) (lf 7674728322658879438870) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1279039888305635348) (lf 102262634922008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957843482) (lf 8412553067204515938358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 720652914447876108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 7231979452087373643814) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 116558702215196) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477224663142154308) (lf 14362001480) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 135805189808295) (lf 972886380290555912) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 10470121500) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 7896017206044386557996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1026937269984591944) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 972859992816402452) (lf 1007699) (lf 1007699))) (node (node (lf 47830836371475) (lf 131950724448368) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550840499) (lf 12080185396) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 8412724221582542372950) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 6493992588950267789338) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 8053653528) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 1035927976699035702) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 118760007442494) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244351) (lf 855780693606121520) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 8855392004271011168284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 13691191372) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609034) (lf 7674512144379207122956) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 5436219409) (lf 5436219409)) (node (lf 11879686309) (lf 116559775957036) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579089) (lf 8486457149184428113996) (lf 132505178579089) (lf 132505178579089)) (node (lf 958517) (lf 972868788909555732) (lf 958517) (lf 958517))) (node (node (lf 13745439023113) (lf 1008898681950502936) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405351) (lf 1053941275965325364) (lf 3691405351) (lf 3691405351)) (node (lf 123709622509781) (lf 8855464095949909688410) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 972870988738150432) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 117655797940248) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1026920778652483638) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 7674476113383164837896) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162443) (lf 999917877283504190) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 999917877686157380) (lf 155653)) (node (lf 18143888220177) (lf 1144034160575987736) (lf 18143888220177) (lf 18143888220177)) (node (lf 14161584323) (lf 9371999931821271629878) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 6272559592575707807752) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 92368171745412) (lf 3473785) (lf 92368171745412) (lf 92368171745412)) (node (lf 127005875314855) (lf 1026906485001322524) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478226456714) (lf 126458065109076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772434602) (lf 7231799293808627335180) (lf 15772434602) (lf 15772434602))) (node (node (lf 10805715081) (lf 954862086109429812) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 128654404042796) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 8043744298613848326220) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147447) (lf 7674701299961603538964) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 837764092583575576) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 8855355988668131672116) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034163414) (lf 9371999951612480929882) (lf 15034163414) (lf 15034163414)) (node (lf 3195163) (lf 7674701306558673305632) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 918836583665827898) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 7010483398720960593928) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 102265856147496) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 139652607492186) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 7231844329804901122060) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8855491109851092566092) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 8191075027137100775446) (lf 1007723) (lf 1007723))) (node (node (lf 120409073868947) (lf 1035926877187244056) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691323417) (lf 8634103146174271488052) (lf 3691323417) (lf 3691323417)) (node (lf 999919527894007962) (lf 1144039658134372452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 7231916400593078714404) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 9371756723147742019612) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1026922977675739194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7453277314084833198088) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 116557561364504) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 963862687287787560) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 139653681234026) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792527724592) (lf 972888579582279692) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 117110136283269) (lf 1026932874555457612) (lf 117110136283269) (lf 117110136283269)) (node (lf 797232803100295312) (lf 1035922480349102124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 8634112170965712289876) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 972891878788300822) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805813403) (lf 14630469656) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658223678075989245982) (lf 909809595953266710) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391797) (lf 972874287944171562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 126454307012636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99739700883462732043010058) (lf 15704342600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175112361) (lf 5534689831825006821388) (lf 16175112361) (lf 16175112361))) (node (node (lf 7600842271574581133446) (lf 85771236081692) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 119854821228616) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395718072385586) (lf 7305604288900155785236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546408279781031942) (lf 837755296490422296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1026938370838528086) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 972881983451938842) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1080976068271767576) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 8043735279319965663286) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699579551) (lf 118760544362566) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227973) (lf 7453367415764194721854) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 118760544256070) (lf 286731)) (node (lf 10625473221738958618640) (lf 1053967664244621336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235342531) (lf 12482838586) (lf 15235342531) (lf 15235342531)) (node (lf 123709555343520) (lf 7674512142180183867400) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 6715398561535624495238) (lf 1080949680529866780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 139652204838996) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194667) (lf 6051225687487578062860) (lf 7584194667) (lf 7584194667))) (node (node (lf 14027071633) (lf 1053941278180196404) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 918828887084433452) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 8634058123372137234508) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 972885281584218132) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 981879282806915096) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8486457135990288580660) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002698) (lf 8855464099248444571744) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440925) (lf 972886381901168672) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8043735281518988918842) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 972865489569316872) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 6346382602072256233604) (lf 92361661284363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 15033368672) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438324327) (lf 972867688861040652) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 8855401020266358947884) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308434414017740820) (lf 8486466160781729382484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915397509228) (lf 7305676347593705472022) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 8043618171440365453450) (lf 918834384642424856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120606761) (lf 9371981916323250487348) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 1080992561483350122) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 855774096536354852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 9371765730346996776988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 8855491099955487916090) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400238163494748198) (lf 7305766411889671651336) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302673) (lf 126453166161944) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 1035920281325846568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 981896874993221704) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 5682272796012252938260) (lf 958563) (lf 958563))) (node (node (lf 954862087049461892) (lf 117657073287254) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961229026295952) (lf 1080958476622889004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104422856248573974) (lf 1053958869091172436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260675) (lf 6272613645666841002010) (lf 3260675) (lf 3260675))) (node (node (lf 10805813389) (lf 15704342552) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 125356540198966) (lf 1532061) (lf 1532061)) (node (lf 123710025195679) (lf 118757994225696) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 855777395071238186) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 116561923440716) (lf 113813212455107) (lf 113813212455107)) (node (lf 15436906664) (lf 6124985642184786214924) (lf 15436906664) (lf 15436906664))) (node (node (lf 3288473613) (lf 11275427880) (lf 3288473613) (lf 3288473613)) (node (lf 59926403915789) (lf 8043618180232095678508) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901350691461298487312) (lf 126451891093576) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 6272613642368306118676) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 1035913683047514136) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557072917) (lf 131953475846196) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 1053959968602800214) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 972888580521803802) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 1035944469373550616) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 9371900852629469298742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371954918371161129118) (lf 5682227753418909384712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260743) (lf 7674737351848366751806) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 1144040757645852696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7231799291609604079624) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3441021) (lf 1400971) (lf 1400971)) (node (lf 8486322024707295297670) (lf 7822194198753371848744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 128657222615126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 7010456379322219577356) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 12483387450) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 94566053642284) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8486529206778466173004) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 972891878654083092) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 1080958476085461016) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 8043744285419708792884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825607806998102042) (lf 9372026976508780085344) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244321) (lf 118757994119200) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 810733699665920028) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 9371900854828492554298) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604253569890156580) (lf 6493992579054663139336) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980775231620) (lf 98965375057944) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653543) (lf 131952670539816) (lf 11879653543) (lf 11879653543)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 972874285930905612) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 16107266160) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795094032) (lf 8855419034664868462636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 9371927890719907987540) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 972881983183503382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236557) (lf 12482723864) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1144013269855305780) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 666609718516678668) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326251) (lf 999917875538673700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 9371783744745506291740) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1144016568390189114) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7453367386077380771848) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433739) (lf 774704907143184412) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 98967589650476) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 112158239719496) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7231799298206673846292) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 123154631426144) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 8855419057754612645974) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 7453205266386399789082) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 112155286896664) (lf 2214846491) (lf 2214846491)) (node (lf 102266662387868) (lf 12214796342) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202833862863) (lf 93466340999210) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506491) (lf 118758665207850) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 8412670146501176623132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 126457528238156) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084331) (lf 7231790286609372577804) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5435957257) (lf 1053934681110429736) (lf 5435957257) (lf 5435957257)) (node (lf 11879686315) (lf 9371783753541599313964) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353743) (lf 131949449314376) (lf 132506252353743) (lf 132506252353743)) (node (lf 991349) (lf 7453205263087864905748) (lf 991349) (lf 991349))) (node (node (lf 963870386419851398) (lf 837761893560287256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148056213) (lf 954862082686779444) (lf 12148056213) (lf 12148056213)) (node (lf 9076770979996205891734) (lf 8412724223781565628506) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 6493992592248802672672) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 981902372551442456) (lf 14966579355) (lf 14966579355)) (node (lf 1144019320927797406) (lf 8412724203990356328502) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424585) (lf 909831585716060222) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 123156108116112) (lf 139646433427480) (lf 123156108116112) (lf 123156108116112)) (node (lf 55531042086981) (lf 128655343566906) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 9371720700947792756776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124496039062568972) (lf 125358956118106) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 972862191302819852) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 102263910498362) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8633995055385167888428) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 9371972922318135263308) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 6272586621870053474326) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 12080021528) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 8412697181293080428596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 8855491123045232099428) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 7453232293481722200100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8412526031313100505116) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 981886981401952314) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789605) (lf 738665113061720072) (lf 15369789605) (lf 15369789605))) (node (node (lf 253963) (lf 1105944) (lf 253963) (lf 253963)) (node (lf 11342749833) (lf 92367030386728) (lf 11342749833) (lf 11342749833)) (node (lf 5302214727) (lf 15436021862) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8191210129628363997196) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 1138808) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390276241) (lf 8634103141776224976940) (lf 97318390276241) (lf 97318390276241)) (node (lf 972894631594852500) (lf 8634103163766457532500) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114775774) (lf 972885281718435862) (lf 17114775774) (lf 17114775774))) (node (node (lf 1279039888305635340) (lf 589848) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104749883086422042) (lf 8633913996089433210934) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451359) (lf 855760903269236748) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 972881984257245222) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3211631) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 117658213859356) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477224663142154248) (lf 14630469704) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1108012517094375590) (lf 7674755336560062316552) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 954848891969896476) (lf 1695879) (lf 1695879)) (node (lf 8633913991695816810634) (lf 8412526040109193527340) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 1053958868151468104) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 6125012668180596998164) (lf 1007667) (lf 1007667))) (node (node (lf 84022336846697872777953286) (lf 139647305891960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 972867689800564762) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 954875276826345496) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 100063611781174) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099679) (lf 118760007491646) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 972885283463266352) (lf 3277119) (lf 3277119)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707747) (lf 954848890963263516) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314800843) (lf 139651667968076) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261609002) (lf 972858892767887372) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 94567329103916) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 8634031101774372962380) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 972870987932844052) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 92367030124568) (lf 1677910037) (lf 1677910037)) (node (lf 4228309031) (lf 98964100153396) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 1026940569861783642) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227927) (lf 7231916398394055458848) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 1144031961552699416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 972854494452875272) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 118760007385150) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 118760410038340) (lf 286725)) (node (lf 53328528777241) (lf 1080987063388209176) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1080963974181027894) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062240) (lf 7010429355525432049672) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 92368641532038) (lf 3506553) (lf 92368641532038) (lf 92368641532038)) (node (lf 127005338427555) (lf 1035913684256079900) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058123378647646346) (lf 128657088397396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772237994) (lf 7453160222693544607756) (lf 15772237994) (lf 15772237994))) (node (node (lf 11879456905) (lf 954862086377865268) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 131952938975276) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 8855401037858544992332) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800679) (lf 972881983049285652) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 11543085080) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 918833288083767348) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034163412) (lf 1080983765390327898) (lf 15034163412) (lf 15034163412)) (node (lf 3277083) (lf 972881983854592032) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1080966172667084858) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 7231844327605877866504) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 8633913988392851816488) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 125359358771296) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 7305631306099873546252) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8634031084182186917932) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1053954471044661324) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 6125057705276382412822) (lf 1007707) (lf 1007707))) (node (node (lf 6862900449933387776138) (lf 1053941275965161496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623145) (lf 1026919679140855860) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 1053968764695822438) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 972874287541518372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 100066027552796) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 9371972912422530613306) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 972874285662470152) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 119856096296984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 9371909852132142661672) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 16107110512) (lf 7449862223) (lf 7449862223)) (node (lf 16174948529) (lf 972891878117212172) (lf 16174948529) (lf 16174948529))) (node (node (lf 810733704834072708) (lf 1053954472319729740) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080961229026328744) (lf 8855491092258906521644) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104422856248672326) (lf 1035944470581657684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 999917874599149590) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 15033171992) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 117659958689846) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195735) (lf 855771897982861344) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 7231979454286396899370) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 128653330300956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 16107044936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108011748) (lf 5682263784414951669772) (lf 16108011748) (lf 16108011748))) (node (node (lf 1187857) (lf 774711504212951080) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 7527091331768779194412) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843385361) (lf 1144034160575987784) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 10469212184) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 8634112172065223917654) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 112158239719448) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 8412670160794827784246) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 118761215451216) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162439) (lf 7674728344649111994430) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 999917878088810570) (lf 548875)) (node (lf 10625756950164884619280) (lf 1080989262411497496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 112162668904506) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 972858892499451912) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 3375485) (lf 614411) (lf 614411)) (node (lf 8486285992611741450374) (lf 1144000075715772444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 119861129461846) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 6125012663782550487052) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 981896877006602316) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 972886381095862292) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437673631771) (lf 1008900880973791256) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 8634031088580233429044) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 9371972933313251541088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 972888580924456992) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 8412670162993851039802) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 59930162274341) (lf 8191075019440519381000) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7526974222789667537028) (lf 92368305192984) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 139653010145376) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324303) (lf 7305676342096147333132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 963864886311043116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531287650685190164) (lf 963886876543598676) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2089087) (lf 7231979443291280621590) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 1026920777309929496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120606745) (lf 8855491096656953032756) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034719) (lf 1144042956669255786) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 972885282657959972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608580) (lf 102265050841116) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575865442438) (lf 1053944575440011322) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007367) (lf 7674701293364533772296) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433745) (lf 128652189450264) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 9371981909726180720680) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1026932871938015304) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547))) (node (node (lf 7822230220957683957892) (lf 1144031961552699403) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961228892078224) (lf 9372026947921477763116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038389123694614) (lf 1080980466855444564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 16107044888) (lf 10537312397) (lf 10537312397)) (node (lf 1482925) (lf 126456051843126) (lf 1482925) (lf 1482925)) (node (lf 123710025162959) (lf 118758262661156) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 7305793452179133595690) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209157) (lf 3457393) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628003282983) (lf 963856087936204828) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 117661435084876) (lf 120410416455883) (lf 120410416455883)) (node (lf 16108011688) (lf 6272559594774731063308) (lf 16108011688) (lf 16108011688))) (node (node (lf 5435957261) (lf 92368305455144) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786292772) (lf 8412553061706957799468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553901350691461298454544) (lf 1080992560946430024) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1053928081825431576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363716796102272647188) (lf 12080578612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571270) (lf 1080981566367072342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 972891879056736282) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1053958868151468056) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196298414) (lf 8486466144289054965814) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9371954918370892693662) (lf 5903588682303826657288) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293511) (lf 972886383914434622) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132508) (lf 1080992560946429976) (lf 123156108132508) (lf 123156108132508)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7305586267904576503816) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3473789) (lf 1663115) (lf 1663115)) (node (lf 1384489) (lf 7895981175048344272936) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194637) (lf 7231817308207136849932) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 981886982677020730) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 8634103159368411021388) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 999917874464931860) (lf 17114783927) (lf 17114783927))) (node (node (lf 85231410240267290920763402) (lf 94566053412888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161174) (lf 8265105214304626065460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066955) (lf 1144037459111116896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 6272640672762163413028) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 7527082315773431414812) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 963872582892437562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 7231862342004387381256) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 253969) (lf 100064886702104) (lf 253969) (lf 253969)) (node (lf 11342766217) (lf 11275272232) (lf 11342766217) (lf 11342766217)) (node (lf 5436465223) (lf 15301804132) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 7231979437793722482700) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801155093) (lf 983047) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 8412724198492798189612) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 8412724220483030745172) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902398014) (lf 7305793441184017317910) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 954865381221548056) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909034) (lf 7527109351664846848054) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701903) (lf 666609718919331852) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 118758262554660) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 10469572636) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 13690830920) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695883) (lf 810733703893778460) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 7527082324569524437036) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412361) (lf 963886874261880904) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 7305586274501646270484) (lf 974899) (lf 974899))) (node (node (lf 47830836387863) (lf 126453166309478) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 7822257255745224917044) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 981902374564741206) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 972865490777276442) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 123151745351704) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 118759067918384) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522875) (lf 7231979457584931782704) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 8486457122796149047324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 128656551526476) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930564976683) (lf 7305577262904345001996) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288604689) (lf 11543863340) (lf 3288604689) (lf 3288604689)) (node (lf 11611234469) (lf 11543314476) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 139646433427528) (lf 132506252353741) (lf 132506252353741)) (node (lf 958565) (lf 972865490374623252) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 11274616856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517749035156) (lf 963869282075738164) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061472918) (lf 8855446081551400173658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227925) (lf 972867690203217952) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 1008923970718318616) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 9371954895824997842998) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 193520556818512) (lf 7231754255613330292744) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457353) (lf 972891881472655422) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 92369446043676) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 131953878499386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 5903651732698609958920) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 98967321215016) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531337228) (lf 126458467762266) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 6125039685380314759180) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 1144016569262653498) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8855355984270085161004) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 8855473095452583051340) (lf 14698569923) (lf 14698569923)) (node (lf 1144050110474928310) (lf 972862191973908502) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 120409073885339) (lf 963869282075574296) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421737) (lf 8634058110177997701172) (lf 3691421737) (lf 3691421737)) (node (lf 122060489244826) (lf 1053967665184194660) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 972868789983297572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 8486313007608072929308) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 9371927876426256826426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 6494001586253917896712) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 1138712) (lf 385035) (lf 385035)) (node (lf 11879653513) (lf 918826691014000680) (lf 11879653513) (lf 11879653513)) (node (lf 6375989323) (lf 139653412798566) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 855760902396821516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 17046757502) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 8855464070661142249516) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112082825364) (lf 8855464092651374805076) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114775742) (lf 7674737329858134196246) (lf 17114775742) (lf 17114775742))) (node (node (lf 1279038238836817932) (lf 13690830872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325099) (lf 9371783759039157452854) (lf 12819325099) (lf 12819325099)) (node (lf 105784551419033653416149022) (lf 118756652048396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 972885282792177702) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3244399) (lf 188423) (lf 188423)) (node (lf 125905424130181) (lf 119857237147676) (lf 125905424130181) (lf 125905424130181)) (node (lf 1477224663142137864) (lf 15033172040) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175128805) (lf 972891877848776712) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433759) (lf 954848892238331932) (lf 1433759) (lf 1433759)) (node (lf 8633913990596238000266) (lf 8633886968994110799916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 116556286296136) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 6272586620770541846548) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 774704900767711256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1008923972329013334) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 972870988335497242) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 963882476215304216) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 7822338321638029361206) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612367) (lf 999903578733396030) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 972886382974910512) (lf 3309887) (lf 3309887)))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 963856090218020892) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314768067) (lf 117661971955796) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288167125515646877738) (lf 8191020978444014092300) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (node (lf 11879686285) (lf 123156845821996) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670284) (lf 8855392030659290234956) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523817079) (lf 972874286467776532) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 1144006672784883736) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309015) (lf 7822338320538517733428) (lf 4228309015) (lf 4228309015)) (node (lf 123159866687700) (lf 1035947769116541018) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277079) (lf 972874287273082912) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1008926169741606936) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1035927977907241014) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 5534689829625983565832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 999903578263633982) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 972891882009526342) (lf 548869)) (node (lf 53328528777233) (lf 123153356161048) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 9372026953419035902006) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 7231790284410349322248) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 9371981903129110954012) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 131955623329876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207784521898) (lf 7674521151578461880332) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 981883684142137396) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 11543707692) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 963882478497087564) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8191210134026410508308) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893641) (lf 918828887084204056) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 8043735278220454035508) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 855771897513099296) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 7822194192156302082076) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 8855355991966666555450) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 7305631303900850290696) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552835717) (lf 85770966892568) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751766537) (lf 11274879016) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260804) (lf 128657893703776) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856897071) (lf 7453205258689818394636) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 8855392013067104190508) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650685304900) (lf 1080976068808933452) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007675) (lf 7010501420816051503126) (lf 1007675) (lf 1007675))) (node (node (lf 8043492070650799079562) (lf 1080962874132037656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120623129) (lf 8634112153373526245428) (lf 8120623129) (lf 8120623129)) (node (lf 53332690034775) (lf 1080990362460094566) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7231979450987862016036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 7822239228152575868956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 8634112156672061128762) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219142) (lf 792708308590264328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 123154631229464) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 9371927866530652176424) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 139654083887216) (lf 14027448523) (lf 14027448523)) (node (lf 16174940336) (lf 999917873928060940) (lf 16174940336) (lf 16174940336))) (node (node (lf 954848892909928580) (lf 112159515148364) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 1053936878858616876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248672278) (lf 9371981933915436531796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 118757323030550) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 15301640216) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 119858981978166) (lf 1532085) (lf 1532085)) (node (lf 123710025195727) (lf 855771898385514528) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 7674701312056231444522) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 131951865233436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291233317385855918090) (lf 983112) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131956832239784) (lf 5903624713299868942348) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1140957193) (lf 810740301231980584) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 8412535047308448284716) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 123153356161096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 972862191839690772) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 963856087935844376) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187621) (lf 126455917625396) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068487) (lf 1035945570093285462) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 972885281986871322) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 981901273039798296) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 8486457137089800208438) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 14496473198) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211591) (lf 972885284402790462) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 118760812691530) (lf 286739)) (node (lf 123705863938193) (lf 125352379449368) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 116560715481146) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 5903633718300100444168) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3391869) (lf 1155211) (lf 1155211)) (node (lf 8486322021408760414342) (lf 94569274638376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 125358687682646) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 6272586616372495335436) (lf 7315742797) (lf 7315742797))) (node (node (lf 7674638256168252833928) (lf 12214951990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 1053936877918814252) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 8412724216084984234060) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7674755343157132083220) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437539397651) (lf 1026915279751708696) (lf 32437539397651) (lf 32437539397651)) (node (lf 135801968320663) (lf 8855392017465150701620) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 1053965466160939104) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522845) (lf 972891879459389472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 774704905868115996) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 8634031091878768312378) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604257418382426180) (lf 6125057697579801018376) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7527046280383705464964) (lf 94567328481304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342766245) (lf 125355600674856) (lf 11342766245) (lf 11342766245)) (node (lf 114362968211596) (lf 126459138850916) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438291535) (lf 7453250294686092181516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944596496403) (lf 15704580202) (lf 15944596496403) (lf 15944596496403)) (node (lf 91882494582086001678942224) (lf 8412697176895033917484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 9371909876321398472788) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7305766419586253045782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 100063611633688) (lf 1286173) (lf 1286173)) (node (lf 8120508441) (lf 1053941276905127988) (lf 8120508441) (lf 8120508441)) (node (lf 53332690001999) (lf 1144046255204139120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 972886382169604132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063587) (lf 7822257242551085383708) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 9371999934020294885434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007335) (lf 972881982243979272) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695889) (lf 9329115160) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 1053934679835361320) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 1035940071326974024) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 6272568606372032331796) (lf 1007735) (lf 1007735))) (node (node (lf 954862087519248516) (lf 119856096542810) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 1144008871808794668) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1144030862041350228) (lf 122610110882003) (lf 122610110882003)) (node (lf 3350935) (lf 7231844337501482516506) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 983064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482909) (lf 128655075131446) (lf 1482909) (lf 1482909)) (node (lf 140202833862871) (lf 855777395541000234) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391803) (lf 936842188364054570) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540203047) (lf 85769960620060) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 123158993305676) (lf 129206509478091) (lf 129206509478091)) (node (lf 16107995304) (lf 6493920523659648335884) (lf 16107995304) (lf 16107995304))) (node (node (lf 2214731785) (lf 1026913083346157608) (lf 2214731785) (lf 2214731785)) (node (lf 11068532857727317475340) (lf 8633913990591875072044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 128650914381896) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 1080949679992307736) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170917) (lf 139650057355316) (lf 12148170917) (lf 12148170917)) (node (lf 8191327264458147414166) (lf 9372026971011221946454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 999917874867585050) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1080980466318344216) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196298398) (lf 963870383869182006) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371950412022486253726) (lf 6051162634893771505672) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3342663) (lf 891817187206545470) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 128650914381848) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55530505183301) (lf 125356808634426) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7674521149379438624776) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 8633850937998068514856) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 14362280022) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 7305604284502109274124) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 1008908580441292858) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 8043699245025388494892) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 8855464088253328293964) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 118757188812820) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986125593821334) (lf 9371909858729212428340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 1035953266674679908) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293473) (lf 6494001601647080685604) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 8043591149838238384156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 8412697184591615311930) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13134604257418382180388) (lf 7453223270889304653832) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 385041) (lf 102263909990424) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 139649252048936) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 139653278580836) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 7674701295563557027852) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801187861) (lf 1106040) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551708356) (lf 1008922872817385556) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544365527102) (lf 7453367393773962166294) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888187405) (lf 1053944574500093976) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 7822257256844736544822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 720652914045222924) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 972874287675736102) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 112160655638556) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 14227767368) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 972885280778911752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 810733704162213916) (lf 1302663) (lf 1302663)) (node (lf 6862972516324592599178) (lf 7822230229749414133804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434569) (lf 981901273039798344) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007715) (lf 7674521155976508391444) (lf 1007715) (lf 1007715))) (node (node (lf 47832447000599) (lf 128652189565034) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 8043618184630142189620) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 9371927891819419615318) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 6272631660065350516762) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 131948912115736) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 963870381587365942) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 936853183950094398) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162431) (lf 972881984928333872) (lf 3162431) (lf 3162431)))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 8634031075386093895708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 131955086458956) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 112161729380396) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 8412670172889455689804) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 972867689397911572) (lf 958549) (lf 958549))) (node (node (lf 18143619768341) (lf 963862685005709336) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 1035926877187407924) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008926171352268890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 972868789714862112) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1053959967663112216) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 193520556818464) (lf 7453115184498247565320) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490121) (lf 936853183480332350) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 756690507358601244) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 12483231802) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 972862191034384392) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 128657491050586) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 6272613637970259607564) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 1138760) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 918828890037256236) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1035940072535146572) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 7010483406417541988374) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120407194820755) (lf 981883680853491736) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691421721) (lf 9371927873127721943092) (lf 3691421721) (lf 3691421721)) (node (lf 122060489179290) (lf 9371999957110039068772) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 747687705479266340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 8633886960198017777692) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 8634103149472806371386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 972868788104249352) (lf 15369543845) (lf 15369543845))) (node (node (lf 385055) (lf 112159514787864) (lf 385055) (lf 385055)) (node (lf 792726454291169416) (lf 954855488033030184) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 131957099724906) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662171728) (lf 972885281047347212) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670533) (lf 17046790270) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833297) (lf 1026915281094344748) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551593620) (lf 1026937271326900308) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204243140798) (lf 972886381230080022) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279039888305586188) (lf 14227767320) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325083) (lf 12214403126) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664121374) (lf 118757188919316) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 972886382303821862) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3260783) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 123155772080156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 15301640264) (lf 1663051) (lf 1663051)) (node (lf 15504023721) (lf 999917873659625480) (lf 15504023721) (lf 15504023721))) (node (node (lf 1695903) (lf 1035913685531148316) (lf 1695903) (lf 1695903)) (node (lf 8633913991695749628042) (lf 8855247897879028072492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 117655797940296) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 810733698323546136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 117659824472116) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 972874286870429722) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1008918473160097816) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 8412634131997808754742) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612319) (lf 104461457276990) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 972891880533131312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617059377319) (lf 981870488727535644) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043708269824413548682) (lf 119860995244116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 666609718046916620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 12080734260) (lf 11879456909) (lf 11879456909)) (node (lf 11611185293) (lf 125355869110316) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229322190992) (lf 954875279242330188) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 7231979442191768993812) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 810742494416699416) (lf 2214797335) (lf 2214797335)) (node (lf 3691307031) (lf 8412634130898297126964) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687700) (lf 9371981937213971415130) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293463) (lf 7231979448788838760480) (lf 3293463) (lf 3293463))) (node (node (lf 18144022470681) (lf 1053962166686400536) (lf 18144022470681) (lf 18144022470681)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 5682263782215928414216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260747) (lf 972886384317087812) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p37370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff48b9517580b645ce22a843ea2df45bc0625171901613a286bd0d7018945be3b6875900ed1dce3b980c4a2db016c0be815ca2d719dc234474980b61d228b4c2e30659444e0be9112a2cf1da40625165a19e09ca8b1c1810f4921ce44888730dc54586362834aa2bf016c14d803900e545763ac87bca2b705f4077829f060e1e928acc5f309d9455e06580dd0e5e1adc86ec6bb06951e9602d90ff10661e94138800f000a437287fc05b0eba1dfc87f50efa1de09da8aac72f07bd454e06283df0ede1f6e43087daa2a31b141a3514f85c20d0a871c015018a438c3a347b190661ec28a6c1f50725452e03281f70ab205ba3f1c8790fc51fbe3ef87ee8ec31d84062476b8ed60312893d127041545260658342a28f1d643b25145822e056a164c3b30591450e28685a70b1942fe03390bea2830c741f8513f81160b2289ec1f107351f3e44887cea227016c07781d50416056c3c9d0f70f251d9e3d888330ecd2e3632a844c94ef04dc64242fb811e03fc17d9112947f27b44d28b8d026628fa4f6c9ed026204d453b49ed93da04dc4b6513b86360a2a89cc72b10fa2244447407d8196035c03e47538ea6206a85fc31b217d41ae44f8829912220a243fc88110fd1dc63b880c4902b224440a47a98f5241ac196513784fe0e4a39ac7070b621cd289ac1f107e9430e1aa83d9076d42a607e90c29137227444d90a8a267011c041474f81f61d3a898c103042144be16580c521c61eaa896c8890f5141ce0249072a257088c3228278a25321e43d051278f261d6643c8758a24b05f4105512380ba031487a8162a2431ee419947cd913a1f3288fc10b0c02086288ec7ab0f760cba88dd0c7065d40a6371872b205221c288cc735222f1cac814889aa22b408441f5113809e02aa884c08b00be088c88482cb0f3e43ce44587aaa1df43cc3d0479d80be44223b0c76911121d823a7c08f008a02aa3a6c7ef018a1d3c3b947458f3a1e943a2874d0eaa1fb487751118eda03123a4c0c50ed21db43a287490eaa1fa4877d0ef00ed443e43c87e8a21b1e9441987eca217133c2f75109844609ca883c3fd0a86110a882c1812189440e023821aa203017407882a9030203143b4876d0e8a1d243aa877b21ff01cc001815aa08701248214331866203123b1c09b065a1d8c3ddc88b0f7501f6023807ca1fb025487dc4c701c543e687a80c4a1e343c406250f790f21dea87ac77b21e721e43b650f18ede418c0ad43318ee20cc43dfc74d0f7d43be003843ea187023c0e490c28eef22243bb50ed80ba00e4077817d218b01cc06290c50ea91e164308784a1b343643ce50eb83b6056a874c8890f39439e031807c8f07222c3c147e591121f92872c0c50f06438e445876aa1af435c3b850e1841603148628790835302440d450df823205b23bec77d10c21e8a86ec15b00e6436e3bb90d991121d52866c0932199414604a9050a1af09c486ac74d0f49434e1918396a1a3227c429c89110a5433e3d280c50e9a1dc2866c32105b506b604881aca197088c13841ad824206b2864c32d218f03143dc90c591121da2861c04d015543060338323217f0894145408380c6020a85ec06706460894146486d8d821d463a8886ca1771bf439990b9a0461c7a81cc04b207142de26984a6a16b02440d643ef89a2180a1f6c3ef01ba0fb283ec4e120f942ce11782310de11d4e3a98884a16308142fb50af814212ba856c6ff0e3d42ae0c881b8a1531bf484d47c391221f0a853c10b042d4296385843b0a89428e1148030a1431c2439a509f828214e284ec5f5102a224441a509b8e421cd243ac8750dc5426627c86c6a12f1e2c40bc881102d209e413889d0f0d425609386f0a12720bc41d87d2a123204c847c89d104d42360848342a1171514409881f913a207a844d0870de11f1644087c4a10f00ac0168626a10b0c8416b5083863e0b62840c425094d41fe23a84a6a0fb1c7c282c5f510fe220441b44fd89fa033c282507b8dee14242935079803600b421750779d7e0ba47ed42f5844e0bd416b50758ad21584095507380c60aec041503f880e40fa838c095099a101c243506f82320512836c79d20d722243dc47d791121f5a834c0cf01be084a833c06908921c5c22350658fd6418e430877ca0c301a4266905f8892417632686510de1416e06a80db0061416634990578dea18dc82ac72b108622044494229845208ac378456f8e2e15bc03484cd0891414e03484cd088d41462678486a09f040c0f48210a09b047c290504b8dca1bac2b8504983da179a275c4b309d5086e081807f80c601fa10ac21b01960852823cb070792307a822c5ff0996140a15bc063020a0adc040504380c60aec040504182120d2281fc095099a11fa2bac5750dce15ba81ec5710ade1c5c81d5033812a1004819503b899217a603483ff089117962f480df0bc940e60318107010140de0f685ff099617aa81ac063020e01fa819c49f098e11fa818c4c9088d40be1308255006140b62c5902b8e56209c814c89d1119409e11682d6908321f43dac891108116e639587b510de22522c9c7250b72164c25f8730a04b1c942308590a04721ec810c89d1135407e09481a6a03b144c28a8030a03708b418f8292a0331c942d3850d0b15405e26d9012a02b1a5424c471f8de61c7a688c4dd09c23442809c43b08b1) (ReplayFast.packedGroup 6 0x479e0b7802d088d479602490e6a3c745dc21951e1803601fa8efd1d1076947761ff8446a3b713448ed47758c2e1a1a09cc09b02721dd43b251db8ad211328ecc37f21d5475e1a983b48cd31aec33451d58ad2111a8e9c4c909fd47463e6888ca39f0ffc8e6c555088d472e0178430a38f20ec3b987550fde471a8e4c22904c9471e03b8007087947162a18162a2e320ec8b851c387fe113a8e0c56520bd46ae13891ab059909a61148268a37f1d6403b51bd87f210fa8ddc7130e754476182911d0595072e0e580aaa373209437151ab86ee463e1d883eaa3170ffc218518187fe10ca3b3c76705951ea604582e30f5145e60c380728f5308843d45177880a100c378517580e6436c875516d8e26173c39d47ad8f361eb28b5d1170e61459e44988390be91d8e183829701d600fc1748762a2cb137424c88091125456e0be90eaa2b3013c0e591aa839307248d6439982de1c6c1c9439187221ba41cc5157a21a10fa3b4c0670ed144ae26291568f530c143d44763810e1d8a3b0c0870ec1446602f9164a1df017c87751098e42446282fc06920bd441e023807e8e9b12ec3a6474580c21d12876c1d521d915be2b78570a0c3101c83042c981160b22861c4b722b142ee1848332a14302348b55015811a462a44ec4c5230122661899178912f01848954895897a441a040c06901012246034918e911f07548b6488b83aa456a444c4b522e92206043917690f30c3488448758e4e430a437c7212175219639090a080ef016c03b407380b601ca03ac05b00e901e602d80788cfb1c8c33e467b8e4619ea33cc7230cf1163e392858e8b171c942c546338dea18ca31ac6f50c690656044819484e3017c138409d810e0272165c08b0595065e0448196833302240cc443f80c210fa04dc087013511960468464887b018421e444380c2110a220c061088109d602f827484f3017c13c427380be09ca13bc05f04ed058e02e816282bb01740ae415f80ba057a0b0c05d02c1056e02e815a88c702342314467811a119a431c4df20290db637c836c8a5b1bdc296452b8dee14aa294c6f70a510b3604582cc88d3023423447318e421cc21dac7270769164639285908b1b1c942c643bb8e4e0eea1dcc72707710ede39383b68a4f1bdc29347338e421cca39bc7210e6d18de37a86368c5f1bd431746318dea18c2430c88110e92136440884c9047220441147f391021fca421c88110852166448888e90072244401478991221e223cdc8790f351dd643c8774907722248b347f9911221623f0c8890ff11f563f087d48f971f843e547b78fc21eda3c7c7e10f1d20e641d8838905f20ec41748259076209240dc83b1035202641d88088fef20ec3fb478d90761e3242bc86f10ad213e437884e900f21bc40347f590de1fd2422c86f10891d2e44e874a90a322744284849913a21223efc7df10c920463ef8810906720cc431483190c220c23cac8610f291d1e44587468f33222c3cc472b91321caa449c8970e55223e447872a911b22343954877912a1caa438c8930e551b8e43b86e28e9721c437140158e9600523a3c7470029449e077805b224d46de1d981dd061e0f728dac05b03a603c40c1829f006e06c489350cb80be432a875c11700ba43aa5c6c4c9171944ee033913aa2871c948a147358e421cd2841c09321054216049908485eb024c17a503180d240c2822c10b208911fe04a847e8167023c05940af811e02ba145c0670515120604a8480890b0254242429380ce0a4a147c067051d0a36033828c8523019c14842df81260b7a16bc09305ad0b6604982d885b7024c16d50278126409a16ec09305b91126034844882db01940b6417380ca05ca0bac06502e902160318084815b023c05640ab811e02aa058c08f016105c6032817082df01940b7501f8122407a0d3c091034d069604881a4835702440d5444b80d2112a226c0690899111e0348446a0a7101c82951b3820e410a80dc04b043503ee033901a808b011407d807ea24f449c03947a98f520b2a8d8c1e921bf019486f51af8c4600c28d6c0fd042146ae07e808f05fe02aa779c06503d205b2753cea7036606c473b4ea79d4e06d477951a986121eee07a832c8f571eec3d5514583ba017c1c09144a34f00840168448842707b42fe8212a34b17f410a444f80d2113a8d1c1ed0bdd458e14f9162a34317ac2f6919f8a2e16823eec8330fb9458e0789162a33b0dfc3d247a18f4221e43ec48018fbe20028cdc02d0869466604881f30ef50ade02482b6a32f07a40715195844a09928c2c04b20691dbe02f9184818b1dbc0625193820a008c00e8080a31f043426480e28ef704343b6c4cb01c51d863b0809c81030af4040476980b6031402d87690eda222443c87550ef601cc8c7815aa3231af4274518f852a0ddc145518d8fca1d523a6c05b011a1d348b94b8d80ce2e323c9c7930419462e1fe916aa1df43bc06250cb861a432a672cd7f087633928c4c7e70ff7222c3fd518781260c640714483812a120a8c2c37b04f1460e02d80c50ed222243aa8077000a459219fc33f01c5460639785c2a2ff15641cb50f5818a43d40ae47e9818a1da43b6888910f21d543f48075000e10f2243c095090d45f6033831b01c545e60ee808922f145ee1c087a4a2f3045c1c09122a2ef00d404e45c18be217028b9c4b300b6)) (q (ReplayFast.packedGroup 6 0xc480e85390276084299fc5ab0b154cf634f86130cf1466e00d919aa67701440595339812a024c8f75337908621aa99ac0e7006a1d82999c723263a24627ccc37d1f313c6e16381571e354cc6388873ca65f1bdc1aa83d923bd3d5e3478f56a65b137435f532b8c1e1bd48144e87812a02442cf4e83a6563a1c2458e82a65712342478f38a64f0ff4871526ba58e17da7acd0210e653b763718e819036149a4a1c81b0dc523e634e894291ef025404986990d1e23dc3ba88f891cf3a4475083b311cd24262bc928091df49ac39548e7811e02447408ea0847b239c11e824311dd239e473823f12113b2e04a808f09ea12aa74fc2c71d23024c76e8e91036606d47754e919dba023c0498e6d03623a7a745c08f012602440c880991d163a441718e8e9287025404986910d36250a482c50b0a51237604a80911d9522ce46e8905116604dc4614905826604c448248dd9152235c09a88dc9eaf184416384610cf93c663e5881c9d17023c04980911d163d5c1728f589d9714442d04e81a64e0e047658f19036e3a02994c03500e54c9e04780911e923b6c0db8e8ca64b21dc3a886be90db21b443b532390ee3d2e422862e9dbb023c04980911d1e3d2c0db8edca643215c33d493f921e0f6449f525b8c2a1bc288bd25b0cf5251688b8732928725143ba8942a63f025404885170bb2168a98ec09501261a128efc72723bd3a8604780911d273a84749530d804a03440b64f4d9e0a06d475c4ea1a61a3bb40da8ea09d273a4c7a6531b8a0612aa98ccf631f0a06cc75c5317812a02448cf53158ea614a2989c50b24ed4c4693a8526a61f1bcc38f887d1dbf1ed442c86d70c613a4e76f81b71d254c360d881b31ce14c2e0da8ea8922b16ac48a5309863e08b41465307a1b6056a982c31b044a0aac14653038e421a443558859113e4ba28efc691058e477a119c233046a1bc2980c829106a17da97fc08b060a1dc297ec225055e0a328c4c4bb07fa110c8c48468a5f717f42f652f9897e0ff43228442a5ef191422052f5822e43d2979cf7f03663d82978c08d097a20ea977c31303ca4442976c0eb01ea37b2975c1f107860692974c7050e654b9e08481eb01c54b9621392a108fd4b8e08481ed01c54b8636284c90a014b7e18c82f125bb089c16b52c983d64b2296dc02d257a40740a352d98d264aa296bc69b20ad226e44d887aa5ab14642b3840b0de14b3603292cca13f15e4287909ea5a7184431a52d1891a122c73952cf8ea2220a91cd239087941ae835858ca59b01a42ba52cb821603f473c47b38fbe1eca964c31d07d5026e8a3809aa58f20e444952c581260c8407152c38d0641c2960c113022e399287ac05d21e94afe02b8030a57b187c95dc7190de11eae182832d0f5644fa95cc30504420b8c16552b781c2033c14692b5803a439a959c6bd06654ac60f7812102e94abe2aa92ad89a2113294ec4cd253943e60ea90f902c10d360f883c306420faa1a2c34d019a0d12955c2c70d423f2a811d02321353ca61be8f28a553183c31852a78a1214a2952c849107d4a8e2d887350bee229641c88a4a543145c2ce414f823606920a4c14f0036052294fc5110a6d4a762038448a53718bc21bc84310a910b6216801f086d1b0e43b87510d8502be08080aea53301442518401085d4a5e2d585f6a52b144429c529388ea488a948c8150f6a18bc36e8526a51f144429e528d8c2e4a2e23a8680a5131444943c4250a794a1638d85768b731c6c1ca453b8a1e14ea177c5b905dd4a0e43b88570cf94a062878538a4ff0d5c1ba527d88ea168293dc4250c8149e627a860aa4ef14a493ac81b112549ce30b8680a4e311d42cd526f8f1a224a936c8350be9163e2d5858ea4d71e3c0de526986420fc2933c13f0a79499630d86190061498e288859a866f0cdc19f526183fa181a92fc1370379497620984a6a4b7215c43b5259905e163a92bc88d06a61f341dd5139a2721c7a92ac3530775494e26584fb01c549462858590a26b0c841e19134a49f1c4c3a1524d80be1fb488790d52222002c139524b811a12fc41d5249811e03f4071524780a202b21f0c3b307c149162418487080212ba8fbc10b23ed463621f918d00ed083e26881e70ac2407c2cb820f0bcd490e0f6810b0ed9419602e8543112a41940b1524186120f7291fc61d0d0148f618487710fba0f7291dc03b08a610fc91cd18d00e948de2eb92358a2e166a919c1ef0242069280fc597203d48c62f3922f8e261cf28a8c2b922a148b61be815aa457049c1ac81a4a3fb041402591fca453075c893522783c20e040ad52258c7e10c2911c5170b8a166a910c11b03ce07040d2521f834a06a4094859aa23b0b8c110911ca1af022402f831303ba435a8d7c625235d46e628691b90a91487638a873aa437042410852198816102437852178fde10f290ac3cf028d484e15090caa42345dc217520f89921122906c50f0a6d482e10f915f21b209c28b0c10d22c14826268844ea40f1c4c2e7873ea40b07dc0b6520386fe056a900c6bb0d6547fe1e88342a3570c34111808b00be44443b891290f6246aa8fec2bd21cd47ee14a90e6a32f01948cb51f98b0e06628fbc5ff042d47d60fc83eaa3e70ecc0ee8194a3e30c740fc877a8f5b088416587ad049147be30e8686a3db0fe421e51eb8fbe1e9a8f4c6430891) (q (ReplayFast.packedGroup 6 0x467299fc50b267d1516293854508a217d2a32d04d0de1518e28d86f0a8c3015c219545f85e61b1aa2ec43b0c8d516e43088550cf9516620c907aa8af206ca2ac885268d514e223865a84bf097c32054518de61bdc5c8544f8d464ba2a26c1e7042143e602e90f8a5071c8c941544b8e4221649cdc87d268d22c69cd88b0a8930eac558544790fa1c7aa22c205138d510e37a9434a88332d4a1fc3a1179550f6116831f05bd50ee0f38216a8731a2c3468a80a86b1c8c3469434a86f1c8ca1ac6112505495e393925691df1bdc09b88eea8673304a18c3a1179d50be5b4868d16c950b639087231761489602b9224a453062491453b18e0a4ec221ec0f308794e2e184938aa33b0a848ce4499882e1262959c0f925654bbe02f92eea0cb078c83243e1861e0f828b1c30722c54eee08391068e9b03cc3a651798d1a4eea01bc03722f14dbe0ef936ea6a71a349a952f789864bda970c10d25c14b9e18e92e6a5f707b497d5151821a4542916c1e124590b2618782c8a18703dc86150bb81ea42ea850c4bf2141405625d9014913b079444e48978622225a44ac06111294fde02b93f6a7d312cc9f453e183e64f829e3c1f3278d50ae0f4816ea5a71a34969533d8d164cf2976c0f125d947de0f691f681030414040488181ce22029b8c1f326e14f6632793d885eb0c8417a48f78d3a23da999c7272665407e0f9901ea04f0c7c81354298cc21122a13c48309021444200853ca84b19143a254238dba1642a10c0cd019e0b640178480a39f13448e7541f833a4fcaa0ec35f0725506e9a191b0a83308fc34d92a8a82f0c6c14847e98fd200040069238839703f40e55415844a0a3aa09c37f2819504686d8074a81f1bbc1cb50bf855642fa8d4c1010161382617191a88e8b38243a2540d843e0a64138536584464d92a05c7130a2e17642b654098bb24a829ddc41b25a5352659286971a913d367a68f62a6174eec9858f54a80f3b3470c817b1c19501638587010e0e36a2a01cb59075a26eaa00c71b0ad20e5a9ffcd450836347a04dc03501354dc60949370a7fb1df40b053fb843e0c4c13853f9808e04640a353f785720bc431f93f5844e09929f9c5110b394fc60f9814e81db03b425c8760a7df1bc48bb93ed8c4200c285cc6fd21721cc29f5c3ff20614fa61fd848b08c5420e1169082a7cf0c4c1bd90ee8137039c04d8072a7cb040c04253e3831203bc039521d87e248741f553e1899e16642f553df8c4611cc34051ff821247fc10853dd806e03c4039537f803e10049b4835726fd4f6e0fa83f2a7b31b9437582b321660c6c14653d780a202aa9eace0d03023b629e9c04b00fd4e3e082938ea7a3007c22353cf8d3218ba1a8c35120514e063229380a79b142c29353bf90fa142c9df53a9843e4ea2963d2c70bf14f2e0d792eaa79317ec2c385e6a78f16640d342f5877a0bd29e2c1d501ea43d29e1d13f0f624bfa9e0c37706994efe40a8526a77b148437853bb836e06c474d53b98a8605729dbc6eb0a7938a6287853c9c4f389471484511c4d4ed62288e16a7670e0444553b18d46191a9d7c0f1053e0c1c41d90f50eaa000c03940178042005c1e683d102894eb611191188f3b0c343ce520b8536482a9d5c03f0ec14ea614b93889cb71fd422e4df99cb6123c6fc53a790fa205429653a58fd6443c8319111001205729d1c6110d1a18c29d0c6eb0dca15ca9cfc66f0cda4bd630a8640a50f1fec3cf517b8c1e18ba7a8c31322f53a9673381d51cc53a5e01a90c49c3b38747a881b51d4938760db81b11d2d380628792869bff1bf43984ded83b64bd26f5cdeb1c0237a40d98dfe9bd737ac6f681b51c3937ae0db81b11bd54e76121869b0c6d4e6e06b80c904324e52704c013000a4632703ce0908a2381a9cac06500c64e5291dc3f924754e6614b829b1c894e5e06d80d700d201942f685eb0a2e15ca9cacecd272a06146fec17f1bf94e560328ecd00c6383e707817b1c013b360c4818703023b3246ac2790efa058a453c8d5114d4e4e033806506ae0e5a9c8c267079a09929c7c2bd01094e3600e828a887b1d6c3f58455087a001c03a524183ae49029c5c29d06654e261839118a33b06048ce47458e8a09ca9c3c6eb0dde08da9c2c2df07920b629c1c21f27030c54139537f8a6e052a8dfd1bf101d4df602580828fc71f8c3fe537ba0b611229bcc65525f94dde200847ea6eb17641fa50e183ae43829b9c7150e794dc62cb90b4a6df16240cc536d83b6045c0b1536b80ba078c3b853698a324d9e20786f0a07f166481f5365861a09e29b1c05508614d860f0816288db11b491b4a738856014c32041c5838a053a4d0d16d134102a605484aa93d321dc42b867893431c0464a482d90ae20b2481d2450955230646088db91b625a409a8a7291b704c409b89e89183268451d81331711229e45388c1026e22c246ac90311aa04d446d4903826604c4481535f80ce0a3401380e2a6bb260404c8960a6b721f43da862e904f163441381baa6b31c4439d53578a1e4d5638d86f0a69b1a649a6535388324d46308862ea69f145c2cd929d0aed4d3620b862ea69714442ff86010b3a488494a534983d64b129a3c6fd0e3d149636e85250c694d1623a84ac8933183c34c862f09322024423449d90ee201c24e53438e3615b294dc6930d42184494d8678a683) (ReplayFast.packedGroup 6 0x2d265be8c9a94732d8456d872316920f2c51c4a438dee290c5848ae7196d290e1e58a4296931bdc81546db89360f24a6386da8dbf21c43e2884306da1b7c31846db8db6126c1e48b71026e2d2439086f717022d1c6ce8d810d364c4a5a4c6f71b06367c5a4872504861a6c43887c5102e33c4a6146db8792126ca6394df07921b6c09b87230dee126c5c487230dee2cfc6bd869126252e26346887110862b9c5c454e98d2240aaa73c0fd0155537e24d86db07922df4a6394de96fb1c8c37b8b7ca9bf1bdc65b944b17371a4457f48c1803e072a36dc7230dee230434686da91831c8c37b849b0792537c4388817298e06bc5cd850b118214a2a6fcadb298f531ca6f8486a9cb14243a554c1a982211a24dc3bf0935534e373873ea86750cc5b446479106213c3235433a50650ca1dfc7410e761b9c1df859c95b71a343488adaa4b7216443e90ac904b184c355945c8937126c1e48c891916321457c86f329a51f2637c8ae689370f243e483cb09361bdc22f8a6514d6288c391869110ee215ca6e865d14c5151641c882510361c1c28485b10a89126e24d925b09ea181c30181af29ca160495081a10421539608486c6a9c70d7ca6bc719072d496e3e4925b1992117ca6a87210dee3304348887710ae537432e8cbaa9ab0f24583525b87921f24a6a813724b6535c1d58ae50d22198c55854d78756198c547525b8dee330c58487230d22224c1d0881b17aa4a9c1af8c990b0a496aa6ac3c90dee2dbc5698b6929a71a44a25525b8a2e4d0c38d925b253950d606e8210a6231bdc98853c582264f125c8c3cb17221bdc5738a2297230f2c53047c987921f246608b8199622c0c34d8ae519851f261e487c917022e42a16c4f50c0d2e4639186f716fa32d25c4d35316252e061e487c90e461bdc5be83c916f21f225bec68d10e2210c9a994d515e92de61d689c68f931f245b8cadd17461a6c5b88bae96e718343174b7197622b9637b944a8f9350b43e48b64947713d4301480997661aac5d4480786820ce407147c98d1a1bdc36dc87110864d4c5ac449b87921f24a70849b0db620169418bc30742322236dc3c929c22d7424dc3c90796126c53283cb299a2984a6b8a5689371f241e488050936345409b845f18ea2c0c65880990db5126e1e487c9100a4a0c22f8807299a1c8c37b88931012126ca6b8c78893731c457f80990936105462f480787422b94a6a943e900b4d6422f880717022b7468a8ba3174e106c04c860f0936534c4024807a99a2dc23e4c7c9190a0f24a7087c90792201a51ac04f0165201e4038b910df228d45944807900e2be43798a3595ce3202403c6f3299a1c8c5be8b890c222dcc43847c987961f2453283c907961f24403865d0e461bdc22f8a230d2221dc42b8a6b29ba298a403c3c90f92117c1e58a350e46295c4038a60946b0f2c51148ef946a28ec403c41b0d1e1bdc4498871286a2024421849b05ce45e23e4c3c929c20f244778b7908be538a36dc6f70486106c3e4849b06da201c36d8876a6cf10349b354e39a2a1bdca718c750132330c39088931012126c20d8cb0a9c7345409b86f716362cec5a4841b0e4252c25bcc6f708be50b45c08add0d3a02644498809093610545bc48ef879253844774b7f90ee215ca6e48ef96fe0f244774ae5a99a1bdc57248efa99a538c09b86f70e46224c40d94d518e20264477818b0b3a141c29454d58dee2b9e12194a895cb2b9ca6a8ae4a9c71bdca668af729aa2bfaa66c68d2999535620d94d496ff0f245bf94e1a98e537c24054c7805e007ca6354df81c2033ca5b86630685537630986ab0cf15356308872329a9536e20d93cea9b3434433c4b7f96fe2dc65b28b7129af106c30887230dee535643894d390864f3a5b8c72316fe2d9437b887110864d4c5b84b7390862dcaa68c84322f1533e38c941c9a2b345434d86991635345659d869d1a295336348868f1631532e04c94c99126202424d54c7881e1004320866304c553162178640a987530c1b64b7f8d1e1a345bf54c38dc214aaa60c81b0a5952fe3808c98a97b103c31354bb874a2a72a5cc3ab155152de26386c696e74d345b954b5898e12023e4c7c90f96206c39586d90a5552ce19e8a1ca96349d429654af8b6249aaa56c407099a1202a55cff51fda11447f354a59902322ca528c88a9531c8c308868d294f415431854a58d1a512aa17cb6f285e512c5b649e98e46184434689e8a947127c26385370a261444243541ba83615d2a50c7130de151ce06680cf28e5527e38b865aa93b1b1c19e866aa937131c3015499875a2712a4bc7070b6e4422a4ac487098e12baa49c205258d5116a228a60a893512466054918b623542933c42724cd215642a884326a1523e37986f5174952369108604a91724dc1d0890c8777424c1dd5489890e037c0b6548783e20fc2936c82924d952161d58ab6a9070eb44df5481875a2732a3fc3ad138551f61d689caa8f71904a3cc2570cd951de368871ea847103c243528387ca1c543a146cd8a561b2e40d88468cfb4a0c36586cd0cfa20b42c85283911a4a0c8479422a8eb1c4432d547385be00bc24354718d4621baa37c1ef0242069aa36c4130c81424680c9091254d33c620c8cf0a8d74da424343518c1e0d420dfd26f037d4cfe27092c6a05740ac99f54698e0a1a8c39854678626)))) (q (q (ReplayFast.packedGroup 6 0x14246465531883654c2a9ac5cf26b141de34f945c9f5b41dc7d65501aa0222325f7c7070e122fba835c7070b6e14348358730aa67033c2f755318832334a665c41b0832332a812c50b0a1a34b233dc69f0cf513be27b84ef01c520b641690249a471c8c691552f8e2e1bc49f6c61f27d954b620f853caa57143c29e8057086200bc13246e18dc21632a94c15107210e7e1cf8b6caa4f093c12c8030a9cb539441f54d18a324af2a54c69b0d1a2d1a434c5e10e7519ee34d86f510b22234a54886910a21b04171867a90ab215433d53c3905216342d28742a2870c149e150b781f21af4185911a9057169c8a190b7105545e637a872329a13d66365917890cf3d644335525818a20c42de552389a612aaa90c84325b11fde3fb8846aa3f014c8ca551d8da6163224dc49b0d161a443468b3c9aa716ac2d88d5293e716ac2d889f28cf7184433d4d9f8e46367a990c8770c224c82a76c4cf0bcd20ae41594eca9a35344438551b8a123162a66c81f11193456a668d14aa33486422755178dea52a2a8ac0cf0bd942de20990b6aa27037c27f55118a3240baa87c3af137954361d289a8aa171464a50550988be42daa83c4cf0905541628c86f0aa07131c241525d88be4972a80d08f0b19427620a84db213a4f32415c82b102e4f32a7fc5b128d153f620a9310a67b118499e54fb8c9253e64248866a9ef1c843918daca9eb133c24054f3882a41eaa78c5a50be953be2d29358964b53bc34e868f164953be67d8691162953b6285858ca9d70074017842ea9d3158c37854e18da64c4295dc61525752e8e3918ba29a9335243458691164d52eea5d8b50a9bf1a5c89c4be78e061bfc5f354dd8c36094432054cfa36240f2a61d40318cd0e765e9839d156952961d583a1153d52561d58974a9230e7c4cd548f87562aaa98dc4cf0bd949b60478095018e035498d4bff8dfa1c0c37f8bfea287450c2d3926c973f184c34f867a972f1c0c89c4b9397262e7c2d38b96972716c42d58b92a897143ca505431819e179a4fbc7030e022f121cfd43f073e2f4a4eec9f708c2277280cc7250e46360264fc7250e46327a1cfc39f139d366ea4a84ac9b0703842f34d23911a423c8124c03880212025d8c5a724da406258dcb1b0d1e1a443458b1c973b2e74348868b16952ebe5d7868f0d222c7a5d7cb470d3a34925d3c6a30d7d2e8e39087251b052d263928b48973b36ac34b8b46968b090c82b4b1b9636348c34e8b4496e310042424b1b8d2a1a5c58d4b3b904620aa24dc49b0d2e1a4c59d4add8dfa1c0c601449b9b361a6c5a243bf8dfe44e21a8c3bf09362dc41a88b9d175e2e8ca478ba707922b725d3c7250d36216443e90ad28962e9c9ac8bb086a32dc424d83bf0df252449ac9283079246eca188d6b1b022d1c6ce8da51802143438787250d360d42a48c3c916e2126ca484b71877e2dc2a48d49119850efe1df849b294a530c66154c786720afaa61c3c916d2524637c8cb111de5242a52c663289351245b45491a8963302a3ec5ab2921367e82a935095b729ac10289d089372b6c5b6849b15b60f24a638cb50df20ec46cf54418e324fbe31086f0a1a3013407f80aa9abb16dc2d58d5c95b74344379849b0e4651041e494c715b64fbaa20c3c9288102960528427095d5106868849b298e2b6c379944b16dd50fe1d083ad1351507e26d85f49083210438f536386be4d5a89cc6f32271434686893630d1a1bcc39193ef90e221fc39d86fb0e3d4d8e1e4868d2881434624d83c921a135662db8d58a1a3434494194c7287d4346a638cb717362c025c0c7c510860db4868863495cf14449b1449b89362db424d8ae70792117c37c865d160e32ec34883bf0e462dfc664449b95ce126c39186f310e221fc32e8b01077e4fba580c6f32895126e573849b1702109432e85110a7a04b4a0f859d03161a441e48a2328fa2c0457e90ad10fa1e240dc8205130951f627a8607215212ba9f7d0ad1979348637e86ff1a412e065c08ae787924fbc5b6947d0df22b9c583547da7de32d2a19c7170de14fbe1e493ef173650cc1df94418de62b9c379944b161150ce39186f310e221fc8568caf26b2512c65b4b9b8d1a2e6a9b1c537252a10049b1542f874e2d429f7c6f3077e50ba868c413025a14f25c4c71927dd1b6e288805700a614f224dc6db09363212402c6ab29ba4344974449b8db62e24402849b16e21b6c5c486f9294914162829346a6270d7c1e24b8996ba1b6e36d8b89286540ae34d88589713126c5b886db07922e22740c41926a633c6740884697131cec37d92830dee0ec45c494410d1a33c46cfcae7208d33c639186f722712e2639186f715b62e225d2c50b172314246aa4b898e761bec42c887d0e3e2db25c0c3c929c12df620d841919a11b6e24d8b710db6126c66183c9193e142c39086f714722ebc5a38d9d0d36224c50b881b15cb04d42944a39a8fa2da2477c69b1605230634c841b2621202620c85268db7126c5b886db07922e441e48a390936117c47784f50c0e230407080cf296e1bdc5728ba50686198440489e895cb2b945b748c1890e23049224ae595b62b92477c3c90db6117c1e5872311de288251cc49b14722dc61e494c69693142c9884a438506533a51cc3c90db6126c22f8a4314722d245be8b7086d30da48144b718e461bdc65294e915fd) (ReplayFast.packedGroup 6 0x588600d9620ac4f07cc0d2562583ee05ca6fec18503fa3b346fe50c78616431c95947ab84420b8c3d556239cde39a43d48e6cac4300b4218561f83aa1e4c0ad4f2586f63c92b0ec1070109586e116831f0515586618d834aab1f0484ac7495f86d606140db895eac2f040c10c561582e605c406591e0ac271334203844eac230034009911894b727041028a5a95b72b6c656560fa7b24c14320560d880253d2b05c4c5097217d2b04c4c50d71581e2e4859cac0b04640b8549b83ea05ca2e3c5c72936166ab01c4b309d1580634995ff8dea4c3c36886cf294d103e375859d0b42103ca7a55fd899e11fa99bc4dd082e1afc99b93ceabf7210431b55f9895e140c23784ac9147213c4514ba789ba2e9aafbc47d0b3521b635087230de621b437e86a10c261c8c379829d0c92216442555f581f212dc86455f38f9a0edaaf8c0571d6148d62ec9234a6431bd499055ef8e4e524a87dc1e70122042c87d55ed83ce06928c8c0f9232100561fd8043002945be02d916e91cb024c047830111c957ae32a85e884c7098c1e39084a4270dfc909476d820e018c0fc876cabd3024c18f80e2abcf0b6c16b82350d0147160f191c4abcb041c2fd9556815b040426384a1015a007c23f55e3902a1fc2a45c0f100ed408e073803522e9248e4918936924f578c45d492391fa408c49395e5124616c449e87152915579638d948aa047019c03288fd0742243438a8391204624f2af1c3ad11f95786261821f22ad577e1a983b6abbb191485c55db826e14b2aecc6ed0dca0e5a98ad3150e3d575e38c9392abab4edc32052b386164aca1f0c1dd07c1458e1bf9162aa771a34a9d53518d1a4d4261ec7211879313e3908c4ea8570464a1552db805e4b6a9bfc40d26fd44ae18b912aa1e3017487852e588024b9291ec1d724794e9602e93a4aba70dec9fd510d8c8a4be48868276a2af19148ab9380aba3115c01d8074a4731e8c3ad8073000a09ca21ec17d087a1154831888f0022000c91c4ded811237b2ae7c6f520553b7e37a8edeab9b173c30355cb80aa41e40a355c9887601c472c55c7879a0e7aae2c7010e3d570e0c08548ab83015421750978a1604cc2949097215556fe2e48606ab7b56f46d586951a4956f6345868f1a4d226e44d934690cb16ac43255bb8d06409c32d55b9811e025425655b7812202542d055b5a53a483c25355b382d24e82ad8c1690ae655cc2b855af875a2d9aad6d5592abd468638d839e9d0f024404a80d123423a1aad5c6e70dd204aaabbc6632aed0e7ea17839eab531bb43728394aa7f09fc1f84fb38dfa54fa6bbc1f907e135767d48fb31f6935566ae8d551aed409698b9025006146d630d91b4ab4f146420855058e3654126b4d4051ad15696a8695a3953e56861d38974aa1b0ebca8654b9a9722d6a95ec3572579567eac986c685db0b1c176559d8b8a4a82a5bd589296d53169e68afa989f1c9c3918c4e987b1c943938c3ca8c7108c289853ca00b1b541db4fc38e2e518a7d0d0051fcd3ac604a94c49d573aac7e18eb305ce3e92755ceab05c60ba47584eab9d560b947d04fb38e5e3ecaacdd55926a9566626585ecab2f031c0698342a00b400c3979004ab2b0c6416d53558a2e4d52ac4c0e12b11564e18c8682ab230c6416b55138196544aac7c1ef02dd56365df83a71375452606e9148ab17558c18e8342ab13033c1a15587844e0b729ead3d5030e05ec70c558583de04840b655838c2e1a0aa62c401006146d600e802f29893d9e7c48fbd1cae3f6c78591b51ecd560633b82caaaff103423f557d8a7a242437386ef0a2a4074112957b872e0e4c0fa816eaaf355c4a88d55f2a2154ce0659532a8a31be4a28553fa80a54faabbc3cf2a9955d6191828caa9b553454ed49513360ebc54e531ba6361682ab9c4d108915586ab08b4eaae30d5c9aa556f88fa49ca1ccc399072155b65e385ab1791409628f819b204a53d42d050258b361674240819b20b52e468128b911a614f1604684bf278955ae38c95590de155a61ff955ca91f523c5ae5567872e559609286f0aac7033406583f0a9631bdca5855619b5a0b1c629555f8e36518aaaec35b06ba00c2811c6fd268e0f54811555986c25562a5fc06701b252faaadc55f0aa61bc2aacc3630061555e26584feaaab1cc43828cbaa75f017c9d75553983e0f645e9555189b617e26aac5b11aa952165b794851991553e38d851b06c61bc2852c50d0b6e4292aa2d01d006204ec29c4a03940632aa9a1d3430e361bbc1c9525793a233241d68b6ea13b1be492b501397fe1c7a501d545213927f603f82be93eb137480949f393e627f42db89f493f7280c2d389fa8fd301843f4414b80aa10bc0a5835722ed55365b6954b956a0ea44e743a397a62ad41d189ceaa93303c1ec8bc2aa8f05ac9425545994216ac6555543823a047c3784bef8dfa2fbaaa0c1eb07e1427663c8ca1191242746335495875a5252559c3ab1565529626d94a4a97f019406b83f1072152ee2e8816b0aed524634a91389ad31bfc6b4439da9220e72a52c41520010e761ce8b6ca9235294a5d4f398a3a1202235c4ab248a11ac8284f358832367a709cf391c26115479a456d8ae648142b6543fa68e52fc38f4c078dfa1c0c603542fa87e50bca48553f8e0a359aa9ec3ff089554ee3088678aa731c0489c55378a16)) (q (ReplayFast.packedGroup 6 0x45746f4480b85c60a5c19745b388aa130c4449173088236cc73b85b3101639f29c6d38d21cd1ece18882cb0f661acab4dc4cf2cdd4eb61799148a56305fc8754e8f87f63a3c739459781164eb21c2c05703a207640eb81d503a639f47388e631cca132c2fd855900ca024409085ed0bce4ac439c8597070a08a4b4d56a9811602347368e77098e4b12b53c297053e39a46f496a5a99246cc73c54c9a3d641cc6f453db8092020a8f5c0f9062a0a7c8c8c4552849300e24f8c02a2e30a5c1718878a2c7127c73950c38b3241c217ac30722324ea41118e6905ea39b285bc1e503ba39f42cc8e6490bb458c731480b896a430c42e87f9221e202c21f919107ee004c1fc8489216e39ca861c30b0d7a03e425a86b30d6e19c439690c3087e443c40784ed0be24f8473281dd03b639c4731832307124f6a861c1d107ee41442cc8e6503ba076c7388e6306460e241f950b7899e025418586bd096a58f4a7a85990ce2399491281dd03a6076c7348e711cce398c85b8e6b0c8a0a5c35991eb04e542de03281d10d7a03e4191838901c6040c6f482a922ba4474b0d8e6c9b670ff473b83f91ce60044003800d07ee0c2c35e80f9096a01843b980c50ee245c440887df0f0a1ec424484ed0be236cc35986b50c8619143968e6b218639f4b1e93e10b0e399491281991cd20ec495c8e6d204e4c241708295216d430e07c86bd0616430c3978e671ce2406c1918de925fa45bc6dac2a51cd136ce1fe83f91b6636d434794c8ad4739bc8aec30b01f20a5422a94251cd61af41578e690072457403b56a186161af414a80f9056a0aec7358e690c8a4e0c89487bd06655a7e0fa81732d3b156473d569ba2ee00c2b4cc2b72c070a6473454c5888e50ce2ae8e7aa7ff19141fc84c3088517062a08569285239f428184c50e5e07942e05327877a0f448425039a0724e7a985c0e30e76132c36351bfa37e395c22a9000a37f11442298e5c98731c8c61c5125937a2d6c1d68c7896431a6c34c8b20a1c7322c6108ca3212e29aa835c35523bd3d4e5e583d9182d3c3e2ad85510de12ba65718ae907b22c22775c5610ace42ca774ce2b03023c82772d55319913b8e077912495af3224534813716d9289eaac85b8944305ac38d857092ff25fc56b8a27026a288256bc13102662b5a4bfc98912ba04dc4bf4c398e4a1c9c61c448f9dc63c3c2478e789dc7124c2458e769d3303cc8df8e989d9f05f40b04ecda7fe365a757c5d30e753a9e262883a901b122c74c8677101a1fec2324e9d86ee225a0a6c05502993a6624596029d1f012c8734a75898a43b251ec401086525ae4b58a75026a28f2556caad12e93a1e34d841929892ab65568205143937ce2f58df301c5383e09381a49bfb06448354d238d322c2a498cecd1bfa383a492c433080212aa490c68f1a4524662879432920f241c47a421781a2031c10b4913ad261bacadb490b8a1604cc294490791b224c44928921122624061638095011e024c04880991d5e3a3c23081911231235e48388d71202242c2308e869d234c2c7744e87812a023c0488ea71d0e3d4c0db8e989d0f025404780911d4e3b9270ec4252b7123e645e83ad11fd23de47c88f715ed380e1e782109be7035474341cf811e02440e780931be6380a4f4c6f513d137ce0498e911dd63b3c0be88a8831f12ec993418d831a063c8714df1836a3a726f7ce1d1dc50b966f882e51bde0b8c6f942e585ca0b9c719569781a603441f54e8b9d16253ab4ac3b312255a4e04a80930d0d5a4628785790ae55a3e29a8432ad1b1f34aef4df19be238c41748e40a8bf517c341568ba53a483c25553b7884a4edc93d56898e461a3c42c53ef8e224fbab43c02d0a3a589e2d096270b355a164209350ad0712bc255841308be4a6ab40c093012a1dd212fc42b04bd094e30d825324f559fe2ec91baacfb196c8298680a28f0dfcb0f4881a28e2202b3dc419298559e62cc9048a2bb457419956778226057a991c21f053609d2923c4a10202131c28044a5894a491a6cfc293057d2826307932293f71a346cf49f393e627ec50450c781f2431a384c7090e420f644a2567583f2179ab39c55520a559c61f4816eacdf10342ca8486acdb550c018566b87260e5c0fa956726ae05bab34c3e51485599e28885392ccb1684b31d3f10b35511e11982d8a5234a44a2356618e0221028e5c01d2395597e02680b2acbb109429b55adab5a00c2b2dc7130bc61cfab2cc4cf247d1f8eb1682a52c6110761fd84650fc61072b2bc3b30cee306ab2ac9090af2594e02a8536a11741ec284908aaca31874341564f89420134057564d8236047c2ce564b89ea129a746c1b703623a32b24c31304ed306665e8c1907b22f32a12c4c328495476264844c9e9f16ac810908f2a3a1cc233ec7230cf9042e301810b0c093a8e37b88589d2b3a540da81b11d453a5674a81b71e9d3b8e7718e749db73b6c7354ee99cf63b9c0d98ef49dc73bc40d98ee29db73b6c0d98ee8928319dc4a0562d807258b2b23c03900e938660bf81891c31591614f9238ac8700a4218415d822e0572b20d543028958fe1688682ac7b133c9bb563b921217ec0fb85390a2a05bab1cc7bf065958de1728305065958d62028430ac6708cc8425631a2ba0cb2b17ce1f02fa3c72b16c2a500e5300e2638c02ac57115476a5629834a) (q (ReplayFast.packedGroup 6 0x39b4734808b06225b3c3f381591bd15b3e1be8e70acdf0a546f493912c2d43e69d290f90116003473684430c864c229c8cde901de0374112937925fa39d43218e7f098648ec73980570c7e4e42aafd15b1cc94dc61788346a56b557c22351fd822e02240e8837d21e129d68ee8e728fcf07ac0fc8e6714ea39f20acc27d2569008e1168e6d01160894734827d1cc647f419185431cfa07e410e86431cfe130c01187e71cee056473c92cb021a399c73782a521d91f9e0678287045a08bc19181f90c421f9c9f783f28fcf1a0cb3740239cd2398c2a18e7d043a009c011801d01c6132c2678e791cee05643a3d0e71bd105661fe8061007245cc3a687e702b21d1a8fec22d23275b8c73645c1a326170473c5193a3fa39cc1c7838727b21bc407c8e67071239c4b74837701ee464c32a937108a239d28c9c2b10636464c14653718c86195473a8e7f00c212d41fc8317087e1fac88787db22220f7c1ee80890e5e0ec473293711cf95abe9829617854e39a28cbc109232d4fa61598e6ea7cb0af48b053499b6639e295bc3171cfd479e1be821f05320c4c13887a32252418c888800902b51aa62618e7e8b830ad418d91608afb0df473140f98afa040c07c8e6b056a5b5400f90e681f339fc9f280f91ce20af4737837b0b82398c3548e7a8b83040c8218e6927ca0a5407c8e712ba644a43de82bd1cde4acc73c84c90f4620c40f491e700fe007c2e044eba81a39a207cc0f909d5478694e8e768d53078418491e11bd203c48ce8181055239ac87f87dd0f7e0f7c1ee832d06660ec417090271cda022c88086a91cfd47860f081032c2e410c0428e7d1cd24adc3ec91e0a56f0a5489493fb056a39aa8f0c3090b7b0f7c3978e7e89d713ac2bece750afa39fa275c06302064d2473690431cd24f9415e8e6f061a087c14a826b23c209c43cf90f3257219c43d188311cfe19dc73b90532de2406c82990710a2e161c2a0929d0c86101ca198e291cc64db473290c31cfa15bc0f185850be216f207cc0f91cd60ad432a92b681f3133426484d1096239fc07c96af1cdd03e618a8103208639a410f826b00be39dc0468e7d1cf20a7407c86bd203639cc96891e104e21e7c3d391290ff6204488893e90b5a13aa8f0c377020639ac1bf8e6323c23bca97fc643298a39e418f8e6d063639bc73f805d0606038406692ff2d8e20cc88794c90d6e1ae435d86771cee195473a844307f2458c28054c981c20374396872f1cfa5b3c2f654c5863e39b4045831b1cde39fc02e830301c2037407c84b90d7a1dcc3b587df0f061acc35b86770e5a1cbc73b8e7d0bde161c2cc8e6525820ecc0cc53899cfe1af425c80f90c860c0c07085412712398c02e81e120da39ac18f8e6d25fe20cc35b872f2ddd41b60f0805d0702235488891232252003c13c48d58012002c46a480b8d7a03e41818323064239ac73694c92d4e39a43ce906d10154e2622294c4a3cb022c11193a9271239a414a829f23ca37a2b79c30306360c747358e7104460e049b6c2790efa4db2b78ce7f0986131473a96ef9cfa5bb62aa8e7aadd71aec35e85031cf15ba60ea81d72dcf398c1c48e70aacb048cab256e5821a5b8673c96df897239fa86cd0d900ed3b3e0828de900720424733810d1cf2039406681d502fa5b7c73596e1096612d47758e771cea0a341499613052a0ddc2a0807321b63b3ab70c0e5020a37a40848e672dbe39ac0be81d50072022c06780cd2dca39d4b70828d05260a541bb807321da1d5418787771ce205841c1838b0a825462b72c1091cce04146f4817d03aa022c02d810d1cf2039422a96470eaa20ecb71c3111cfd5b8601780cf08913bae25984b5096e39dc73a8e7d1dd6584ab6fc1d5061a4672b6ec17d231f05b4731513f860a0b8c8c7913ead6715042a196b2a8e716842f7509580d20f0c9b884d103f24b14b6e8e7720a61664a398567216a19fc84a56dd878613440fc92c501ca0c8402e808d09661dcc4008e7b239e155473992d1088e0fec232802f2db719c416f56d9a55e39eaa09c541062a5b648d994131cd15b663d1906306fe0582b6bc00f04e5580e0249602adab195495b8448ada7018c08280e2a5630ddc1c492b11cc55b4622a8e792d9f17ec73d56cd87625b2e0d781a4ad93075c045830f018a43843ed81af236e0f7473283b103495b1e045830f22215b1615493d91cdd4afe8bb92bead6f019cb1680731cd200cc112803b006245dc73956178bfa07b4b0b4db3ad6e36cab61c1d103aa074c7318e650ab204840b74db3a71e36cc73756c182425afe8a58e7aad7b07dc0b756bb8d7a39fa839c6451cfd36ce6d990731cd136ce6d982a3154d5ae61858e7ead6f114473991fd1cde012c0418db39b6639fa2d9ce6f054a03e418596a30d7a4c2419782e31cd913b62d984ecad6b040c9658de922ba0a9401c96acad6705d4731457dad5e15f473756b187620fd2b57c2bd27c915f6081857d206a439c6d98e788afb040c9e98e730afa012473482971cd60ad40424297852e4ffc32287ed21aa4e0ab50d38f1cdd15f62a0857d2d5e398a2bec5430afa39f49c784cb1cde5a8473c56af820607a40b7801b206a439c73c8db3057a39ba2bec5410a8639ec73e901b0bfa4124947857cad5b03cc03b56ab844a4e42b50cdb327c9457622a84511bd2406c7394db3ad42) (ReplayFast.packedGroup 6 0x32c0248e631cf61574078844680930044735806f1cf203dc05e81d106260c3473a838120da43bc2a08295009102f60378e7901ee0c3473a80111cd6037c0468089017a39dc732840703de07c47318e7120da150422347f984de399c0378e7901ee004473587f9011200040048e6503de07c47318e7102fa504491347f99cfe01bc73c80f704da0c3473a80111cd6017c0e880df2dfa0c5488891830eb20a6cae880751cd239cc019800307fe18fc22391810a824a0487a84eb8aba398a137c06f1cf203dc0088e6b03a203e40f481eb1bd2398ca338e7081ef03cc07b832c84db190c1368de9061a39d406f80cb01e21122136c643061a39d40088e6b03a2037c1368449253a0ffc73b8e73011a00ec150916e84db0044735831304de09b473887f9225625ca186c0111cd60c3473181f51ce20c4c0378e7903d2399c07b84eb1bd2115425a907311330a843a244eb802239ac02f806f1cf20c3473181e91cce03dc25a81ef1cca02240e881f51ce20c4c8889129221e032c44c807f06ee012cb0a8e730a8211448f6430d80de39e425a80111cd6017c0e8830d1cce03dc27585431cfa07e40f98e711cca4b04189838101124444878912902fa37a444cc0111cd6032c82180851cd20a549fd44eb80de39e41868e67096a03dc21e8db31bd10c360378e79096a004473580f903ce07b40f58de91cca39f473880f30a862262078c01f00fd01be0378de901f2399c0088e6b061a39bc18380f501e10c3606e93e481e301bc6f491b31cd203e473380111cd603c40bf8e6303ea07bc0fb90bb1ce2399473e912901123a9c97740f1802239ac8a28e7d1d4e0c3404480091cca07bc0f88e631ce203c41c084eaa28b45140fb8e62a28b07cc73281f91ce200447358381228a13ae3be80111cd601bc6f491b309d50c360378de9236639a40088e6b00be0744062877120c6435485d830d1cc542ee0088e6b03ea39c41bd940c861b01bc6f491b31cd20044735805f03a203c496081f123ce39c2078c0111cd60744901406f802239ac0378e7103ea07c43fc8e631cca03c483191d881e301bc73881f91cfa1fe40f881eb1cce03bc7538e6501120044735805f03a21d6c8af8e69018a004473580dd061a0c1c8f0406f802239ac0e880df01960c4c0788e6303de07dc0f48e651cfa399c04480ef23f201bc73786c521761e4410685f10a0542ee0088e6b00be074441d8ea7898a39fa037d1f901e2398c0f48e6701de07bc732808903ee39f40088e6b03a2037c065829f00de08342f88503002239ac189805f03a21aec85d8e7f1d4e1ee2037d1f901e2398c0f48e6701de07bc732808903ee39f40088e6b0626017c0e887910f2a20ec91c84c10c8601bc73a51f9adf203c6b7e80111cd60e0418981d101e24e3473380ef233903c60088e6b0efe435415080111cd60e040e880dd1ea24fec86580f11cd247867368e6f22d30bc48a8512ba1b601e23fcc1eb03ea399c0be8e6285b30b7c24383b123f101be25e91e0802300440378e6701f207a4b7d8de880df01bc16c8189002301bc9f480110fc703d4078832d9cce03e46f4401180de00443de875927220b6615a8de8802347f4037801105b239d41578e690caa03ec736830522d10b6689593d10eee01bc00893b91ce20c2419682af05c20c246f493d10ff21f5c8fe81d101ba39a43f182e306fa39b4731822d01f60b640fb86430ce239f473f872f2c114ee60e881f503e207e473192c1277239f29e8c755272244ac6f453ad860a0b8c3dd539180de0acc1578e6f1cd203c4b1651fd80de0abc0378e6923fa4fa29c6c1e903ce398c8758e64a3fb44ac6f4803906ee00440e880f100e61d543eb877712e61f8c738497383d607d40f88e672abe398a3f1c0f106121f8c1ee82e105c625ca895c2b500dd25ce73683b1204d05662268e7480df05640378de882b305640f48e67031200444ba415980de05622e0c65505190d1e9bc8e6882cb06046f441599cc637a40b28e6302b239ea0b2c1811cce07ac73881ed1cfa079c73280dd02ca0a34145864306ee39fc87584c5062e1dfc8fe883301e244aa0b2ce6703d639c40f38e65002208bc1168e6d078a0ecc4b941599cfe37a40be96f502b200e49c88e6882b305f4008815901de07440b2807300124c1a0b2d6fd00b600440e880ef02b245d48628e65062e07c4738404981be032c9e890e68023032c06e8295068e00449c68295068e00440b28e630196439c0248e69054617047374347852a032c1a38de921ce012473482a32d410d1eb7c8165852a05946f481810021059614a806f81960212008c0dd1bd2004497e9616802337a402d81d10196037432186550ca639fc73a84c30022398c0fa81ef03ee07a47388e651cfa399c18b872f011203bc91d876b0ee239cc87988330d6e1aec037828b2c36087473682c905c20ca41a38e6e80df035c0688287054e0e1c0b292bf1cd1004673f86551cea130c6f493ad002239f40f6806ea75b37a406e828b044a585a037d66f1ccd004673a85431cfe190c0e8837702c21e043f796cf088601bc006801121e20c2c1888e6f275a39b2b7ec1891cce07a4b7dc1811cc55be673181e92def062473356f58986131425f8e751cfa59cc73b512ba25639bab67c54308811f9e3aa8777245905661bb80cb01ba0a2cb0d8291044a))))) (q (q (q (ReplayFast.packedGroup 6 0x39e42658e7d098e39dc2c480b90f0a20c40cb85bf035e17c410390691ccd1ab673f81211cca07742d18e6b00be022405b87af0fb61dc488890d5221e1ab42a094331cea191422180130edd1ab60908e65011202dc0ee85a31cd6017c3ed87711066435401689511cfa1ab4322844b1ce91ab639785a31cd602dc01596090ce24e14736936506ee1ab24a8c5a31cd6017c0908e65011202dc0ee87db0ee2435401692091cea19141bd93e7281a5a9c1508e691cde0ade15b8de88fb7048c09084c5098612fc73e8e751cee41d4b0947af80221ebc38b871902e51ab60908e650b4639ac09180b700564e14736837b0d591ebe3218e7f024239940ee83d50b4639ac02f8089024a048c05b8111005a006c01586f10c3a18549c28e6d078a088c1d987af05920b3417086771cee1eec06285970f0a0a540cc82650b0e39a4828823f1cfa1d0c3978c448f77048c090802d098a12e42618e7d1cf239d483a90308f5f022405b81110f5e43cc3c2876b0332130c25f85871cea41c473b46ad83ba0f5402f808905820ecc9b283c517761e8c89487db22221ab41f045a3824239940448125024602dc8c08377071e0e243788e7103ba254473a80610b460a0c30e8e7f228e50f42618e6d07661eec3b887dd236d1eeea1e8e6d00360084012801101ca03dc07190e71cf2131c6f48e772d8a19dc55245a392a239d48c083891ce205a41c781211cca0494010802500221eec07280f701c639e426384cb1cee168c73f8e7d0e8616243978ce51aad1eee015828d12a239d40908e6523020e2473883771cfe0a5403081dd011202dc01080250056004426187710fba1efc8f08e7923da038c965810d1cce39bc3dd924105c246dc1d882d71cd947b673c81dd016e132c8aa8e7ca3c30ad46f491d985665a8a4a8c1211cca46041c48e7103ba048c092838f0de205a41bb8089016e00b432b9613089e39fc73b84b10992134473c8e7d0b461d0c07b85890e5e25448a946598cae196437851cd87625b6a8c0c125024600ac8c08292a3070abc7345181802205cc895c717224f193c37840b7816e39fa18bd2fd1cd102de893912b060600ac1858e6f016e48fc05fc2b3051902de1858e6f22560c0c01580b705660a2a05bd127062239b433f830b1cde0c5c73891811cea44ac06180bf016e0c0c088802b06ee0d8c1c4838b0de2398c28f81291cca460c32191cd1bd209b49a451cd830248ec0ad8e7320c640cc9fb875b1cf239a422a9646a3070a349828295056239a46f48039030245d28c0ce7f060644ac01591810caa0a4a8c0d1811cee133489383111cda19fc016836325694606893912b08be39fc1858e6f27b21a028b4c3c31cc9449e8958e7f062239b4a1e8317224d451e1b18121071245161e49083078944ae8908e6aa24f0ef47385121862a39fa85dc73b212b1b943405039a07208bc1188f0f1cf540e6017844a9d4f19dc7364e9d862a150c322936c912312e426184bf1cf239d473b809511211fe60be81d50222000c96096cb224d1d260f0805d01ee05f43fc89730eaa1d643bb815b00121d224b9c0f72ba239cc8bb807508aa39d473d93d90caa3c3c22547f983c2017407b80010006056c87b87499cfe12e418b91108627017c111808b01ee0a841bd90d72196399489492ef2d8e39f40f096c11cc50c3618c916884df0a7ca45426d857a46cc362903883a30c440e881e503b239c4733831d08aa03dc1368295284a0acc735426d802247fa0e8c45501ee130c0308311011620ec3aa81d104da191473593051cd200e4b57807684db022c18884c303a2018407b877121aa1dcc3f7845500221d24b6784411cc61504b578e6b1d3a05ca0e8c06101ee1dcc3f784550022190c3a496cf08820a54731854102de05cc015801b06c6049415392bb1cd20be413240f18622560205ec0811cea03e473384cb020e39ecb6185fb0a0646cc3628e691cde0a8c07c8e670d8a39bc07a8e7f0616130c8d98e690d76041c0308063002202f473595e91cda022c171911a817b1b147378e7f061646cc734810701f2399c10f80f500c600449c087a322521e543de93ad066639b4b7592c50be239c40eb820c810302f41ff8407010203c473d4081803e020473784071cee023473c84b31cf65ae407c8e6701ea4abcb6186551cfe39ac35e805f10760a7489040f1895a579205ed573017a195473540bd89a2111c2b48e630ac21504ab9864301f2399c0318011017a39e40e880f70c9a417c73f83151bda41b40788e651ce20a54b0180910782049c873956b216a03349ba40f1aae6190c26884470a8215a473181d501e239c407b85971bda39b484a8e6483a302f4b7040f187024ff4b2440bd89a2111c2b480491cfd01be86a9364809303e47338e6303aa504a008c0111cfa01246f4830d1cea037c065807f1cf6007c8e64011809237a40378e7901ee0c3473a80111cd6074406f80cb096e410c03f8e69003e112432180bd27525a82024c04900de39e407b830d1cea004473580df08ae39ec73985e923ba473c32185410aba39f473f8e631d4e5bf418a906d1bda39c40f88e64809301bc73c8049096639dc25b8e7d061a39d4b398e7a809301bc73c80f704de399c0248e7103ea398c0bf81f91cfa17cc0f892c10022451c735404980de39e407b826d0ff237a41868e7501be) (ReplayFast.packedGroup 6 0x5bb42b842d9805a111cb7882d887eb00b422396ef01ee00b42248643088e146c2a0805f1cc602dc08881e3096e448c04488d51cca39ac093865884df0a7c137800504e10b6602f8e63022200b416c831b063a0c647358e711cda111c22485410c864d841e2c77d26c90b6602f8e63016e04440168021004a004407196d301ca04246f48e6702fa075487880891cca049c094905e8247017c2be41218cb2112205cc4d1099a39f42c48e7680bf39fc05c805f1cde0c7418c831b1ce239b473581210f3e048c321837b26c9048e090879f0172017c737831b1cd60c7473883191cda048c73a837b112d048e05c80e1234d04860908e650172017c737831d1ce20c6473683b3063639ac111844f01c202dc088802d21e61e0c16681990ce219dc2c384871ced017e02f8e6b05b237a415481211cca02e41918e71063e39b41d981230fc61eac8c141238242399405c805f1cd60c8c738831f1cda0ecc16c8de902460aa41e28aa285b3048473280b900be39ac1918e71063e39b41d98123078a033400d91fb0fc61eac73482ad1545017e05c80cd0036017c14a829f0e8d017e3f182d91cfa131402f41738fc619149d496a51cd1017e227805f0242399404480b72222443c3b890d500220fd473a8645270243bc0098377088615040b943f5817203840928123005a417a16cc02d05b212e42618e7907ea39d216cc05f0fc6113c05c81211cca02240928123016e00b43b890d505b239c422781211cca022405c80e1005a475473a864527cd0b6607083211cda088c9c082d91ce9113e05c80e1024239940928123005a0084012801103be074c0ee8e7d1cce39c407c92e7064639fc6f48e6f1cd60b6473a91eb0f5e39e216cc56920ba113a05cc1211cca00b423486ad1cea02e40ef91d51cf902e60128021002211a407182d91cce4b2c73f91971cde12e42df80e5017239c42d18e6b02423994044856b05e90b6673f87bb05b10fd62b4903085b3048473281d30ad6170c73b8e7f0b7e0094010801108d2038c07285a31cd6017c04480b7022200b401580c50ee21e1441983f50b2e1ae4736867105b115ae3568e7508d200b48f443f5824239940e984690d5a39d4016872d23d2168c735805f0242399404480b7004a0084008846901c6039406287850d5a39d42e18e770b7e02e473881250246044401690ef0b2e0ddc73683f5076206642c384870cfe1bc42b58651089d1ab62e18e771cfe16fc0128021002211a407180e5017239c42d18e6b00be04847328089024a02dc088802d0c8a130c44c8e6703a603143b8876f21de493488c8785106639f40cb8377002619c422186b90b6e1cb4b5881988b8739fc2df80250042004423480e301ca02e473885a31cd6017c0908e65011202dc088802b097e1ab439685c31cea191444c8e6703a603143b8876f0b2e1e144198e7d1cda4dbc8e686b89133039407c92cb10bf4574a128de88b8711a401684470d5a1cb473f84bf004a0084008846901c603942d18e6b00be04847328089024602dc2a090751cfa077c2c480c51062170a356ce7f097e0094010801108d2038c07280b91ce2168c735805f024239940448123016e044442f8e750d5a05a483a83f51cfa0ec40ef90e526dd1ab642f8e751cfe12fc22f85bf004a0084008846901c6039405c8e710b4639ac0908e65024a02dc088802d089e190c35694731cf9217e73f85a31cd619142df80250042004423480e301ca02e473885a31cd6048473280b7022212ec3568e7d0ede074c73380f9259645743a28de88edf022487783772d3d1ab602f808903be43bc06283770f0a0fd41d8936e8b7f11a40928123005a16fc82f8e748b7f009400884690b4639ac73f96a71cde5b4c3ed44698b4639ac2df84691cea1ab473f44698b7e0a542d18e6b0ede11a473684b1019e017c0908e65011202dc26884cd1cfa39dc73f81df0b121dcc40090a11d1e1f6e1508de88b7f168c735876f08d239b425880b91ce2048473280110b7e39d426884cd1cfa39dc73f81df0cee46aa2dfc7db1cf2168c735876f08d239b473f82230962048473280b700364e0432287a70b2e1fbc0ef85bf1cfa0ff43ffc4cf1ced1f6e3b784691cda12c42d18e6b0242399405b84c9099639d473f8e7d0c8a077c2cb476f802203dc73c876f1bd203bc73387afa23e39ea3b7c0f71cf203e473380f504db09b473746adad4e39bc15096991bd111a625885a31cd6048473280b708d2077c0e98e7d1cce134426580f91cfe39d473c8de90c8a457444c44698962033c05c8e710b4639ac02f81211cca022405b801b0ee2444486a8833221e39fc23484cd098e39d473c86450b7e004c9c082952d4e39bc356867121ba1aca356c02b077a0b7a2dfc0cf111216fa234c1211cca022405b84b10b4639ac02f80c50f0a39fc888910f019e044400d802b1cee11a416f83b126de39f426884cb1cea39e432291730b7f01fc6f444699cee39fc2588089016e017c3b988012222443c3b888330ce249cc23485891cfa13442658e751cf219141fe86b3087e13742324469896200b400d846908ce0fec24484311ce5065e2ce84868173048473281dd0b4639ac05b81110042009401580111cfe1ab407280f701c639e426484cb098e39d473e8e770c8a1cbc2c480b910be1ffcb0490150ce24e1473640b981ee)) (q (ReplayFast.packedGroup 6 0x17c73183231ce2078418f8e6d011639fc07080cd017e39f40388e6502ca39d405b81110056004489183771cf60a3c10985fd2d46066c73c9231206d057e73f83c5032a02fc73e812302ca39d402f8e63022200ac1f08de908aa118c32184410fd61fbc831875f09ce0a2c1bb818102bd139e0b28e7508aa017c7318295030201e2231c3e11bd2059473a802b08c50f160ca80bf1cfa01c473281651cea017c73180b70056150473d83c502aa39fc1f08de902fa399c2fe83f51cee1d348f0864305190f161e28de907c301c47328129005a006c010802500560ad4145828d0c9e55aa1e2c1651cea017c7318e7b0a82065405f8e7d024601c473280b7022200ac00883e1078a07540f08e671ce217f427385e503460fc2273ce7f017e39f40ca80711cca04a409381651cea00ac39c86f10c9e118e8ec828c87eb133cb3c43e182ca39d422a80bf1cfa01c4732802d002202340008e7700ea133c2cc847f0ebe179c24488110be2139a1e2c05d21e21dcc3b483770fde001c14986431111065605f8e7d024601c473281651cea017c731805d016e04440168021004a00ac0088e792486132c73380e303aa041c6f4817d032a150473d85fb0bce161c2cc8e77011a0ff43b587690ff600ec01c84631ce639a42449224832b02fc73e80711cca059473a805f1cc602dc08890f50fd202342298e771ce6166481941238042009400880e501ee038c2658e78817f00ac1e28e6b02460c8c05f8377051606543f193e8832b01c473285a5024602fc1bb802b078a39ac1918293032a39b40458e7f0c860a2c02f8e6303c6059473a854300ba02dc088802121ea1dcc8f087ef1cf2225473b817f21f6399a0cad359226902fe1e28e6b02460c8c02f8e6303c6059473a854300e239940948127016e044401591c50f021fbc05f9123011602340068e6d1cee110c1e18643287a0a4c33f838b0de102fe01587e3032a02fc7374123878a39ac0158e7102460f843f18e6f0636065405fc643017d0f8673881651cea044402f8e63024647143c087ef21ee0f1473581e30a8601c4732812700ba02dc01591232d8e00347368443063e190c1498e7f072a16e438a872f12990f161fa83e11cde059473a8e7f0c8a0f1402f8e6303c6150c05b8111032a235489143c582ca39d402f8e6302220c6418e8e6d1ce20e041e291c487c30f8473f458982fe43d21f0c7e300be398c0f181651cea150c05b832d8c8a5a9c062417383c64672062d24d2c22110a038ce7f018a39ac02f8e6303b602240b28e75016e1914261832d07c239bc3f1817300e237a41c085891ce10f8619680e102ca39d40628e6b0c8a017c73181db0222004418c831d1cda39c411196f307660e0474e8541112e01c473e8e7b0f3e03dc3c18e7927920662196c1651cea0314735864500be398c196837f03290cb602f8e63018a39ac1bf807182ca39d4261805f1cc6076c05b808900ba1dcc3f7877121aa03147358645022243c487782792d4e004c10f8e6f087e39a403882b6832b059473a805f1cc6044401080250022039407b80e31cf2132c2638e7d20ca39da062c02b032a03143f18e6f063602fa062c32d00be398c062831f06460c6c7368e711cde0df42d140c59cfe022402f8e6303b602dc02e818b032a0cb4062906302ca39d4088802b00220a4c146837706c6478489191c5025639e42a08e7d0a3e39ec26583318bf6179a196c16504331aa473a419582ca39d4015819506460cc410c8e6f07c20a2c1bb86a900be398c0ed8089016e0444878910102fe0cb21f0c2191cde0654191833100be398c0ed808902ca39d402e80b71cfe0ad426182af1bd220ec7348755030258b210cc02b04320acc89d42198112017c73181db016e0654191833100ba059473a83e11cf212d40629063022200441bb92b1238a399c73e8e7b021217f410c43e1832a0c8c15991608663190c0b28e7500be398c0888021004a00ac00880e501ee1f8c0718e791cde132c26382b3227639f473b837720c9065602f818b2b5600ac0ca87e30661065602f818b2b5600ac0ca83319cde0acc89d83630729065602f8e630c8639c473f812300ba059473a84c303b602dc04487710fba0444891854107c239ec2a18e7d106600ac2d18e6d032a0ec416b943d05c219c4b2c86b902ca39d4261805f1cc6076c044805d016e004439683310d7a17b42fd8e78832b059473a805f1cc602240ed8111016e448c73d85431cfa01743b58783247a065473381af2349168e0b28e7500be398c04481db022202dc8918e7b0a8639f402e876b0f0647cc1d981af247a469473343e183b60c7ca628e6d1cf253241f043f580be0dfc731416582ca017c73183f505b1162618e83211cde39b43f1829f0b2d0fd632a83f48afb0a84735456b9ce24b14736446980be398c0108025002211a21fac02d07ea1122234d1f1021a39c48be83811cd5113e01d80f71d3213a473b8489207d0fd60b2837700be398c01580e105260b661bf8e6a82cb0b642688e7d00be398c25881e3099239e407b8111016e133473b808d21e2033c00d807f02c90b6600d83f51cf20b6481a8de885b30b64737802d088e146c2a0844900be398c088844f0aaa39f40f1816320c606043f1864300be398c05b96451cd619640938e7f1cca13146f6444f805a111c28d906700be) (q (ReplayFast.packedGroup 6 0x5ba024c0f91cce0a5c731805d03aa012473c80f701020a5415e82b5057639bc7358e6902fe5ae41bf940d0f4644a486a90630f2a1ef40ad84630666002426c8770810339fc0408e7500924d22040c0491cf212e40428e6f2d7203dc07c8e67052e398c0ea805d02fe020473e85f308c61e5c3c887bf10764acc0458009053a39b4b0f8e6b06ee586a042c105010901261368e7f052e398c07c8e67020e05fc05e8e7d098a46cc73481d500ba018c00887e32d720f1402482b51cd60dfca0691e7225239c4b549110809339fc14b8e6301f2399c083817f21ce007c81896d500910f16b5c87e31cfe0a5c73180f91cce05fc05e8e7d098a075473a90350a86007402593a51ce64ffc1fc8e6b08860ad432190f906ee0a3a14bc3df0a820f1473c91b31cd239fc73d855d271e58748c28e751cde0ad473982971cd5118e3f1820c887f5a7473e43e1a86639d21efc013002205ba1e2cdb31cea004c008943302dd0c5e25a845123790ade0ec8e668427078c0f296e6839f0624077837700b6004c00881cf1cde0c6cb6488911cfd073e1608189064a073c14a821284170ec492041cf9cda39bc0e78e71078a0c5c73781cf1ce20624b7487e300260044109828304fe26cc4e483b31cca06940d7820b0f2e1efc15b43c59ce239b40488e6526265a520e7c30501160624b7483770fc6004c191838907160e0c0e78e6322020f14b5b88ad0506232a1e2c4b106ee00443aa875b0eee1e540ad8161041a1fe42a085f10b5e0f942f68e7c862f0624b7483770fc6004c1d8835f24821f643ee875921fe5adc1c78e62839f0aa40c496e903fa0ddc3f1806b00260e241c583831cc643fc3df82b71cda073cb5b87550eb61ddc3ca90eb1dc64f2c73242b78c864eb418b42139cde0aa44ba41958212399c0c481950566505a0cad3051cd200e40848e67021a39e402d80e5019a5ba4153807305661d6414693091dd639b4b638ecf2dcd01260248e6a82cb185c320416380720c2c3f1942500ee39ac3aa8067225a004418592b9284a39b4af48e6a82bf0dfc445412390ba37a205fc013002202de2a0816e80e30c6c14583891cc606040388e75051a190c0088e7f112248ec07b80b5a2c239e2038c31b0b8101be15990390519017e99392ea804342d4732401382ca39d43548e7f017e39f40378123002601c473281651cea017c731801b004202d473791991cf2058c14a80b71cce10f46f4810521cd02de0b1829500de02fc73e802100e2399405a8e6f233239e4009815f1cd602dc0b28e750c8a009407c92e3021245746f484cf2b120d2c97b829b1cee1aec3f68e6910660bc475386b282c701bc05f8e7d004201c473280b51cde466473c81651cea057c73586450246004c02f8e63016e03140ea8e6701f2217a05ac1651cea057c7358645017e39f403781230026017c73180b700420094b5380c503aa399c07c92431bd247ac73c406f8026057c73581651cea017c73180b7032a01bc73f864520da39c418e83211cde39b4b53880b0f3a39e43d387ef25f24ffc73b90331ce501be070801302be39ac05f8e7d02ca39d402f8e63022202d407b87e31cf239bc234831902c639fc736877f0c8a01ba0cace7f032a01c473280bf1cfa166473b85870026057c73581651cea017c73180b70c8a41b48c48e710cee0c84736419581c2004c05f8e7d00be398c08880b501ee1f8c73c8e6f08d20c640b18e7f1cda1de43fd82128027057c73580bf1cfa059473a80110a8239ec00980f70fc6048c73c8e6f01c217ec23483190bce39fc736864526ca4a1c109401382ca39d402f8e631cf615040af8e6b017e39f40388e65016e0084012801303aa399c07c8de91cfe06549218e7922ba0a84a1241958bfa03340709049033650ea009c05f1cc6057c735837f0a8239fc0ca815f1cd602fc73e80711cca059473a805f1cc6017405b80210c8a0f1488890ef221e44a4b5382791cde004c10f9199087e39a473c8455056d0f160b28e7502be39ac32280bf1cfa01c4732802d00420094008808b011a24b47368e77099e166424380e32a6619fca3a419582be39ac05f8e7d00e239940b28e75005a00440708195011602347368e770b32121c73f85ef0cfe1914a3a892c832b0654737815f1cd6017c731805d016e44448948e7f02ca39d405b86452d4e09da0cac15f1cd6059473a805f1cc6017405b83191cfe39b4322808b219e4d920afc0bf1cfa017c731805d016e00440af80e1063e0c8c18d8e6d1ce239bc73f808b03c21f8c3b9880104260f1473381950a82179c2fe8e7a832b065402f8e6302be0c6c73787e3064639c40f080711cca04a4093912b25fd0f160af8195050202fc73e831f1cda39fc04580b7063639bc3f1805f1cc601741918e7103c21dcc400821310761e443b887dd222243dc0708111003600441e2888f010637a20cac0bf1cfa057c18f8e6d1cfe022c05b831b1cde1f8c02f8e6300ba0c8c73881e10ee62004109883b0f221dc43ee80e1022200440ca8e670b120f160f085410bce17bc2f8872d041a055c1ef421380e239940b28e750b0e166480a8e76832b057c18f8e6d011602dc18d8e6f0fc6017c731805d064639c40f08773100239fc07080bf1cfa01c473281651cea06542a08e7b0bfa0fd48248e770b0e40520cac0f91bd2057c18d8e6f0fc6) (ReplayFast.packedGroup 6 0xe1c73181e1220103e673687e3009237a473482a50f5102fe040831f1cda022c1918e711cfe0c0c03787e3009237a402d84c302c602fc73b8c030802127c81986712b0610c485b80570ee239a43d892b8817f020418f8e6d1cfe01bc3f183250cee02fc14a82af2c4502fe040831f1cda39fc33b816301f201bc3f18325017e588c133c63f0cd5058e040831f1cda0c0c03780491bd239cc01d845302c607463f180491bd20a5415780771cd21d74171963882c701246f48e7308a601bc1548aa681f3020473f84c3063e0c8c738830301a6019c03787e3009237a432186530c9e0a04144828501f239dc0b18e7300760fe422980bf2319058eb288c0281f339fc2618e6d01160c940248de908be19dc34480bf15422ae42298e7301f239a418082e3152d03e63f180491bd2016c00980570c7e4afc133826506b20b8455283d7219102fe02482a91bd10206033806f009237a400880811cf243f473b80f91cea0aa405f40f9810239e403380110992038c0148655241d02fe0408e7900ce01bc008845f017e39f426595e901c639b473f867701f239fc265806f009237a428196d102c6460c47640f99cda1f8c35d911d0d0a39a415788f2817f020473c806f0026004473d8e7f017e084c0f1918e817f0c2c1fe84bb011a1f8c0248de900b6004c00891110ee2443c3ee80bf112a110c73196b307120ddc8aa8e70817f0c2c3f180491bd2016c92587550022190c97e8e692c5a447cb7b408180de0c940248de9010239d405f86431cfe5a8c18586bd01e20aa407bc7e3009237a40b98033000e00ec01c88891ce639a43f6863f044a1efc13282e1065d03c635e84b5009237a422a87e30eaa1d7c3f2881109d902fe0408e7500de0c9497e8e69009237a4152803902e61d743df85b31cfd02d618280f8810301bc0248de90026004432a96d91cfa12dc73f903906160a4c1bb82131cf64a7473b808d22020202037ce6f017e02d4735831b0caa01ba05ac0491bd20a840e88e791cde02fc03480b5009237a400880f71cd20a5c736879d0f3e43cc078826d1cee0254071831d1cfe39c425c831284db03dc73482971cda39bc05a879d0f3e43cc078826d03a239e405f8069009237a4008845f09660c4c738831d01c623c432686891cfe19dc47940f1844609b473780bf01c2133473b8e7f229e03c214bc26d03a239e473780bf00d201246f48011230e0bcc9fb84cd0d7639cc73b803b08ae3a6207bc1d11cf239bc05f80b501ed09b60e88e791cde02fc05a829505720acc7348e6b01ef03dc3aa90e9270639fa07bc0491bd203dc009801122be06040408e7a83a339bc05f8069016a01246f480110d8a132473f91870a0639b418881d11cd6088c1368295057209cc73490e900721d549f182971ccd09b600880bf099207447358069230e39b411186c51cfe02d41a58345063a0b84738826d0f3e1e8c879883101e20b2473b8e6520a6150494e8e7f0c9a594496190c30b0e227473e426d80920be46f441d185660c6c32a935e817f074436280bf1cd60accb0c40bf83a21b1405f8e75009237a41368e77053639cc2298e75017e0744362826d1cee0a6c73983f91cfe036c186429b893e1402136c1d10d8a02fc0248de904da03bc14d8e66861b130c8ab95e1044639a41868e6c8537140c14bc6011cf509b604681d11cfe0c5473a84c30d8a02fc05a80491bd2004c00880db0e8a140c73d96d10c0239f473381d921de03141bb96b283a302fc73a80b5009237a40088e7901ee115425a82971cee45cc887880f063239b4049917d1cd609b435d84e91cfe4b4418a81d127ee0a6c734431985820a5c73b8e75009237a473c8455017e004418c8e6b27b245f434489411cfd0c6605a80491bd245cc3f690d505f30a843ce426d816a01246f480110632461c1a4834b00ca0bc414a8e631cd20dfc13642f386324dc214bc0bf002202548be8e6b1cf239d40248de91cfe0c5415081d1809237a407b919081b701243ed40bf816a39d405f958905c202d405f84b101c201246f49161069639fc73c86bb05e60be47368e69044207443d98e7d0cee1ffa05fc0e101b603540248de900220a5415c82b31cd239ac01c8e7f27061e9c87487ef0eaa05cc73c877b098e39f473b889525f202fc731417388aa5ab205ac0b51cd605cc8398e7482e7190c0b98e7925c240ec94e84ac82e701246f483c5057239a401c8295016a39ac32180f7052e12c426884cd1cfa39dc73f831507f639cc1ff844b1cf615740b98e6287f7134c22b848f1d320fecb56869f0eaa1f842324297809237a41e282b91cd200e405a8e6b052a190c00885e91ce6115cb56875521d2574c738831d052d02060408e62878b02d473586431cfe191473a929d078a39e4970903b09590f161e2831905e60d0a20ed6dd1ccd0f1607b8e7f016a39ac3228e750c864a7473b84bf011a0c540248de91cda088c1998e7307fe17a422595732b1239f417080f10f6239ec9b584ea866719dc26984bf0076115c24783fb083a20343148668852f01a40718029089102d6159831b016a190c15993091cda004473f831b26be0a5c73a80491bd24f6422a81d11cfa133c3438e770cee01246f493051cd20acc1538ab8852f0c6c037426da64600e486c420ba1660a3207cc2e3065d02f610581a4810b431c73f40818aba)))) (q (q (ReplayFast.packedGroup 6 0x4b7c73482a712e901de008801302d9003601080070212399c0868e7907be03940248de9002600443aa800d1cd6065438b8e7b0aba154c73a90b308aa01dc89d96dd052a01e203bc021000e043473c81091cce0f7c73d85591cfa17cc0068e6b0f2203940248de903125ba4106400d8eaa01246f482a10042001c0848e67021a39e41ef80e5009237a473d855d1cea11540c48078800f0f7c1f080070eaa39bc03b8e6b060e0f7c2a08e7b20e615640068e7c800f004c008816d1cde01dc73583df0a820ddc21f8307009237a414f8021098202040ec8e67259645740b9826f000e485c3d340818042039483980c480ef39bc1ef85410042039406380491bd2016c009801102da1c6c1c483871ce20c2415480771cea02043aa96b72d7e062473e8e670982084c965915d238e00040b940819cde1f5c008801302da0e24738830906ee39ec8a58e7d042616f203bc011002605b41c383df0e360084067856524320482037c2af0515003626087e5004203940248de900b611042218455001a4b2c15b883a8043004c00880811cea021401084d11cfa078c73180b902dd00860408e75009237a403b8e6b010a008473181e11ce2004403492c51cda03dc3aa90e92425008605c80211cf202dc0408e7500de01dc7358307009237a414f8013002205d41bb80f70eaa43a41388277000a190cb0991c31cee39cc1fd8e7e81ef02e40108e79010239d40248de900de01dc735829f01e229d205cc085010239d405c8e6303c65bba05cc08107c102160108e79016e020473a806900de01dc7358307009237a414f87e30022021473680b91ce600ec22b80f122de1d54046800b21d239dc13884cd258a0dec73840b9810a39b404980211cf202dc0408e7500d201bc03b8e6b060e01246f487e300b600441ff80b92222023473b84cd258a038c73880f72712414a07bc0811cea023473b84cd0bd102e60428e6d0126008473c80811cea01a403780110172112496280e3088e4e2473840b9a25202dc0408e75009237a403780771cd60a7c3f184cd1cee023405c844b0c86048c17a8e70817301246f4805b00de1f8c05b80771cd60c1c0408e75099a39dc046876b0f060a7c07080851cda004407b8e7101f21cb41f9926906ee0ec41e182711cca003c05c819881f301bc03b8e6b060e1f8c0248de900b602dc0408e75099a39dc04687730fbe0a7c0108e791cfe1af488d82e101c2021473686b51cf619c42a8855b288d03de03780771cd60c1c3f180491bd2016c0408e75099a39dc2688e7d25e21ee40108e791cfe1af49c54085804239e405b806f00ee39ac0248de9053e016c045808481e300ec22b96ac8043020473a84c900d201246f4806f00ee39ac14f87e30022054c07c92c51cda0084321903b1ce600ec07b87fd0eb244a403980f1219503de0408e7509920084321844907ee547407b8e771cfe0044034815301f24b147368677016e004c85084650b0e12248e981631cfa07640ef8e671cca070c0d341638ad217fc752415583aa399a010c0f71cee39fc0408e7509920044034815301f24b14736867700ee39ac11180b700de0c1c0248de9053e004c3ce879f0f4e43cc3fd87df059a1acc1d886bb0a0212242338587032600820a9c0f71cee02340408e75099202dc034806f00ee39ac18380491bd20a7c3f1801102a6165c091856a82a701bc03b8e6b060e1f8c07b8e77011a01246f4805b016e020473a829f0022190c81d951d1ce639ec01d855d218a398c0be911f1ccd048e05b806f00ee39ac18380491bd20a7c3f18013002243bc1bb8381231d03e673884c9002207840f281d71cc639f473391db0ad217fc99885ec81ef020473a929d0c8603dc73880811cea414c05b806f0fc601dc73583070a8241b4a198e6281ef020473a8407099202dc034806f00ee39ac3f18011258a39b4818929d0c86479473d855d2ce6398c0f18e7c816f39ecb7a8e7e8103004c0088081018202da040c013002202041bb918f010201dc16c40f186ee004c0088153231d020607b80f11cf201246f4806f0fc601dc7358307053e41cc73f874508a639cc13b87a70fbe03e4040910d1cee131c601829b0ce24802040c013002215040aa808081f301dc73580f11cf241cc0248de900de0a7c183827721d21d543d387df0fde03dc3f18e7f0e8a114c7398e7b0026004490580731cd2001c1c284431cce15040b78e6303c639f4265904525f61aec39686b681ef004c00880b781ee02dc09184bb098239dc07c8e7c824701bc03b8e6b060e1f8c1968e7e81f303c473c84cb009237a407c84532da2458c27f40f980de01dc7358307009237a414f87e3284a39fa07bc06f00ee39ac024812281e301bc03b8e6b009237a405fd1eb1cfd02060b78e6280ef01bc0248de901020c0c73f80bf1cf203e473a80770c860aa40784077809237a403787e301020c0c73f831f1cda02fc73c80f91cea115403b8e69064a5a8c1338e7300760aa402480f71bd103e605f8e7901020c7c7368e7f0606038403787e3009237a4af586551ce64a7401d84571cee074419940f782e61d743df92b281e30c940248de92d461af407880f680ef00e415282e32c6201da05fc081063e39b404583231ce239fc181806f009237a405f8e750caa2e34907929d081639dc25f867701f20abca0a83772a0a) (q (ReplayFast.packedGroup 6 0x82006c00106ee003473596df000e398c01080491bd239e4965810d1cce222c737400d86ee1aa473a80c1000e398c01080e5009237a40048e692dbe39e4965810d1cce39bc0be962d0eaa1ddc0b085411719002601080cd26f20862002c021019a089414a828d0e32032406380491bd2004c1c192bf055239cc0388e6e8003008406480c7009237a40098001000a39ac004829500160e0c1c582a9054e39bc7348225010201c4739400b852a001c731802101ca03340248de905160a448608e69054a39bc08681090caa39e47338e75004610f2004c0071cc601246f48181000e398c0078155001e00ec3ae87bf0eaa1f940038e6303b6399400080051cd600340048e6f0042004c965806f07060e2c03b8e7500f239a4042800b1cd9021601080e52d7602d203cc0212596033406480c7009237a40098225010239cc18b8643051a5a8c73f40778042001c73181e31cfa076c73296d9041e1962037c021001e00ec3aa912d000e398c0ed8e6500020014735800d001239bc0668011069a39b40368e69055e4302036c221227d003e00080051cd600340038e63004203940248de900b64314001803921e239a41bb806e801b004c04580891cda3994005c22d00bd00160038e6301b60014734821f00161d54874837f04e1002e0028e69009237a401c80db000e398c01080e5030201ca002c0491bd2001c7318181001639bc06d8001000e398c01080491bd2003400281d51cce4b2c01d87550ebe43a4408800f017e39d2007c021000e398c0ea8e672596078c73e81db1cca036c06780c9018e01246f48013041e003c0368e732d76113a036c05707fe00c410e822904e6159c32191c2801f00840038e6303aa399c96581e31cfa01246f48457001e39ca01dc021000e398c0ea8e672596078c73e80e5009237a4ae880791ce6457473a800fa39e39ea002c00b1cde036c0038e630042039406780491bd2016c41d9111218a4ebc3aa9129000a150403c82730876190c0ac400d800e398c01080e5009237a40458089017639b473293c10f49002e0038e63004203940248de90212399c0ea919c8013001c73180210212399c0ea810d1cf2039406780491bd2016c41d90c50eaa000c01d807921ea39cc22a854123ba39d2000c0071cc6008407280cf009237a402d8e7103c20004737810d021239e4733817d001239ac1c0920b001a39a2004c0071cc601246f48021000239bc0848e6702fa002c73880e5217e39a401c800f21da01cc00487e6801f01246f490bf1cd200e40108195000e398c0848e6702fa043473c81e101ca016c14a913b2c3608bc73686532d8e1d644b94001801601246f48001054a0a7c0428e69044a39aa000c02101ca01246f4805b000e398c73881e10002444489490f710761e443aa800b019e01d473980771cd60e047a890ef04de02e405b864300da003c0b993611cea15048e14077801601246f48077007239a4037c225004203340374077800e398c73881e1009237a402d802101ca00048824075809237a401d80768003002c73880071cc6008406480491bd2004c045808d000200247368e7700ea39a411395f11ce6021403b87550eee060491640b9870209c2042c021019a01246f48295053e0a2c7354077804203940248de90026004407880732596107203ace71009237a40038e63030201246f48009000e398c0f0802101ca0df405e400b800e398c73881e10042039406480491bd2004c1bb800b1cd601dc045808d001239b473b822d00ea39ccaf88e69010a39e4965810d1cce39bc0be80bc810b004c0458e6d045a023473b8021019257c473480891cca00241bb80071cc6033c02484d3017239bc0878e7b010a1d543bb93610a82477473a91c51cfa17f41fa40858042033cb5a8084817b056c86d962c8173001c7318021009237a408481951cce0a0c0be82a7115501d603b800900020ddc0038e6303c2008407280491bd202e4737810d021239e4733845702fa4c1c03a40b980ee0224732800906ee001c73181e1004201246f48013002202e49658e6702fa056c889877f035e1f7405e40b986ee001c73180491bd202e43bb818102b502e60248de90eaa0aa4078407786ee001c73181e1004203940248de900b620ec888879121ee01dc05bc0071cc6078401080e5009237a402d8013002239e4965810d1cce39bc8ad923d1cca5b347714077800e398c0f080491bd20ddc03b91011cdd0216af58e748103089495f4077804203940248de900b6001c73181e1222243dc1bb8013002204240ca8e670e3205f48ad87491cca0d7cb6590e0801b003441d911121e21d548948003001e574403a82791ce6115432185e91ce90036010810d1cf2001c73180e5009237a404580091cda056c9fb90631ce61d6cae8400b800e09ac1c84007804201246f480070212399c0c480811cd644840408e6b001a43a403b8377016e0a548658e6d0042001c04283df0e3602e40848e6701ca01246f4805b04e2002c41d941d03a645a205bc0811cd601246f482a1016d02e601096e5000d02de04283c72a9902160408e6b001a43a403b8377219639b4010800701ca01246f492df1cd24484905408180ee0ddc00687d70042001c0848e6707125ba4738808107624adc1ee4081809237a401080070212399c03b83891ce2073c73681950506) (ReplayFast.packedGroup 6 0x589c0a692992cfe198c3ad8c89208e125456b852d1e320c4224ac747079a0f443ad8c8915ae319c55a852d0002206424a82a71cb51d6ea4783ab143a2adca2b95da8eab145c2ec94090e261cfca50874d83e2383a3a4c6e1269d1d1e35483cd0d2a55343318b6a8e8b56742e295ed0c0d1b862ac923325411b2e65a86b996f22d9235bcf53196d041e08382be8d6b248c9cb46a9879a1aa2356d59d0b8a5232354c699196a2d9434c8b788cff049c0d5467b8b62507a33cc7030dfa2fc2334cbef0e1e3022329d263194119466aa8d8887031c141c0447188e25a1a323c0eb2c6d0bb634882ec84330e2410c46458c4258fa2f6c2992ba5170e3968fb28b831c4c43441ef8a1e59520d6c1ef0359129608084a48b7f00a496d45bd86ae54420a5d079029516d638d937e8b6737fcaaa45af8dee3b722d1c3632acd165e34c91788b131c8c33d458791f224ea2bec6fd1ad115ae38d94ba8aa71a3442a455186c25102204c3ff081214f2040c5990101150e02990a289db4814927817089d705140a48055253d05760ed815c89d3014420084a30861139e2cc905089b31b9ca074071a37e01c47ff44d5827e04ec9f644c59396081453244c388364a4225cc6f310e244e442186d1269912dea0f8835106e1ed443f9477269912c6422888528ee18ca247d4e1227111a62fa95090b15119e37f949088cb1fdc80b44638d96536a227c43904d64d0a0e3c5a1038e12aa221c1571e85110620c908a887f1bfc34d9138887b44e438f86d726b51076143823687f71bdc93b43f983225402062c6f701890fde099931487eb07c40d44317862e14da1f9c6f50c1e1a6482a934c87c301440e543df8a26030ca96407180e2401a1ebc10b0a02180a1e2c37302910f0e09b81b887632dac5e883a119890e1e1c38da70d5636aa1c3c6a10d463692043cda91b5e1a7c6d6405b810e016c0738e96870b1c5c2b943838d1a23ba1c0c6130d5619221beca610d26299a1b6c5df0b3e166c0f894d28697038c2ee859f0b36487c37386eb25061d0c1a68688868f1c541c99671072d0cce37a86f719b10cbe23a96650a3e051c02a804d26890cb6307946911464ec2192c8670d7d022e045912e863f0154b4743198a22237448485790b8a5674911965502364b342008c030ade18248d8923328360d7c5c4929c862f180ca678604862715cc08c856c86230d4c1b6420b872a0e5c191820a861b0c8c149430788c220b433c42f986ae55e2090c3d502410bd6393835510e50bce2ec851724e10bc60be8dfa85df1564b1242d9826204d452c42d58186189c843801d02890b362d391668593144423a96650a790ade3468f34855713542da850485371c447574297913e1f3c41486e1076d036e26780da80d301a4ab442919e0a3bf476c8e0d1dea4ecc77c428b834a06ac0f9859a850b39542468e5285033a0c79b4279a432111a13bc01d0056051a139c32323e909c6066943484df01548f1426d92d609b40998137134509b64f581311715099e02891e2845f44549a842238e4e216210fc7110e7d08660fa832307d5084e1ec8c68831f131c23f408d811a063a107c2c70025083643886d70c5d078e21d86472159077eb31919e83a349bc85541a78236069a0e7d2190895070e28f851d205d06fe34e8699165d06662d593010b1906565e88bc910c62f020b9cd551b29058e01793df05b90586388866a82b711d434241598056006c13241558d1a4c820a9c6eb04c210ac3204123884e14f2090c2c1076903c6078870122da323207cc6d30d9e49da07bc3c707e103c637e8ca281b7100424340c5826649da061c02d003e0512060c0c1026604d452040c194f204c45c740bf817e29c40988b86817f04cc09a8a36817b2d2c59c84df163d02ee32a929c817327b44d240b7816e3b5c0c38e16816f05ec0c08e0a816b169c6b740859aea354c6c3408183e653b203cc0791e4606047164079831205fc70d40778dce1bbc1ca4075975a0eb46d540739cbe39843978e4e80e346fc22b8e5880df187430b866480db36dc6dc81be80bf49ccb1a86808093019c040403b9c323ba2019c50f2cb9008e34e94ca80431a7404c82ee80271a2c5cf40118d3e1afa007c5830a710036018862505aa11d4343400b894e00262568007820202aa002c6ed0dca0e4a001c9a913a20f644d94001800a0ddc0058e6b0002000cb718e6d0566586a001c0030001001600080030002464c0068e71001639ac00280071cc601246f480091cce05f401080e5002608b402f8e6522ea00cc01c8e6905560bc4131400da56e0002005d121000100160248de90afa000400292b71ce1001600080c3009237a400580052c2d002600080210212000eb5c8e6e80030084000800900065b7c9654009801e39bc0248de9053e00247354003800201240068e771cce1aa473a80071cc637a40088e6b00061d543bb90e920a64a742a086432dae223a006c4bf1cfd000e73380111cd6001c73180491bd205f40078021021e39bc00680010d5239d4072807300ea000c739903b27d6190c2a0964520c6223a008c0010d5239d401080cd068e001c73180491bd205f40078e6f001a008407280cd002258b43aa875d225a1efc0118e6d1c1201b47384023801a00043548e750caa03ea004c00f1cde00040248de9001236d2007c0012dca))) (q (ReplayFast.packedGroup 6 0x42c0f481eb05c20f34022849101d212f482581490e5a000c1bb811320223c540da8ec7015a0bdc80686811fa219dc05c4113808a15041e8872f1e2e3d1c0da81132cee3b243bc80ad05ee1e0c8078fd307664dba25ecf6f1ec61cbc7b840e98c0a042c0f4814901d23c740bd8ee681d3181408581eb029212f40c880e916c112f628184bd1e09140e098813316a912f678a872f1e2d1276101804507a20f2424e86030c0a042c0fe81e903d6596c4e883a121c5127624e8491040601141e883cd079217442e781a9097a182c281856f13a204c465181911dce0524287853703de46140a281192c5d15be2818203097a0f2402283d10ba206a42e784911eaa064465145038792173c61044cd897e3e4a25ec0450792173c1e885d1093a124410183cd0422040c25e8c20896712cc3b044bd8ba2173c0fe81a9194627440c8813121c6387c77381ef20de060478e449d879a12742e78b6e893b080c1e883cd0c0a042c0f5965b16dd12461e883cd0941042e08582110c090e86287903d0a6d080e2bc804507a20f341e482e1040612842bc84910742520c09b9257075a1c4c2e7873f138626cc1ea890506a60644af98812892345b45b743a18af232846448ad71992411c48287130b9e1cfc0c8881307aa5a32101c3cd07a212841e482e101d22d845ae8b6d1336515c48540e989421c84a2880e91942322456b9047126a273c0c8850b1216425c93b8813103a07fc101908f0f9a1e3c3e585910b1a577c92f8311097a0f6c24893aa81d3128439094510dfa0eb44e188b9137e26cc0c8850b026e14a493b8813103a408484787cd0f1e1f2c2c8858d0b26577c855925f062216ec1ed8491007e03a43b042cb87a2042ca268604808b0f441e480452b3a48cc2e28517079a0e7caa6871b250a4d3c18f8283093902ee2bc86ad12110116022871b2b8d0116022967f079a495a022c517017616741e88045079a0b2c39085a5195629a45b686f910b220d485889ce817701142668b01079259fc61084cd0de60f241e880bb0bb6383c919818b2cfe01141e68727111a1f345b795df07aa0e841ca8bd4899b59fc66483c907a202ec2ed8e0f2466062c02283cd05c2411c3908b6d0df222343e688752bbe2f4c1ea8394813b03a404e40bb8a2e571c1e883c92466166c2bb8407099a48cc05d905f093b1d341c842cb808a2c0212fd1d110e9053675188350dee105426d94b10bf206dc24e41279c1e42240d240a7a9b21cda03ac673059501161e6954d079a0534892856f0b8a0f4410a83cd024e05241e495c72cfe1d6c35a85db0e36145cadb8471008a197c2a8875d0d52029c12f857300ea10ccaac8031095a4f8483a40758cbe0f441e683c90036589c9e3807484bf197c1e883cd079248cc03ace910cc2097ca1c8074814f571c02285170aa2197c1e883c908e215bc2e283cd2cfe1d6c35a85d7024e56dc05180a70cc2140c21995592b3600c425390612b6501161e883c908e215bc2e283cd2b8e1d6c2eb81270e36145c22485732466467c10a81492986011474884a18ed228c2022c04509424a64038476992ca0eb4534475d8a2e187493e8e0f26a91d6e093856f0b8a16123aac64102ca103a2b7d5c70a2e0f441e492a12466166c942856f01760e4232cc65907351aa6349868b196115beae383d107924a84919967f0e36521c0f883231c1e0e5a2adc137137d150e3318cb489d713ac527813512c513ae09b81311369131628b856f0b350ec628b85d928121c4c9198570863f19641cb425f863e28343468a14824f097c09383b0863f1a4c3458a0a824f0f341cf83d10792145c1e6871b2a9a13ac370831f0b361684b1385d90bb6049caa7855b08db193c1cb431f87920f441e6847108da1d6c27586e10af21c6c28b95b708ea1d743768755063e0d8ca5f812300610c7e1e483d10a2e1c6c37084750eba1bb43aa846d08e256dc18f8017098a1aa40188543014e12bc3af8391057e558c19e85028ebf0acca1e83008ebb1bc41cb864f29791aa638d811d2a9e0e5c327908689d7145c94a86a909d6077c08e90608eb71c6c28b855106c242cc22483970dc21aa23a3d6212c4d1aa694a85170e3615cc08c84ea84bf097c21283b1879a0534892425f8a2e0f441e6929f0a7a097c37285570761097e1e483d10a2e14f494f86e104be18549a785d90bb61aa212fc3d1079a097cb2046a987921bb430a95c70ab70e5c1ca953f041513169dd8045095d0e762628ca6829b0f241e686a9029a59fc28b95b7073a14f4a31842b0c720e7ca5f959a873b0f241e683d10d52053424485172b6e077c1ce86e10a6a005c061855b073e145c94294f50c2e097cacd455b8a2e56dc2aa94ad0ab659342a181648763097cb268144873b145c1e483d103be0f34354814d2cfe1a54adb85370d5a10ac31c84230ade1ad4acd83b10cc60e722b7c517254248cc2b7449581f6560a0a6c695029a321c0a68695198a05343a386a90d2a1a3c1e883c91566095c65f86170eaa19042098a672bb6206ca2a8cc6829b1d1c354868f07a20f341e4814d092a1d74331875f0c761d541d58aa7082a1d6a3afc16528911d761e68663291d125664482e1208e05343a386a90d1e0f441e68ad718ce29a466084152bb6059440e82390f960c420a6c7470d52122428b83d1079a0f24170841320f2) (q (ReplayFast.packedGroup 6 0x190c03a8727023a0eac3799257031a0f54aef87d10fa61f543e2887f0fe61e34417872b06221c7c85581bd0c5a0914369809d0b1a1d942f9875927c611720c6c7170e7901d637e85ab05564d1c580889b217241f443e868d07b61acc3e187cf10b60c4492a90f3047601d2097c12f292a03b2097c0ed0cbe2de2090c0ed002a5262084c7d1102e241207ac3cd298503be1e480ed075a26ca076c0ed079a00540748045079203d41cf8b5316c62d8438d8205032242ac3c587870f1e21fc3e6883d21624a5c07740f5879a266a077c5a516de1cfc1ea90050e3d03b61e683d1146103a61e883cd01d228c40768185079a03a44cd40ed81d20f340228b61002a2d8c07a819101da2d74285819916de23f409780ef0e4e1bcc5ac818d215a1c7c5b386d502122dac9ac93310b8219740dd85e307ce038c27c812082131c9c1e684e1258e17e4345883516d21f3c08441bba6b24cc42e086c70bc60f9c19f418d90fa22143c48829107206ec92895510bf2025c22f952316b504be07483cd11fd03be07783cd01d22d42076c3cd073e0f241e683d1008a005409680e901da143c29e812f083e063438d867f035251bc06f81f32a8e07c432c8448831b143c29e88b1082606345b4813116c9063628781230a7a107c47c955902ba02249ab415daab200c4312935682631bcc4fd412f825a0f2402283d1079a005407a80e901da1c9c090cb652986449408ec6990971045e00c964281db0854458850f0a7a518c700842b073e045cb4088d681d303bc096804507a20f341e480e901da143c29e9463085604744938117148a04c44d4411d91b204c445e41178a1e55649ab92bb24ca02240d480df03e6044e224954681db044c1e880e901ea0d4c39386f3008a04dc52e850b0756287432f825714c61bfc856887d102a21cc9e6860d28d903a602283d101d2148c09b88db14ba142c09b836b14aa202420c8819103612c2074c3d1022603a44e3813114c103a61e883cd01d203b4088c36b2c0103a61e88015008a03a408b813114be297453583ab2966044208bc015008a27144e189d10756044419e897481d30f4409686f30a1e14f42098015008a04744fd811725020f2438980e9263a1cec37686230c4a16942f18559035204ac1d689c5117612dc01881231379047652a81311375045e4e5813114c9044e1e882d9137d04462d5850509a61b1a084d3730242594207ac3c907a20f345268b53026226ca077c3772b8d03b65338b6b02622732074d45f20661a02073d47f16c103962e88a20817f0fc418e86c6817313241f7408d9d42238a044c6ed0dd605a4095407787a244c2030d5732741017603b832309b1010e0699559008500d6526803514d5010e38d90d3144d00d61ec8a44802f039c99440158be201142a083d1079a0f241708203093a1cb400a81ef121248340a28017018600ac01281110232046c0218f1d006a46140448e1f1eaa05f4077888f03aa1e4a01ac05d241a07bc301860b1eda17442e68271268249241f892e301ca040c74d8f631ebe387c18481e1006a044c7b59377091203b47b84043802a24241e883cd03de051408e8119002e080c24e872d0922011417080610112010c28789190c9a0e12021c6030b9a24240f78145023248342f48042811340dc1d04061921207bc0a281190222009490685410c0a182c2e89033230a129403085672076550c30a918b091213bc18180891e423e347158ea900ba076c2669334811302240d981d31d123b0c7648dfb05e212fc07790f480c324240f781450232010e8d09690802b12743968491040601141e883cd07920b840a480150ba217340d480b900ca15a40468ee71e1a022403080bf0c163a4477a80ad05ee0bfc17e84a503a63c4477d8ef71dfa3c2c25d83fd060a088402180f5031a450a05fc06107920f440d48ee700ca0b8413885ff0422413c92483f11e2603940848e0d1e9a000425a8efd006a077418481130ec20574788408d87920f440d483cd052202fc0c88f69011a07f4165408d80c20f241e683d1052202fc0c888b3035205243058e91015a0bdc17f82fd0202038c1818f551ed63d7c7ae8f5b01ea010411080e903fe04bc04640e98ab6266a05fc0bf13ce04dc4cf40b9879201141e880150ba206a41e68149093a1cb424882030a8202e41f6956307e249a418e837704220c0c3058e91015a1a1408b829101d206440d880bf13fe3de47c986771f19045e77a8ee71db23bf478b8f110112074c08b80f5097e448a05cc3c9008a0f4400a85d1035217341e68149093a1cb4248820305c202e430581fd0422039408180fd02123d340f482cb85220b2c098855a85972d844cd909716b90a4628184eb133107a67738ed91dfa3c4c706800103ba0174184803502263c440ae80ed1e2d0576244849326ee3c2a089c48d096502e61e4804507a206a41e681490a8240dc748808f015a0bdc17e81010172038c181868502263b9c7828f171e22595c77d411381d206c47c28f8d1ef23e4c1d986770a0626da074cf551e3a3dac7af8f7102ee4f1205cc14900c6019c4538290802b0f341e88149093a124410180450a820f2417082cb0c06181408581e903d603a425e808901723ccc7a6805d022e057405682f705fe12948318ff11f923ea47f38221002902e61e48203093a0b2c30183d10c0a) (ReplayFast.packedGroup 6 0xed233ac33318ca19cc275850b24ee04445ac467389d60d5c28592772c0204b411c83748c9b193463346598e2a142c1a98b7b09d61cec1e785a507f229ba326c4eb24b517fe55383af137517de28584eb0bee216443e85ff18ce1c0c38f45ff97b248fc22f94ef097917de28584eb0c1e17dc1aa870d205117de27583bf17b50fbe19095e707de58ca281c6850a061a0a247c48f18a9175e1aa870310c1123e2eb8ce119ae338c34c8ccb09d6123a2f9c461076d175e62b8c5f08361a645a445bb813206f21f7c6e707521cea169c41f001b109c00641a180c649f40d0927108ea592c83f83ef05a61a122d6c42b14e614f22d4c0b32676013c0b2459399ba54c4674458f80c60c74afb80308ae71b942b444eb89d6068e1e394c2801b018c218927d034600322b8c6f10adf018c8d745698b921cea2b3c41b18ad156e031824f2a4e188c191452388f60d2a281c6232bf913ae3938c0a899b055c6e044c98b921812261c5d90ae112fe62e85c918d112f6392902c8973107c29b44b78e3e4b3c1ed44b5823205ba259d56502dd0a161428df48963051429c449d8c2641da0f0c1e11e4a3c9a248c6cf0db24c5222ec50907f511662d383f8886f142c06243bd8dde14f206cc6990985035e3078f4a80cb10ec72c81811e7d018e0318927126d018e032806311d2035c48683a5126d035eaeb866c80cf0a74719406380c60dcc03340c982fe3892033c8bb01ae0324701939480c7019406c80c900ce018c15f83cd0691019649b843700ca24dc9c9892680cb24dc032892b0e3224341d2866111d1019649b86e500ce019422c8715072224f4a5f83d510de1aac49783bd0d05116649b8437921a0e9c45d40118d160042152c2a51c7d10362068c2309be3092206c4db09c2309a1fec72520ad0fbe27884f91be50f6e34a932c878704cc95343c187d2596a1dbd351086e54ea0ffcb9303fe2e621d9cb59154e0eac63342ad855a4f6a1d4c595099e55fa07bc0d101ed0e8637a86f71a7d0e1e3808678870b407429e4351aa0a56b219fc50d18fd0c8e378831d8a3e14740184115979632d41d28aae81d7287452283a514d100f6075803d02290c3e20692bc85033a0c1408e8509263d0203ec11900fa05ba184c2a727c507b630581ed0c050c1e299904c860b037c23f42ff8cbe185ca3d42f7998a0bc64e683ad16d50b6627d86c685971c843938c52855710ec6f742918b062b9a124c27b057d09160c0817b1c09090676881871c2108ee81390cd072508d628f812a840f07c41e08e0e8407333c67c84191a2507fe5d085b7172907f66ac8d8c83d30d4493141e186fe3e62030c0612095077603180472cd9076e1c4830c83ab188c23e8688827303044b78137134d045608a81b50271074e707867f01ae11c4aae4087870e021a0ddc41b2982536a0dcc4ab27ae129a0ccc1991a321a7459f41998d361a6458f4167a9522cfc3488d9c821314340c8830681df41ecaf1845881d3183c9a6408b8e2a172439f4075acba1bac93d40458c4a08da00ac075002a32ac0228075194201d40848cc50116198c03a954b01dd022e03a8109198a022c644850f07a229a41709047032224d449c801501de32d40cc80e90a7a04b410a89cf040a0ea40dc8ab50f161e1c3c7833d0f8a1f3441e83112bbe49542fb85f90c5a0c3c2d695f51ef503a603a8cb501d2022c64481990d3231e43468cc10212331428783d114d20b848238191126e24ec02280ef084e107c335833d0d8e134c27884f9207640cc3428681058208d416786e524aa00c407187d302ce20e4a788576833301d40848cc507a2022c53482e1208e0644644872501d201d465d860f0a1e03bc170904706a61be4449887710e242743c6884517020b0431782390482104c55a853d067a04b418080970379042603a82e1208e0f4453480ef0df2042465a869318ce1384af789ce82130f4403a80e9011629a417090470322322465d872501de1be463384e10212427499282c10d3e560c66041098d761a2c34a8cc118f2185ca3c927a811703bc03a83d1079a0b840459047032229a2045c50b0a461be48238a69126a2b5c084890501da577c92a8813103a0c3c847878f0f96163492883c3062216a42d68675040e0884045418d840a425a097c7250e4e2d5a090c6f50d26088a07ac6f513f503be1e6807516d903a603a83cd01d22db2076c50b0e4e49da074c07505c2411c07480451942064400a8cab01de332407a80ed1982594491f82c108be4954849858e81eb0b8482387270df24274449888d058220bc7a7858f0cee594466040ef80ea0b8482380e9008a32840c883530e4e1be438b80ef111a1f341db83d50e7903be39e83d52bbe1f4c0768cc10e7648fc2d2845f24b103b6346868b196a197466240e980ea0f44534409d85ee0bfc32092990d0d01d61e883cd0942011407680ef075a01d40c889c280eb03b402283ad138603b407480ef01ea0eb41d586f305c201d4090809d10fa04ba04ec3530f121f0c3e78223215606f418883b724aa00fc110830f04921eb43cd868f0eca0272090c3530e4e1bcc08e8121062208ec122818d10fa1e243e78223215606f41db92550d1a02741878766831b0eb4097d0ad139104863e087cb0f9a221c1db9347215a0f549178cbc80eb03a407680ef024203d41e682e1025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc06e81f50ffd20a63918ad0904f122c303481da9062d72072c50f0af20392408c6172a9d203601d89f31019203e099899c901b3b1c72f8f4520463dba405cec71ede06cc7c84807a6121a0a3d5d58f0f5520060b4820a8fff186c14680048ffb1c6cad847fb875a27223fcd513214d1fde33a861905f1018630c80608fe713e427880e28fdf421caa147958e2a0fa43ca47edab5e27223f5c68f08c22dfa3f4d0872a9d1f9e3e781b88fcb00bc00f82648fc7563c1c847e197560eb450947ad8e4e1eb23efc50f0aed07f60fe8d728fbb4fcc26787d68fb7579c34247d9a51e58a49f947d78a2259923e9c5230de11f460b581fa83ff27cc1d681fe8f9f032ca8a47cd8a221bc23e5c19112411f261f380e28f8b0564290459f8a3a147c24095ed0b3d16fe00f85be8f63050c3d844d58dd6135429c433786be507419b914484cf129c13384aa8caf1bac32b85768f7f07bc3df47c3aca614e23dfc43124191eee22f92628a9b046c0d54151887205442a647b98d3652ba3d9c7272b9d1ec609e80308f5f142406245658aca1bc23d6c723187d1eae08c8e908f53168cabd45d78a321e2a2a3c52309710a5e1ec88650b56064414b45038d362d1218bc50f062d13462bc920c862f24242bc8316897f11f4340425f8322097a249c6931601084e5df82131815068e16381a288d308cc16e406d813201b21ddd35909264cc21dcc5e70e7506be0c8850d0bad068e230850d03220eec2c8416189a209e204bc0971375049e2c1929482231e141ba409798ce530c3798503012e13ac62f83cd15ea317434d95cf040a11a49354097a9860f340d18c6718be140c0d7811122da17c43d4872d15ea0e9c5df871518b2302c0b08701012e144425f960726b2049c39f409798c60b1c38a8eaf035e316c0c8850d0bae0ee462a882109ea240c04b87ab0b4a151c0bf88268f571c5439f942d07d246b21dcc7cf27860f541dc45d7905a3d5a281c5d72985058636a816107df1cf439d83ef0a05193630e923f0e2219323d4d4c31376319462f8693123e04442758c672c0244e41d382390e0219945df927f18b20d5c3d3c143027a1e96287878a8f4749fc12c824f0f3b148c29c47978e221e3c3784737ab1a319a2f0c12b024600c2249c1f91b060faa19dc5d90e6d0cd619a833b01c507ae3a081eb2439122e06780df04210a162f080e285030a040c082851bf2122c2498df68f2b175439f479387ce4cc21c2c0ff0161044608894c280c7018c1c2432380c60c8a18ec06306390d46031835082bb018c0ae404380c6010a26ac06309a91e4603188068387018c0e1478f80c64fb23c5c0632a5d1e1e03190fc8f0b018c95f478380c657c23c0c063144d1dfe031930a8efb018cab5477b80c649923bcc06320491dde0318eb08b7b018c2de477380c655f217cc06305f11dc603195448edf018caae44ef80c613ba3b5c0632ab11da603195268b7f018c2df476780c64b8a3b2c06324911d8603192528e93018c921472f80c647c233ac063205d038e03180e28063018c018452380c640721dac2b90d8d0db61f292068697188ca854337ab1e0e52088c3c70221049e0f881a50a3e049a167c5c92c0e3ce42cf4111876a19d43a483b502221cbc33a82cf18be319c631868d0ec10b3e031931d08ea056c291875d06da0b3c19b9099069519d61da872f07a21d7462f967f18ce19d43b0cc5909d654e23aec47502b64a2caf386e50d111cbe3978c568eb71c542b4472f876a317cb3f872f0eb61a6462a475b89d6546c988452380c6038406780df0a451d6634d8d228e9b1d0439d86e70dca1c542ce834d0d051d262ec93590e6f1c4c3a483b08e5f106c62a46d58b9215a42b987410dce1c54341834d2c0d04460888c6686670b1ca21411198ca317c34983b5066613ac36a85d9022254e466a41118bb21a4c2759601227208e436987030e0249dc5eb812d022249fc5ba46d598be1b5437d873a8dab1a4c27591388b8f17242b483d70dce171a35ac41b01b21b443698cf1279d1ace11c86a9825a49fa32cc6e90dda142e1ad873d210a1a0a247c61312850ed61da8c5688d321f42d28658876b316c24786a9076a0ccc28584eb18be319c57a8c5d0d362d2444688711126104c847887f107242b423494ef18c11aa61da8c0b091e0f341e88c5b002a2d6462e8a5518b204dc0c8882b08be424216fc2df0d130c8439e4659a6b242b463043b5876a123c199865902c2317c62d867509d6142c27a93110826129c22f84bd0b4a28ec8b68580839713d451d860b08d603f40e581b9003e414233ac69b0d1a2c3a0b0c0631d9613d49ef916d0d8e19d42ea85d3088e201c33581610cf31874add46758c0e1d0439d87152591196624783b509ea302c19983cd18be0f4433a8c630d1a196462d467589ea1b1c19e866b0c3a517a32cc50b0cb229540c88137120a204c40e908f0f1e163485586738b4a498232cc50b09d62dec5198ea307f221f42d290ad26b22dda326d0532b75175e1e78a54876b315c62d8c6718160ccc1da8c5f0a1613ac6328c630d26184443885d7177e19345ac83530f92218457a8701002a3162326c6930ce517de92e953a876b316c62f83b50d2631921dac50b0666317c60584eb0bee1c5439587d50c9a19d4675861d247e1a0c22f82c1097a16943a183d50cb2) (ReplayFast.packedGroup 6 0x16142b648fd99ee137c69a489588461dba2ddca6115fe16ec63842f5874a568209cc139179e04e417a942f00d21c8c5718bcd077f1a441df4139827223f23f7cd4319f603a466d43798fde051a09cc3790e0604e43919139069b1a443458b0485eb005417a41398cc60d32060c139018227ba3a5c68f18ed0f0e4c283ad15a50d36a1783cd0e461c0c1c19138850b178c14242f585ea2f3c47e82f593ee0d3438f887d102a27dca17806905ea2f0c4d48bc507860f3c49e42f58de622541d38613137e270428482f512810f6e34f83da869b24b444b871f10fa1bcc1a6837915c62f3c391869110b10de61e6942e869b50bc39b88970e3e21ec40f8883109e1bcc1d388951396270430987230876078c32586ab06f20dfc4e8874b0a9614342d289c30e824fcc931949b069a414c1e68f2b130a0b1c4a0c3c7136524f64538964905749ec70e882b276d2436a228ca490db1bbc48640618c2a018232bc6e50cad19a63808668862f1a2c43642078dd2081a072c0e5062d24de349917a880713d4257430788060c1a184c03906110e8637983a09267144ca9643f98e4e0fe2364c723222d083637a820c83a31c9c0e842cd8e4a0b322dac02d0b6903e636480f884c7089c13145bd8dd616f20aac72302a9077e28b81de925f1a6499b4315862a509224ec70b093924b6034942e925729141028bc8925301346cd4927990a4a9c64949238dfa1c0c603869317f51d7e02680470ebe0afa48fc7170dda247c3b747dd8fae120406f814f0fb901a61e68068840f1bbc10396069243015421a490f8832105c4ed47d981be1f623e9c7110fa501a632f806891571bc48bb85332b8121a637785150a261da41ba478b8d6e1a6c574461f88322f721cec50f121207bc09e878a84df552464540698cc2243c1ab871905060e4c1cb81f500d2126c137816f0f520f1c08c860d10d249fc11c86f3227221dc38088450c623582137c90f073a243c1ab871905060e4c034849b07ca21a413789a1227109be487826f121e0d5c38c828307260e5c0fa8069093659ac310861f02de0f1c012801b023221a4031927f082608e489c90570e02358230fc71906ae0a0c1cb966b0c3e05a41ce89331155243e034888a8fa71e3c3e941318c3e542a07bc0d301ed01a603481310936243a48fc4450cb5243e580890e873b0f1c1ab871905060e4c1cb81f52282558c1f8839d01a623fa487c3c706ae1c641418393072e07d48a0956307e2034c1ce823911fe12cc3068cb71932598431848ff86ae1c64141839702d253443b4439da4fe441c15f406980d204c41e3849b070e313c89c4069873a1cdc098849b0de601a41e388fe80d31c5c84f85790a1e24240f78537027a0c4c18c8ba3078e01a406380d1261a084403f803b11a222a445a88b704be2312034c0690f1523fe6278b0122721b4c3818add17d63a045fd439d82621cdc24d839c91e741c406d8576873b0f1c58086f3189e44e43818bbd13622fd427095ef079e292a098c711026223cc1ce835705060e4c1f2839709360d1cac78119024a49fcb038239187223fa1cec8f302620a0c24d83570e220e5c1a38583079e04641ce927f047223fe89c96010e02323a479d16d026223cc137c3cf2cfe0d5c388828307260f942c2809729a21704137926d120d09be1ab839702d21da493f826f028e01349fc8d9b09fa470403848f385060d5ca688711072e05a41c983e711560064063834900fe0afc11c9601125122ae3b488fe82630f1c098439d842a1c8c1ce8dca897b1bbca96890c826304c424d883711f104c61e381310936025c1e784bc89db111445544bd8de620dc438913910861c0c4798bc326a62f3a098c3c7012e126c1e7883702622e5c5e74131906e04c489c8703121d04c641b850f0e221bcc89c86d30e062f2c098811d2a2e104c11c88ff0dda0d745e0890d088a569c238865b08be13b43ef85a5097a2f1a276c21909d924361ad87b102461dba47fc50f12324fbc1ba861f0f6123f61d389ca818b1bcc42c887d268e44e4369870313622fac0628a4a91f327dc89c433f867e31f2479c7030da62f944d680c5149123c628987b091df24146a84609874e27820e0c1c10c1123b62898674912314f4130889091d305c4b0285150a71236e016848091af1c8c22e48d5826e4a9a414c7211051232e48292a71aad07f6a3e81fc9183178c8dd48bb9db63a346f88f4891731b4c38186ff17ce2f844608bf6912f1bfc44b48b3912a2f32458c27d270d16be20d85ae91571bbc1ae856c914f0e9c52248a3a6ba26aa1c1c383173632c244ed05525a522663938723188d225e380870317d921be04c886e912b0e9c4e4489184aa148a3ddc5a50f75223e4478b0b0d1e2c3a447c6910d3a3342445c88b17a1081e2e4820691170e9c4e64889aa66181a103c2070e7d0c5e2e88316910f16940f448758a46003a439c861179521be099800090d31c9c3918c4a90cf219c67686911621219e3458697161d219636c852683470d540d14863863a067c2d04861874e271a42fc0cd2aad217620a8d16844b0894146485b83ee179a42ac7270e462bba41ed543028d20ee0928394906f1c9c3918c1a9067146c3fe483187ce4dca417c5230a6d1de69aa861b0ef120b628a825184ba0944018482b8c32186c3d847ff8dca1bb4375820b0232)) (q (ReplayFast.packedGroup 6 0x231e79981811c9d22d67fa8e4f08aa3fb21fec139035d0c961f685ef1dca0ff405bc245016e0c9470845ef987a23e22f5c5eb0c0e541c4d545ebaa3a2aca14bc5ef0c0d01e698680d501a208542f58297154a01e449f8917122a247214bc8b5118e234445b88a9052e2312573cae70fad13b637484ec96c30fb410a8ee516bb393c0c48f8496af26544dc89af142e37648354b55827226e44d783550272000c4ca89b9141e285c37a91de936b14d4257812d07da05c42ae8737136a060a5a8c8a716a211449798eb496a33e040bf8f2e969b3cc40bf8f82968b04e44e749b5842a2ba4aa989b4967b03341494b3987da08541098aa5137506ce0d98e4e954b2a940c4817f1c212a9678f81811c450d661ac876f02c62a9259bc6f5294d1f6e224929d01c21f6a4d6d31912c9218650788611359017e3bb805e93530dec4d44b35805a2a5a599c3ed0b0600ec0018b10965f0374065834896573a4c4b248a7914e29a258ece4f08a63fb2588c5e513e63fe2587c3491b3d2c2e06e80df0bb60d242bb8a0508912bc606e8a9e95df409c15f4aedaada2f52500d3a325b236920d7ca1712e227e450089b9141e27940d7899495bb2e941fd4ab98c6e4aa420d8d1c9567540c2084aa788fa1f5a515c7250e4e30ea506c6970d26263c5768b23165e2cd40c68a2a919323245064a2d932628b45788b27166e06345994aa58dda11cc3b74aa38e4a1c9c61b4aa19b56545c6d04a9f85ae1a0a084ca7b1a6230c467f81091a592a5e23e96268d0f5a4c1a8447388e61a1a544c6f50dee34f2540d31b0b3902d605a8a1894e711ec91b4437950a28446a284371af926d654689b500da34a24cbc41b1a9926360628b010e4e31124c1c9830d2e1a543498b189307260c59e869d1a2d260e34c869b1639097e12f8da28ca32a2c6a68d8518a228640c68d908b4f1a5c34d8da082e735540b986510b4e35c2090cb4d168204845794981969636ac6288c051a9a4cbc6d7495d930225744c1898d13160a5c4cb4a0d8d2e1a6c50647098d86314460287091b5d232634b869b1502362c6208d3d031a35e2461c8c311923a04466485d90ba34f252fcd35082a343a3dfc57909a245dc3df49ef89a204f4b48917726f503264f780c889534ce40bc40fd81fa12a212fca831af6310c12f8bf8940b195415f49ff93fe300245dd0df0aed0a866f582a11175136e6888d2709b63642334ca051d89132e265850088af14d4ae541b39fea115c7f341838306297c22984571fd5060e7f28e4908aa3f820bbc1770cd105e630e8a7882ef05e4713817714e500066f78deb08a63a54000818303663b8253ccfc30bae00c253ad29d24e505f69bb868082f305e40be818294e7381c70541839dde114c778417d830605f476984531da929c630e8918888713f422149db93b62d1a537ce451fbe11547ee4a6b8c2a1ffa221c9d919be2f6c26f844294cf0b6c11b44df99e6334c26f8ce68cef403480886771fa1254612a863f12a1275e06781b893ab186c32049d393ae274c26f89d494bf392c2288e4c87fb28041fe8a0e940b115476049df94be281426e89de9417414c93949ff987236b46ce8a89189a299c6c049fb93fe27ec1518a0a8cd3384c3348a6a93f727ec72140c99c4e03240bf8a6ba76a3852069c0d30449299e37a825e941727fc5054a5f89b613844f1477582ca1ddc3ba4a5d9a22349c6a694a51b2129669fa82a48c3f187c5ef42a58d061a1404a856e853f0a949cc8e39053e3e92152cfb7054a3e7252ac0551079293e71c8fb108aa3eba525c05508650a76525829d05423912525ce3f05523eda50eca1d1c7d0dee525837f06f63cca525cf291f7528de6a584151a4915161d08737146e224c6b58d4b1b1e15146d64a41912e44e251bcadd227128ce6a58b9d29ee52c2518c02d003e051a513d07b165528862968d48943b3ef42298fbe888f111c03849db9652276c59f4a1585520a9c1508f96941738dc71d86771c6103b637b80ec93ff0a9c1508f9f1f2a19dc7cd49fb9c8e19dc72049f7889a01c24f7c1810cd2384a064c0c91c2519a622b84531e790c960c381812c5502d64fc8a1b0cd21a841924085816a02124f6c6ed082127ae696815717d1279ea4d96250e7d1b2616386c893c330b41638b2293b71064a609352936f29ec4f88d37040a372499f49b5943636541028a8c8e1f0b1c59440859ab6364c2db8084816b354c05a8084891f4a9c28486f70e1e0d5424749b18dea0ada4d5d2af0821269e37b8877108a106431786dd2621269627094929347183c0dd49a18ef61dac9ab499fac96121c828848b2859040608093b684a731544128c728203387421294631b36013c03182530156033c08084872101214e51d84f52c9607b48854319a4f213d44cf81ed2359070648484d1244656742e28319180607022fbc7b510a617dc9a8499f89ea11ac51d499d94c2064464d49998dfe1c0464841e38e02078a4bac0f9227125ce85480ab09ee182a45cc8b922710ef61de837490ff2edc5dc86b51769083643e887f0f6a0832261c5170e26130a2b3c4170acd25ae93c90a90805258e1ae835b0c821084214803091231094448495184c2018a4a6c7910d8d0cfe38882070de1078e30981e285eb54dc19f413985ea26a417a8139075e2a7a17ac13905e9250630a8918925b) (q (ReplayFast.packedGroup 6 0x854b02832f1f0a3ccc0bf8b10899b0f1c1f683cd079e08542c19605099a3e14799817f16221f5c23a8b44899b3b94001878b099a23e228cc3c70cbe1cdc1b8812d00460fb41e683cf11fa248c28c8139189e2e7448c8b92925b08544d389b69233269c64445198e2e49b430e86f10a32145c2a6858512310d268688349021a12ba48cc21504ee20f40ee804d16ba26b247ec37114e2246226fc6f511fa2a22082c1330005008e27e83c707da0f341e7810506ea1bbc374835b06ba008c09c8baf08d23b9426f865f0e6e260429e892d26761f64b13828b14f91f665b8960d0fb2509a4c0ca37130124b609c8ee507da14f453f933b042a0a2c7498a68804704141ba835d06b61bb437783c707da0f34011885d13061cdc05e800f0ec715ec3b140bd9dca0e1c05e485d8cbe059424a8b8d153e012c206d593057d02f610989830d6e1c7c89c820d0e4e105c6064023878e0f3408283750dda1ba4377868106ba0d6c1e7802308162a7c06e892d09fa14f44d5877702da10ac0258a7f1671008e1e383cd020a0dd437686ef0d02117c1ae835b09fa0fb41e7865f13061cdc2068a7f085a0e8442e82cb092e3f9468880bd1516008c693485d8cbe0f1c1e783cd09fa04141ba86ef06b60d7437686810e6e260c2068a7f07da161442e4a7f93060fb429e933b0eee08540258575154a277c7818f831d6e29fc0db897094ff2c044e8440d8e6e13f477286b7135610b41378b0114fe10646568727081a37824d5c53d0eee0854001804b126215d6ac2920502da037c9724105878e0fb42ba81391dca137c32f89ab0209137e09c84fd010e3fdc26dc4db09bd26ae1e381391dca13f41f683cd0cbe1cdc48c842d1302125c6888fe4923304e41b883cd078e24640a1813d12b21e3a2bac3710aea041432f861702ca1c744554105825a0f1c1f683cd13061cdc082857b12461d8e216885d092e3f9a082c3cd13060f1c1f683cf028608542c1960501662b9c2a68b3300fe041415a89170ec515d64d585750cca185c0b28055085e29d6200868088174a743ed840b0d0115d64d58575078e0fb41e683cf028604f410a80b30cca185c0b29681084614d43d88a75151a0fb4116817d098a481446389ce94eb19940b28617016608541f68a75151b01fc15e82b50196053c3b14a7587da08b40be84c50b4a48144638aec845b03840678683069208b415f49ab8aea0dc409683c707da0f3438b865f0c3a29c439b86f10a2e30f45468b188aeb0dc409683cd079e0f1c1098bd718323b9401a812d0cca05942d48413173e14d409e800314ea404c43d88851356408441c85750b4a42c44459469195926ae10a9585240a202c9f989aa97af197c538892297ab05ec7964bd1942e2794507859713e12f3e90c905b2a3109166a58d4f1a8a4c0c5944241848a09025e6d3bb1111163e2e2858e874f0e9c5e04bc99f8a3e9c1738eb4978f564415f451da776182a23ecd4d08ba35b20cec19d0a3a11f42d0495b807626a24acc09307da255c47d891b12b6256477292aa978b31245a18da51b524cbc5fe4bc39fde3fdc22a8e50977f03d46d2470f9a961c3c6184bbd8832352a4f6c6ef13d92eee12d81649727310c6d18bf9167e2e4c69f452590ee52c498888450a492ee6a548af288e7188c0b1c16308e52ed6165905719692ec63118680975b0aec0c14bab8d6e3b943c5826f08322ffcafd49e18dea27821ecc3d919312e8e15d807087b32f141ec8c1096471c848b54b0d9a7234bc5d88d329573241495381bf1a051d6659186990d362c5231bc759199a1a7458642038c6e2ae496c841b04052e8623e8410973f3b941378bff274e1c7a04dce491d6a4bcc04d4b9b9a9a1a846a74b99987a36746d0868b04bd2e5e2bd85e502e63fe2491c6b71dca09bc20c852d1032206c42288850e3e1b44491862e963310b439b84fd172e125e24b8b191a7d2e5e26d8fe496ff2dfc6a74b2396461a7467b4b8f8d361a6457b4af382723b945794b7d960e026463c47ef8dea21c4a8b905710862df43f749e18dee373c4f08d3a91fb1bdc47e8dd695e7310c5fc8d9d06aa2e3a52fd2a925a63692529c7210e4e36ec5298c2901322bca51bc42d09fa34447f28fc7146e125c58c89e090bb376c27e842d1fce3fd453f885d09c2297a5cad601180e4c3a58cc4150832346224bc417083233fa175cfa91d723f9c17584970c5a2c625c9d32f1b392e3e62191df167d245648a8b28971b05945c5c7770d012a36379898310b221f453f871f160203e46a04a7f823a269c5808d0094fb05cc2f28ddd1eca3c1c75d81b514fa2a34a4b8a7e971324cc59a962708ee509a046c21701192e1e6b68d4d0f5e2a2a5c0cd711a9e1ebc5464b7f97de25125bcca17137228644ca92ab14352d3610a8b4c96ef1c84ae74b7595da273a5b7c8a716cb0814655492b86f624ac7c24ae3806a2ba435b8ee504de1a6c0998ae296a33a4c4534b4d8dea24346e244cd842a1c843938adb193213345de4b0f842a1c8456d8dc695db226c4e84ae3892225d2559c0dd01962c3a522c6eb2d26148a4d5c3a715d924fe1f6821502722d547728aa48ec73ea475c8fbb1fae4c643b1407987da237403c491d96a22d3248bcc3d11f23b92010cae317aa29145e08721004124566a591df18610a061408c7891a304e41f681af1dca) (ReplayFast.packedGroup 6 0x145c3708b0b038905b60c194ad140a434425740b58cbe008401183cf078e02d40b68275009609f448483750dde0d74b13821b230a222403f427d8a6a440c28e4275878e04e477283ed079a0f3c13a890906ea1bbc1ae962702e209040d788cf097909d61e381391dca0f345ce83ed079e23f40a196050fae14d44688973118e12ac269803482db197c04a8c03080209d429a816d2206182a13ac09506ea12f43ec416d8a6a1ec40f6860b04fa486c15f40b58cbe008401183cf078e134405a83bd02861f5c0b6807f22062f320b6c4d1078e04e477283cd173a0fb41e781432c0a1f5c0b684d303c301ac01a416d8272129c0598281035d02d601184d1078e008409c8ee5079a2e741f683cf012a414c05a816d02f321a429e416d89a258543a7905302723b941f681431256440c9dd807f0c0e50849f8891d16f102d6268818309a6131c01a806b2b0a23a40b882ef024a00b40cb406b918e18045524035816a285a010c023078e0fb41e683cf2672187432f8737004200d411c824f04b20dbc91f817920a601ac042816308662eb4082c4f7013502b600086011e99026e2c081e120862c72042c23900d6260c216873707da02140f0406b8d6e1e2c5ca8ee4806b197c01083c70c3a4ce41e683cf01360dd4374835b06ba1a04082835908ea19fc30e837f048e1cdc01a861d07da01ac274804b057e2cbcac9904102da24c4595406b8e6e00d423a8c3d0742187499c86710c860fb414a80ad1f7201ac3a78275095e0df4269838686ff1cdc01a861d26720fb420980ad00d61d3c15a8413095e134c39b803508ea30f41d083ed06fe0e1e30e865b0872116c42c87f086ff1874341837d85ae09c41be4105878e0f3430e809b06ea1a0432f802100460f3c14a81048593187412342978d9e10f2082c42d13061cdc30e93390ce20fb4042803503c2091c1ae835b0c863ee448f801f020a0b5c06680e10a021d1423f41059f4e3f1413a9171070a3f5201ac03504de0414491409b8cbe00841e3861d079a0f3c04d816314961874123892b081a0e1a13acbc910f23f1204dc65f004210b41e68983079e0f1c39b812d12460dc430e83ed04ee28c404281e10136091e813868283c316047f3409b8c3a4ce414a871714f21bc40ee804d0a2e0afc2a68b2f2b26564482090df17922a9404d4085892e263401fc90f082e0e9a010c02326720f1c1e683cf00422424434853d007e093c91f87832c4211bc23a849f00f64b74b28407b81ba09c414b403f8042008c48483c70c3a0f341ba86e90d02414c33c4021878e008c30e83ed079a0f3c1b8837311fa050cb0280850c8a09f411b82c1048e02cc01f81e10042260c1f682c880431bd4010403f879e0f34011837311fa0f1c0a180850c8a09f412396050c860fb41b2829500f600fc26f86b6848f18741c38535247e4a2c237849f0c06468c305403f843a02cc8e58eb51e5a3ee401f837f04ea228c3cf88a70f322f0404c824689bf0f1c1e688fd0f163b941ec820d2b8901ee1b98143078e0f341b8808504fa187411b864511fa1cdc1f683cf08260e1c059807b13060b2635b8a5311f232d203dc4130c5a105c164807a870f0d2449582be80f718741f680b314a601ec373967c80f708cc37d807a85932ba477283d9070e571443e913916021ecc61e82c91851021630e8683204e0b5cac880cd13f901ee89c8c7880470f34011825b010a126c1e3824f05ba313c09c823907da1cdc772807b13c22e4c43b8545108a4e8c5de407b879a008c12d8085078e093c03d926d04b20dcc11c83cf00c6104c26f45458936313c82b44df82723b9424d83ed169a080c660421398860b1c59f4203989e227457941fd88661b940b14085804601ec042812184b61992046c47524e2218cacc87e6810b0dbc12c825b049e0f1c1f683cd0952187439b868108ea30f42f2808d0af615145cb8ff9070e02142f7408da4da0964127837310e902160b980850e3e1a4c34b887d03fa048203dc3cf079a008c12d807b06e6093c12c836f146a19941e683c705ba04e44c183ed079e1cdc7728981011a148c03187d9086258841458b890bae29f203dc3cd0046096c4c183cf146a13f412c824f06e608e41e383ed00f602f4266821314a6137c438884308162eb462f820318ad084e5d58212899b291429e40bd886258843bb8bb080f70f3412d898306de09641278373078e0fb499c84a90e6e02f43b180632c421ddc91f4023804649b426683750dda258c03d84cd06ea0d3c011926d097a19941e38c4f02720f3432f873707422e745c98ee51357269c48a407b899a0dd41ad86ed004649b41e683cf078e0d6403d8a9f0d06564c577407b8e9e012c03d95f886fb3a4c1be49a99e023c0c22a8e04815b11d42378059013e02b4578818301c6564c50245458a8a1ada3e7c74f277601fc49584ab0196033c3e7841f0a66053c0cb492b8e9e4eec257454584de1e2c4d344cd8a8a13341e383ed079a24ac09c8c4f173a021c7728ddf048a22345e2902125d23322495c0230a8a0f1c26689ab02ca10a41e7812d08262e7c1f682150b0a051c24a8119125626a24d5c4cd0cc9151626680230a3320ac33244cd825a008c1e383ed079a0f3c32f87370a3213342bd83a11246376c4d58139173a2e4c2a282b717362dfa4d5c57b0cbe1cdc096892307da)))) (q (q (ReplayFast.packedGroup 6 0x4814aad860484071f6c02081830d8a17ec15f80fb05261a0c06e86eb0dca22ea0d9cc1904de1adc3c5860f083253043174035879e000c010866303c20f1c1e68a3107da161404d873702f61f6c02093bb2955000e09e800309a205c40f0871d078e0f3c01083730cc61cdc0a183ed079a00d409c8ee503fa13440d9896b253e231c0d741b389a20164298818308d213d4003806b020900d601081fd03c2000c268871d078e00843318737028604f41b883ed079a00d40d985370082144c3ed41b38a621bc415280930add00d60b8871d0e6e1e2c0d9856f0de2144c29887db006906ce46e8916800700840fe83c70042000c09c8663079a0f3c1f68ee5169a2ee410a8143027a0dc40f081b30d8e001c10184ad09e2117c11094a3154a086c2c14221942e28444028a1a84371b842af946a8407544c86f893e836704e41f68ee5169a2ee439b86c521a206cc4da893e8007008400181fda7760af43634003878e00841b98737028604f40f083ed079a0f3c03c856f00060a943409027253a0afc36281828007050c09e83cf078e01e42b781e100420dcc39b821506e20f3400182a50d02409c94e82bf0d8a01c4064955b0b0507863308020833f125c0cf8bd083b3100c24b8105033f39240c38efe82f704e477283ed0b0a08545ab8b6f1f0904164ca8a0f13ca105c5e440db81b606140bf8ed081b73bb40bd8f1e817707b4108860a816f23245068a2c816b0ef429e824f04b2291204dcae3000501be0db896480cb050c417402180421cda02dc0b908990166957951d104e1132020cb1d1fcd00de8f181fd08590086010825b00dd00d660c83d900ca000a011d3c7051500860108023078e0fb41e683cf06ca0a5401a80590272021c7728fab0cca18a402d83751e121bbc374804108d23f2c110824b0f361e643de8757006e1d3c15e8ebd0c8e3f6201bc0871bbe2e746278e51030e00dc9ee80f30e110216215889480b7021c7d583cd079e0f1c1b28295025a0154042805b0e9e026c9dd84ab2b95026e8818055180610043058607085e11ac2e2858080b7199431480870826394401c809b1fe602d4252903b1d7a3fbc25d8a331ff617ec3008ffd1f0e07640c4830900b61d5c181879905b6092c12682c51f9502d65e183ff0892275c217409ba53a300c5e140858a6a3fea02cc3cd078e01bc30b805906ea0d6c1ae885c80b301bc939805500de185c02c802100460f341e783c7080210bc24f80852206182c30385810aae2952042c2770c2e12542068a9e80df008433240598042008c1e683c700de1994b4984250856108c3b783750a6609f43d886f1045a1c7405d817c806b00841e383ed079a016401a8139010e3b947f486650c825374376861905ba0dd47e5870f082a02147f795b518f1021622984511ca24eec7fb405980420f1c1e683bd028604f401a80b50cca1dec320403580422eec33240218e6e008409c83cd173a0f3c1e380590472096c12c80350742026c0428413086611c410189fe810b0f1c1e783cd0042016411c825b006a026c12c80850015026e1d08139092e1514579408580b2008c1e3802102723b941f680b723660f1c1f68023004204e47728059016e00d41e6958706de096412d8373016a0f3c04d80db010a414c08240dbab3a48cc06d409b898e41c4a81848709ee00b42eb809a816f2eb4a56907120a612bc2e291590c0d00d602c82bb078e0f3c0118021079a02d402c8373049e0964434853900c6242409c8ee5173a0fb405b84d3094a180401a806b02db56145a840b7878e00841e680b500b20dcc43485392b0e04e477283ed016e05b406dc24116f102de1e383cf004600841e680b500b20dcc127825b04b20dbc43480b700c6242409c8b9d01b6588425581b922b2222206dc37304b2093c031841304b608e41e3876902e2102419240b780c6104c29c890902723b941f6845f180610043bb90530fb2036c0b685e1033e139c0f08607226202da0f0ca0f1432285c94d8a1a82db561417793f281b7100460180db104e121a05ac13912b1016601183c7004204e477283cd173a0fb41e7865f016a0e8402c841302da086c1ba86ef06ba589c0f0421b885a104c1d083cd173a0f3c1e38a4b08e207864ff80f5173105b62008a4b08660dd400d804b0dde1ba4056cc03015a414c2c088b4815b10046018745291223ca02cc65f016a0e841e3802102723b941e68b9d079e016405683750dde0d3c1ae9627043502b602c865f004602d41e3802102723b941e683ed079e02b43a784ad092e3f8c75a8c79091a4eec7f240ad879a0f1c1e7816d025a197c13b82dd03c2013425684970159078613b82dd028e04640358b7882db04b432f84a70306125c50290d12b2a02b65e489da80b30f1c1e6802102722e7432f80b500b20dd41a783a102723b9462789ab15e501661e683cf00b21d3c05a80230042440c9dd84af0c0e28c4a7a4059812a197c01180b5078e008409c8ee5079a2e741f683cf02da0dd41ae81e1248e01643b784070159086e4ff8b99056e2452056c4d306ba02b42c0803502e24f52056c6e90dde0e8427685fb0aee561437080ad13fe2e6415b8a7a83c3060c838874520a505b605a8023078e008409c8ee507da0f341e7816d098e134c09c8ee5173a0fb451894b5090e13dc10d960503c1086e38b86ad2b3a) (ReplayFast.packedGroup 6 0xa0215bc53500b21042140c281000604e415b866485d3269c39b424b8db21b3c393824a858b081c264856906ea1b9c9109606856f1c4430e935926620b248b685d50cb60fac829832123dd0a061e78281078e0adc39b82c504361bcc446908f0272187489c86d30e060ba491f928b08be0bac4d38bca85d72f8c5db8a4703221642174d1390e060ba45ef8a4917e605345f242e9a2721c0c36886f310e2210c08e861f0c5d0b1615b81390c3a0f1c14086d70e4e1b3c38f887d0f6a0a2c9458c17181a159c9e742b7878e0b1415b81390e521c9c367828b041b305c01fc71f08ea4c3c1068239082641fc9a28007009a00fc34042c5878e0a044c188b905271c9c3678c0f181a036460b4281879e04e41e3800305260a0499c864d14e24f7c4364281878e0a0414582b78de6086c42c887d215a22ca149c3c705021cdc4c186f3111624f443982930e4e44e408e870317810a4e6098c1513661c944d2428b8e4a1c9c60941418a220504b324281879e04e41e380032cfe1994007c511166a237400187110c3a1f341ad87b1001d09d62b98511067e1992137c7132cfe0fba12fc7250db214a4615424d993a320c4e4890b14c5092e52689b307ee303a0afc42d277600ec50e88610d8a243c0c18fdb1cae057c79d4241931624144c4421b84361a5c34d8cb284372c143498afe8407346c34e8b4083fb1c843928d8883c32414296841b1a1907663ac869b0d324f3458b41bf8eb24f340df41d3898e1a020dfc1bf1a1106de48685f9194906ce67786ab19d506c694e92632ae64b54956419f8ade1f320c3c69b1d0e2be20c1ce2b1efa3e4c7bb8f8b1f124bb4229831482f7273c5b28a6882db1c844e78cb514d22c1c6558c9716ca1ee208bccc10b122c1a082c41b0d9a536a072cdaf0d26036e5c08a1a818b36746d08a0f1a7e358c541868b0f5d02e65c38a18815b14d4058409ba53a1a0203cca1714321a8450d406f8a0202ea035c5a716961a4c59f405194ba125c800403d8fb21d1a01ac6691bf5008e27a84af147a06e2010d5b902f1000e01e80210cc6008c01a83cd079e014427a80030e9e012c49240038042000c331802300a213d476583c7079a078401e873701ca00d41f683cf00d609c424583e109561004219801d003609641498375057e1bbc37486ed0f222bc4056406b89ea3b2c93c942d0b0217342e8894c80a30f1c1e681e1007a008400186630e6e0394011803507da0f3c10a858502f63c147c2818512ca3a840db81b11d723d8c02881d3006d00f601a80210006008c2138933007a3b2c27a876f00830ed41ba403d806a000c0118427126600f49e982bb018e1dbc1ba403d878e0f340f080210006198c39b8035082601ac1e782150046109c49983ed00f221a43b7853906ea160c11c804101b600f42ae84a51352061c0c28e2280830fb40358b0f10c22dd42d280410b3649c422f813929520882020d2d712b900fe3768374804700d4209800303c200841e383ed079a0f3c331811723965884216806b10d200fc484871d0222008c025918520364f4c2188607171254ca011c90902e2090429c933b0dda008c2fe848b2bda4fcc0be83fc80471bb412089651d2648ac011828b01ba181c54f8c02807f000c01a80210cc60f1c1e681e1082601ac1e7933b07da085401e8021000600d4331842d022e21a429c8583078e0f340f0841300d658848e58b5516ea169401f837504b2017a01fc6e90dda1a0402f929d0aea1f7a01ec16d01b500d60108663006a000c0f08021078e0fb41e683cf0e6e026c072803d007e13d4b25929d295500fe39b80e5013600fc3a783ed05763f9c1f68a530e6e125c17580c4807f1cdc07283ed0082041494e80b9089200bc5d88139033e0b7411c81d8807b0f1c1e681e1006a1cdc07283cf0042000c04d83ed06ca060c3a782bb057a100c1ba803f06ba3bfc0378eb51f4e3f54af68ef305d23d845ea803c83071cdc07283ed036613d4b25929d030506ce39b80e507da00fc77f8e49020a061c0378eb512ca18042fe81b503063d8494e81e7243d04161c291a90d8d00fe39b8497007e26343ac84150c12187a037ceb51dfe3dfc0c2806e81cb09bc35b841900d5026e39b83ed042a161404d8f051fce3e140c2890d083226fa01ac003078e0fb41e780b502f204e4048808f018e034477288e304223a4a001c3cf0006008433180b1006a09f401081e10006198c01a8371079a0f3c1e385350e6e015420983ed00d6039401791cb09ea25ccb4588b481cb14d409e805508261ddc072871d22ee10c4765803081cb01ac1f680e521be27bc46386e50d0204e450b80f5141d00d600183cf006a02c65188a4a806b000c02a80210162461401a40b1879e0f1c1f683cd03c2000c209806b169a2c3c1b980210162472c08286c5093e0afc3eb80fb04621a0c09c8bb904be035e43b80d7177d0416209873700d614d4082929d13ae17a2082c3ed116902c603c8535027a01543d8877717622d5409c8b6080d7306477286b70f1645ec5ff8840800700840fe8002806b01fc1a086c680070f1c01086630e6e00d41e7800304ee28c409681e107da0f340d9806b0b02112c020406b878e0dcc331873706e20f341e782030272189c16e821b00d6060cada8f0f0d8e0e14463810480d713d427d806b0162041210dc1192362)) (q (ReplayFast.packedGroup 6 0xf1c93f80af00d209dc1408241098e10f2120c277050209fc1978c3d0afa04b434284f108be025426987f309ea160481993bb042a179438f824d10fa221440a8839097e06dc34d8241007607d46ae862d1f4104160c3927f06ae0f1c05783890e3604140a1813d26ae067c2b78c3d11ee0932082c18707121c6c1ab83cf078e49fc057806904ee0a0421e81050d06183409684530dfe1bf46908d990376351a0c7c685031e13c2082c2770502597c096935514e61834082443d86ae0f3c1cb914d0879041698b851704fe0c4c2dc86e102d61e447558aff15ee2bd4082811c8713061c1e3927f015e0d5c1c48143027a11ac2b7851d0aae15742af802f0931157e9dd8bc709f5157681382a48aaf49fc09e81430ade0d5c1e783c70a222cd43d8827b046e151616881f68a3b061c93f8389027a050c057846b0ade0d5c1e783c700d2567c28e802f04f659ac37381f708ff1a04afe847f01be48741cc41f786260e641c881f724664fca28ec18724fe0e2409e8143015e11ac2be83cf078e00c45538453825a30f438f887d0f1209345c7845284072c841014389830e0d5c1e783c724fe02bc034827714620a041c4801b09f609fc27886830d0a063c280c6eb062656a491996bd0b3913eeabd84c78dca1a0a1c4c18724fe0f1c05784c7187a15f41c444f185661b1a263c18724fe0d5c1e781470232047c1e38277050202bc34186e52b520e5c13f8312897f232c5864433805210ccadc41638ade058c0184499831e1a021c4c12d0e3e44e43ac875315710a0681390852b220a041c84313a90e35dc2ce40d9854a024c2b784bf006102be034818706ae0a541e3871510624c7439e873b07d2036411c824f04b20ed496e80f909a61db439787610e921fcc3418685079e5884205809704de02bc306845f055e0e5c2c187ab0306298c486849906ca1a6c51240d980d24c740c383c706ae49fc1e780d9028604f419f40d98e2a1cf41f4873b263a20c413b82d70d0a133c071879105b21b1c1f68585042a4eec3f9964f07123aac01d826f1312263c4c3899901b1061e1e3813900d2000c0c383b504b2093c98e84f10626148c26384e906e61c4c917853d2c6640cc34244c784de0fbc26f86e51762100423c868325ba421406e853706621d02189c0690272061c2788003076a0964127931d098e0f3c9ef84f509d213e400382150ed210cc39b840b2086161438988c10a360c4c0d480011279131e278824f000609bc1f784df098e1b94016868302e2409c96e90850576033406e83cf0422256a278c37300061d7436a967f0cb20ed412c931d079e1d341fe9625046a1664342885f2bcd061e034800302724c741e3865906ea0f3c0c38143027a0a942b790270d02041c25d846f09da1e4415e834121a21b1425785350176230410a960500760a2c43088f90d36261225dd02709da0ce4ac8802f097513b636393bb057d041e98e8143027a15bc34082a5078e2a9c3a6847b0f62177c168879101c6041c36341878272061c389922f118209bc39d827307d6531c058892a830f04b409c815f030d137e26f83ef0d8e1b94ac8868282bf58145188277263a0a5436a875d0e9a08542bf965f0bbe177490487910d8e1cdc27f8b3d02bd13a627a84f109ce1a0c372873d2cea1cea273d2dd210a03742f38740898f0ed426384e707de137c3728bb10d0611e496e80dd066242143a044e789ea15ea26fc3ef031e4252263c6d50af5061e39b828b112e290438f887d102a061c64092a711dd12eeafe847f0e82037c90e44a580521236313935688d7034407b969302de56a2229cc17133a16ea226c13d028600c48bb8064887b0d5c1c9927f078e45041f6443988e2189c9aa440d8e2a0f9c89b44098ac6042a203c11f0ff90ff6127831d152e1da2082c7210e4e1b64614810518650fde3ca85cf02150fb61cb8281a7f20afa07cc56f00624d9c340406985020d5c07c86650e320a0c034861d2cd50f86378853d080a189a1ecc37f0c4e00c437885332b7109361269138874f54cc05d411190d2018c378908702210e1e46e87cd251e421c3c243859d5623d21bfc41f26ce002a1bec71506761f343eb834704f652f21b2c631108a220c4cc871e869f266489c433f8e2a0c962b786f12cd609ec291419f91ba067a07cc3cf01f10c56aff8aa32272097e37f8cae81f30a041ab80f904be1c6414194d700d20e4c0fa861d078e49a4341425f8436097a0adc4750d021bac372927d2466056cad4425f878e03e412f8c3d06131bcc58088712272205c37f8d7f1426351c4858a8684bf03e4140803f049b2c0437f8cbc81f30a041ab871501f20a0ca6b8069072607d430e865b0aca12ca07cc3c704360a0407c86f304be21f4856871f0d9e21c440b824c8607183c324403f8e3e21f43798b0110b208343938c45186600fc06c8c2885df1874b3e42eb800e129a149c5291905097e3da881510b21b5c3938aa30c621acc12f40f981f20a04379820d10fa42b438f88990da21b4c38088711086205c14982390c6232ba149d27f025a59fc2948d2a841b1bcc3da88590dae1c9c39187ad0c6230bc11c86a9092103e6140967f0de60834856871f0da21b3c38088711abe34ac42186310d6603e2106c6f310fa216439386cf041a1bcc43e829310b1023618e808c82b758cc0ad4281878e) (q (ReplayFast.packedGroup 6 0x85401d84391d56491c038886709d60d3a21cc85513262644345834e885f366c02680070156129c0679422883f001400480af080f096c93f871510560f3c31c8a5484cf169459140af800a08b41e380af04cd0af6483877a84cf313c3318b1b049907160569533099602ea057c22d000a096c00483c704ce49fc38a86630e7a0fa40e2875518722c6ca6e8641025a0f3c37982bd015d0dee1bd806087af1bac3fe837ba2da161215ec619120e1ec2133c00906ae001438a917704b649fc02a842f0a6618e4378422d800a096c004927f079e0f1c1bb82951776185c106882b14aa1c5438d80f380aa160413b832f0d022a7c24f84a308de033406e827100f601fc079420d86ae096c93f8bbb0c2e22ac38a80550cc65a041e795cb0aae108c3d8817d019e01fc1164009878e0f3c00281392d022eec004842108521dbc12d882b0c2e0dd413b84950d06564416b82bf019a4f4a004c3c70011065621187b0830f0214a254175a2ee4ef2004c0050272185c5dd8003079e002401cd67f0d0217049bb4009800a096c09c86630c2e2eecb4080030012021421183750f6204f429985350de200e42e38069015b0f5c06f810a80d357f4340403982e214d421581390b52198c10a803901962cbc03f82bf007603ec7558984807304e433188970e3e21f440181710a6a185c20981a5007201a4b1f83ea80d304e4939963d0e8100e609c87d727e6117c39c868301f60dec0ca4009800a096c09c8bbb29d641e4004837500aa1ddc93940098272001412d8bbb29d6125483c85a90cc6185c00186e90d022e34200805500962acc15f81a502ea1cecac99041126257f41f585690b060dec7488960800b01a433083c7000a061c1ab80690072083400480ad004e1292056c3cf0e360d5c0568143027a0af49dd826707b300c43b4827b06f90af6056813d0286027c1e7871b06ae0924133c02f0719092638d8357006209ec1c982bd072d02b64998452813f0f3c38d8357106217041e0833b0fd251ac07187910fe612ac253874f013e107c0188769049100260348187000a00e410683d9079e3b2c27a83570012099c0568a3104ee10e44cf43d9879e083401c8005030e16141ec80098e360d5c203927f08a6099c12c936922ee0022203ca3104ee02c421c84071b3601340a342678e360d5c229936904cd114e93f87e90ed110d638d8357106217041e0967f28d6099c3f983d9803210ca15cc7f3094d08360348039041a0f3c15c84f5063a02ec1ec8143015a03fc20143d9830e01a427a83b524fd0ae60348039030e08341e7800506ee0a5410a858305720f640488019004a023c06380d111ba01fc0b7838887b30f3c1ab87a3028604f43e783d904f655ec372824f07eb531c53343d98286151c3d842b9879e0d5c38a82b904f60e34157927e871b050c09e83d883970f3c3ad81ca86fb1b1415f402381fe008c18ec34105b103fe05580ff05b108360028383030e00141068c4f052715f489c420d812e0a4c106887c85271c7c85686d30e0235946958e811abd00e60028d1500720a4a15ec16b017d097e38d87be807300e400283cf067630e468a80972272097c89c811d0dfe31ca01cc18706ae001415c82af000a061c1ab803924fe0f3c09e837d187234541a74039800a0af4627803904723454184d1390da21bfc59b8cae857b0af401c8005047259fc61c8d1522721fbc12f42bd830e0d5c002803905770abc15cc715068e421c3d440398072001468a8293989e09320efd355297a077a07bc0f7063a0c4a01cc18724fe001401c967f025a345461c82038de602be449913910361b4c37f82928073061c1ab927f079e001403487150476597c68a842d012e073c1bc8581008e01c436289991d56215489c4005878e00e40578187000a0416157803e800b001401c8259049e02bc0c38105043a04f4101421d88d6058a101c039049e09640828a4500d200140ecc5390b0606fe27a83b4820b02bc2be80050072061c1b98104836f558c055410580d209641ab80370b02069c12783cf0209069e27a907f10a5041621981630b021c7c43e88851072085415783b509a6001c9a28c3d036e573c08287ab1445041626c812b07ea0e42079c4b5034e0e22002c039049e09640ec8187015e00e40df803f078e001201fc259049e0d5c38d8687072e0e4c311816901ee1da2002c03906e602bc2be8039037e061c1e782b9007e244c15d8004807f30f4079934710fa20540824005849e0f3c2c08259043a0ff418e82bd0d060f3c1ab86e5000a0e5c1ea92330b3a169444d8203007d0af651a92dd210a09c41c892330f5629847b3856714ad041661e83090eb2041431b8415083231c20ecc373099a10c4b1081d884830c745d0421da33610d40ecc783176106fe1578038820b07640df40f3840644e201cc0af00d2061c1ab927f079e041401c871b00e6050c09e837f02ba024c15240738e360f3c1e3927f04ee10f4140827f0d061a1427884f909ea1e1c205858502d64e8201cc105030e0d5c1e783c724fe02bc0348241028604f4235840b0aae058c2b7854d043a09ec3d48377052a13b41a090d10d8a0af42578535017608542f28389071a03cc56d8d5d00e600e40c489f31622202c91440f39f163d547bb8e2b1f1e3e147c884c101e6435a1c4c5e5101909060828187079e) (ReplayFast.packedGroup 6 0x4b402f820d08a508de01c8003079a49fc002820d00be08e40cc8c3d18ce32d424b9056817b0e8443b8bb5108a3b349548cb480f72a7c070817c80bf00e4001835700d204f40a1846b0ade01ec1b9805e80f759ac378827b1489017e01c8003079a01a40a1813d08d615bc1ab86e7017a00c402f86810a6e11e42c1855d00f507c66748cf519be338c37a81098b6e2c8a03dc55f00f60b5c27d40bd805e09ec11b82d108fd02d613d827f153d01a600183cd041a49fc1278259017a02d201cc3cd00d259fc0348039000a09bc3318097021207c2042c24f07c100e6002827500722c6c28e8085029b29a463c8cab19120534633418784b6186430d87b124fd0216034833b000a00e428e80850b8e07c2042c0050576143c12d8085027a050c3bd81870c8102161ba80850a7900e603486650c2e00e45dd4275a2da01a2120c7550c8202443bd40af815e1cf2109c9971a4d081e44988771036211431a86dd0c1e14ac6a241f19a2a34646ce8c43150635ec0ed819108c219f20edc2131b3906be6ce8c43167e358c6cb82c708763f32084cc390a8d041e6a28613021102b6120803080d302b403481070eb606bc00281da83d71f749b387d6835f01a4083835703d5041e0838069000a06bc0edc3cd175e04b4b2f806c835f041c0568069059e13242c085c927e6053c0f88740820f0f340568069000a14745d78107042a049c0d78cb50aea159c3a780b30036107a0d7c00504b60dd437786ed06b60d7432096270982012c3bb4107815a01a410382cf06ea132412d84cb0b0102b613a812d020e1c5403483cd06ae08ec0568005035e09dc518904d0de2189c331857f175e30e43288add0b5e1c3c6e841af800a01a408383cd057609d4b2f871506ae08ec0568215027a050c1a3827b179e1ec4291936722ee104430c81af077a076c2c1803b160e0ab41588eaa877b1c541ca96bd0e7d0aee4ab88e3123623ec4a38901129d09d6083835700d207ae93f825b0575041e0028069079a068a07dc6f50b3102b61e680ad000a01a461c80970a8e32d2056c3cd0cc6001403495bd015a30e407d82772cbe0b7408383570e2a1e5425a8397037704b412d80050b020acc7558b2d08ba2ca2083ca31090a04b400295bd0aca58142cf85ae81f7001412d927f034502b61e6866304b60014056835724fe1c5409e834704f603ec49d844c81f7050c09e825b000a14c4378877b0566238c48d88fb1d16251a056c06901f65814002893b028604f43bd825b0c8214d413e80ad020e057e01d89ce820f24ec0f540fb84b600141ba83bd12760212034c069079a1962034c27506e603ec034810704ea19942b9857f263a09dc1e6965f025a00143a6815f0bba177c14087910d063aac3068b1f167e06ec594427581f60dd41e685d0820f096c5dd95cb06e903ee03483cd000a144459a88dd088610c4096965f027a050c3b4833f0ade09d434180fb020d09d60cc827500d910c622180690a222cd41ba928f04b210c2221c069079a001412d8663177608341ba85352c0a0b1410a8cc509fa110c688843982f63e3a034c439025a01a4518849908a70014229406988720dcc21c813d0286001449d856f079a01a434184bb0d0101a63328439079a597c09680050c2e198c2378bbb160e14d41bd8069015a01b221cc3cd000a0dd451a85cd08720dd412d82af068e0094b10817888730f341ba84390ba328d400285cc88730dd412d83cd087104ae1ba8259049e21a409580f8887310e41f745cf91821e422e6c567139d171e2a380968b774c34b4b88e31236239c488459f8dee167c4f845afa0322b744468d311a9633fc6a28851267915d64d789b906aa15d22d3cc97254e32222cfc6f71a62352c4f58cff08c2370a2ccd05514bd15d64d789e5142227e44f8870d0c1e14242d7430d861a1cf22b9c6d5059e160426442cf8b92122c2cf82cf0b36236caf641a3960e29a45e98c79192e307c65081a31981159e5838a6918f221bc64441eb8ba609c43b381ea80db085403644cba51e172426545659b56349c6028d6d16962a2c6c281a318a110e637386e5087214f4b1091cb1715158e373960685b7125c096965f1f5a276a0f5d65f160e09c40f582db0bfa3aaa2a3c6f5175e21dc4228c79269a03a43088da48a3b1c9c3918c4c822f331465a8117197513365a380f5167d132e3ec9262898f433439e44c1842a107c4dc8a0712e227944ec89f10e4e053225fc585280d107e0b8841e894b16042e3406d80da2c1a24cd5c1177511be2118bba88a732d465d8c7913463222036ca6918f205ec0364439803e1b9403490bb0d060c143a0441f8afe501a0f9c1a903e207cc39f4305a10a0c841f5802f06090dee34e86971a4d00161e68004845b11e434040afa3ea1cea004c9df13a50016002865f000a096c004835724fe0f1c1e7822d015e20ac1bd841f0c825374adc86eb0dca186421782dd087a09fcb078313072a48cc08c859d0ef616940268501229612bcace84d31d562c242828afc883f001433180050c720dec002825b001249fc057882b00aa0d5c1e78147023e0f1c1168413189e04b437895710df61c7c43e881514420d3a1bdc00504b602bc415822d00120d5c1e783c724fe1c54206823b083e198c32094dd06921cf4375861907da56d415a81db085e1d6cb32837b0b02))))) (q (q (q (ReplayFast.packedGroup 6 0x49fcb3f8a310296055e2178640829728c438a842914aa0f5c0a34121874228ac65a9055029502e609080b90cc903ee56e8c88817301b493f812d06ae1c5401c8005105603e42c08b9d0a3a1cf41f484b5072e055c10a926d031602e410a80fb056a00ea07dc005132a03ec4ec418b8b02194456e89b719b9055e03683570e2a00e407c927f105628c43ad904d0de2101c217414d874201ac5158651196a10dca90887082974aa465d411b966e183c65d4111890e4144413406d8cca00e4002825b105601b4389873701f22e7428e916d042a16141d88b070ca2330421b89b70c261a7c37b86c9183d03e612d882b1776185cb408421085220f4088837480db00e412d882b000a03e4662806d0e6e2c1c49d80fb8d2e00e4238825b1056001410a858101f614740888375025a26dc28e86970dee2234428845d1ace30d41078d6a82231bb43b784290c8103ee12d882b17760cbc214835906e901b60028cc5042a160412d8a2b160e1a5c39b806d136e04b45d2837526221bb4a3640f98072096c4158581000a0b1451580f919822f4c65d8c1f191254dc02f85a70e1a0d5430986f7128503e601c825b1776185cb40842108521dbc1ba8681092a127c30582712082440c15f40f78d1202ba064c581063102f698e862501f101fe5158cb5139e2f4c65d8c97183e328437a870d0c1e055c21d8355237101b610a8cc514562c1c34b8add136d01a62b485c909921b9c08581e70b39017e53489cf0266322201cc3cf007101660438e61030206247a3942b1f250146216809709fa16140284039878e00e201fc0030a22237459a813d0ed2155a01cc0590072000c02f8069007e01b403f80b586ae09dc0ef407f80060d5c9aa85170e36096c21e827f081e0c4c91985b880db00e400183cd00b2017c01f800500d2145c165820d03320534205959d0ad6053a01fc00306ae4d5428b927f049e096c01f87e9297a589a01fc003262e49fc12c824f0e360d5c01f855b04fe05a407b85b880d300e4001871b00b20d5c46e8069027a050c05a81ea80d3000c034810680bf00e400282cb079a017c2c0806d085a08dc0cc807f025a28c42258fff296234b46a2843b19b901fe02f803900060f34002806d03320b2c93f8239017901b6002805f00720b2c02c8003079a0d5c12d820d06ea2ebcb2f82772b960b7432087550dca046c0dd957a80bf016401c8003079a0d5c00281b100be597c09e81430fae01b40cc8ae7052202d40f587dd0df600bc16e80fb02220abc37a85350fae117c28881f7019a0374138807f029e12d41cc859d07aa16942fd814b0442426c064889f19a65a24677414b9436032467a41119a322a0c59f8d631b2e076c674809908763ab207dc0590fae00e409e8143016a1f7423b800306ae07ac0368ae7025a23741e6800501f609fc1c7838b0cca0c7427880e3269617ec0fd818b02221bd465a411183320b2c449878d14d22df40de40fb8a2207dc33280cd00fe531a05ac8dd00060ff42ab406d828604f402c803900060f3412d820d0fba108c120405f80b2144401c800324fe01a429e825b00790166002803900da017c11b80b50cca32d400183cd0576016438d835703320e84088812d187a03ec11c843d04fe053418e84f109e6038c449816b103616e40f083d5048902d608883730072000c1e68c3d00b21c6c02f806d022204b405a8a3104ee10f4140818e816b001400183cd03320e8411b820710ee08e4422843d196a2dcc05a41118072000c1e6927f0472017c0368c3d000a066405e406d8072000c02c871b00be096c21e826b079a0d5c1ba812d000a08345d7823b187a052c3318641010e18340d78cc5264a134c0368a03187a2ebc42c889f010e01b408886730b6506be37b870f1ba5044642c81af10961c14324406d9a52558467a8daf09ba3f3a02fc05f0072000c02c871b079a0d5c00282bb175e041c096965f0222097c03641af98922a140e88d7c830f000c12493bb07b1044628781872ae1041e1ab927f049e096c12c811080bf00e400180590e360f341ab8005041a01a43df9357025a597c09e81430ade23dc036405980be00e41e6800500b2096c0834059800a017c01c83cd00b2041e5d781b304ea32d202cc6630072000c002805900be0f345d782132cbe04b461e810708261904a6e86e5050206ec21e4107810e2ebc61e8add020e28ca02cc05906e6084a032c3a70c050166002805f00720f340e28663175e0f840d9805902e617942c1900280b3001401c8003079a017c5d782bb0426071433181b307c207c413d806500b206ba0f8c21302860c7403f837d056e02ea0d9ccb5187a1bd416888590b86212c0d984171a3e34944128d068367170c0d981f0835f420c15881af19d10ade1098531028600e4001805f063a01fc09e8357079a55ec37283f50f620adc2f5848b09050f8601c800500be0f340e2866308260ac465a42d19a5233d41f98da885632ebc13acc3d01af1bd406b41c58072084c002805f079a045c0a1813d000a0f345d782bb2cbe04b43bd86410a6a0714036421380be00e400183cd24fe096c0028213047203ec11bc4970b2503ee68a80fa842700e4001805f24fe00141e682bb04b6345412c824f0472018c20980fb987a03ec65a4207874221dc4228cb5040e3b3496c821280bf00e400183cd046e) (ReplayFast.packedGroup 6 0x164010871100ca017c1e683570506197c3d483cf196a18740b3866101721942032c02100b2017c1ab8283068e009409e85830f45017e02c83bb00410166032805f0042016438c835705060e4ca6b83d50cbe00141e687a92b1e1bac306861d079e581c2d0859d0a3a117c2d2866102ce03140728cc1014e01e43508b8680cb017c01080590e320d5c141839329ae07d432f83cd000a1ea425a927f047232d430e81670c1a28ac1d094a680bf01641ab80210506535c38c839303ea197c00283cf2466017c3e6851111ba4fcc30e840f2c0e168425a81792c76128c05f8cb519923314b418cc080bf001402c80210e320d5c141839329ae07d432f87a9096a1bac93f853d0472104c3308a2b196a41646624059879e0084001871113ce0f34326856903e600142638b0714d2273c5e98c97183e328466081911e350106010878f0e221f4c378824f116100fe32f80208073144409388dd27de1ec201bc00112c900861e38020804713bc2554021879e00e40208003079a0d5c02c8021004600dc331803f049e09643f48433036500fe001871b06ae00e493f843d04f6077c1bc8a3101f500de02080030046008402c83cd007204140394023804600dc010805900820f340028065007e0b2c1d0816700bd00fe1e6803f007101963318058804700dc010803900b2010400183cd000a49fc331825902ce0b2c1d0802300bf05b406d4037804201643318041006e0f3401c8005065e00fc10a857f00d900fe2c080b112d500de010803900b201040018357079a001493f8663049e096401b843302c616040d3808d0b0217940b9805f1e29008602c8041007e00840328143027a00e4001871b01920f341ab838d06fe009c0c340658042050c09e803f0082000c38d8357000a24ec192403f80ca0dcc020800300ca00fc02c82af0072093c06489330c4e0d5c3d486e703b1019601f804100060f3402c803906ae0ddc93f813d0286035c372806500fe027c1c780b508e223743d840b5852a153427884f5000e08542c18388813f0afc1be834121a206e43bb84ae80ff09ec1fa406582861f3c13e892a807f010400183cd00b200e40028021027a050c01f821d049e09ec27690d10d8a12bc29a8065042a01b62f2817302f63e42010c041000649fc01c8021082608e41e680c9000a2ed465a869b160d01660208003079a0d5c00282cb00da2e7404380590e3608ec07981af013e08e412d8871108601fc65a409f813e03cc020800300b21c6c0368039146203e41bc80b501f7015449440f98082016404f800301e61c6c21e827f000a0f3403683570476021c0d78b9d007203e428b83130b7248cc370959d042a05ec7c940f9859649d451880f900aa055a07cca31025a1c6c0a3883d023210bc2dc841307aa14b41224059813e0dcc02080f3013e001403683cd01f2021c5ce82cb04ee160416e80db1bce3ed47e985c301f601340238ec900b20b9c4ca40fb828e099cb2640f9808203cc04f812d000a01b41e68b9d059603ea079c0390cca032612d882a813f01b40208003079a001493f825b022d01fe5008aa080db0104001803900da1c6c07c866480db1994020806d00fe00e400183cd06ee0a545dd861701e501fe01c8003079a04f40a1821d049e1462036c04100060f3401c815b00da00140208003079a49fc12d806b04720482036c041000649fc01c83cd0042096c2098239000a01ac5da4041879a00e4036804106ae103403f80c907821704095809f020e10d204fc03906ae10341e085c102561c549ab814306e60dfc4158627004e027a095d31d0fe62532064c07f00820d5c2068715007201b406480d7020e1c541bc801b00aa01341de84af095a0fa427c8786820f198c03640d786ae00e409e83732af620ac13d838c81930d5c2068715263a1cf41f487f309e2021625a839680ff01041ab840d0e2a00e4036927f0cc6093c12c808500fe0f0406487e9036600a4246843281934c743f983b4810b1d7423883870c4e10cc191407f808249fc12c824f00da198c38a8357007207cc03f8085019215ec8f18097039e2e8c0038d9b26ce12b2064c0c900710216331871506ae001404b81cf010a041c047894b11c6255410b82aa810b49fc0df8038808301b4020967f010a1c4c91780af0e7609cc19c837309d90216002806d0cc6021465a8b070d3628ac04b812b1912106406b412b80821a6c38980f70cb21a0c1ba80bd8c1a08e459b408580da01042e0871300720cec2878085027a050c1b8837f294250a405e842f0a6a15b2042c06d00821c4c19d81f3007245b410a86630a1e0014940812b037602141ba41bb86b606ec25e412b8e264c7432c812b037b156439d407f89d20ed2020c03900fe01b43ae8041038a15fc0028663196a2c1c34d80971912106400281bd042a05ec7c441bd800a06f20e2c00500da198c0208cb5160e1a6c01c858300fe1d7494f81bd8a3a104c06b407f80da198c04b800500fd06ee18685ba808301b401c80410b0206f2020c06d007201040a181bd0a6a06ea0dec4f5063a02ea0ddc40321a20b6405540419d9613d425e804080db0f3403641b386a200c40b194bd080a002a0d8c697160d06660ba8640831f1c9c60f418b8ca202e465a414b81c60a141f487d08173025c2c2892c80db199405c806d0e2a00e412d882b01f2)) (q (ReplayFast.packedGroup 6 0x3ac288852f0d06267c337400181e6000c07b81590fca035400280010eb61482000c0f3146a00143ca800301ee05640d2871501aa1bac259810705360d5c288852f27b609e404b93590bfa0cc4000817712c903de075958301ee001407595830eb603cc2c0890712a1041e07980d50b02001438a835700061454335825510620a34abd41018bf613bc1f3873e81f3085414f8aad151e3dd47bc82e31ef903561e680f9000a04040798357000605641a380d504320ef2082c447012d03561ab871508da1bc2065c0cb0bce0d0c06a877e820303e407983cd000a1c541ab800302b220c4112957a8197032ca1840f9800a0d5c38a80f90de103eeaba873c81f318ec07940f7811a1602079d27f000903ae1e683c7000a1c541ab902701d61bac3d440eb8e2a58cc9b940e5943e2af404c8a98800b0f1c00240dbab4a0e8a06ccb47165a235c59440c998f233042308ca0815f5944b19821e813f027c67e869d164d027e34b8695162900161e78004807f000c1d1950d013d0016002803f00064cc49ac85e3019100fe001803f000a1c4c00180af245e0c84ac1866a81930fac1909651007d02fe1948b06817334fc5418d630f5e283a053c23f166d001600183a3000a04e2040c2c702a90016002871101ee5942034c0030cdd00161e680030cd60014034836f01010236944810081030d741ad86ed0dd21bbc0018641085210843bb876f20b619b404880d11d9616841dc4069800a0dbc002835d0dda1bbc001865900a2190406496270083100405a40218e4e1c8c2488c2e800b000c0108069000a01041d08cb5156a307c6448727017d010609c875d008204541d28b8f10fe1c9c45c4041955e2aac35a8aa8800b01a40108041000a04b40288081027214745e98cbb192e307c644848f198102063ae808c80d3000c1d18005008200840a0805100d204e43ae829080d30854b0288dd028604f4001877b06e61f34415864108ae44cc21180b501721d3439c895a8043000c33580d900a201040028081004204e40538b070d2201a2053c1391981008630b80a700420594341849f2b3e09dc16b40818082020206cc041000a000c0408373105619aa020c07f000a000c0208373007e20ac001861702ca1a0424f866d0b02182c06bc1ed0176486c16c40418082001430b86d5014e1a0c18287412c7a0dcc0b240bf817e2c1a040c081019103168fb80c4819b1a5c34a8af6819304e40d140c58c7e12ba05fcbd31976325c60f83550e1a183ca729418817b2b3c07a8ac881730a3cb0d82310d05029e34286810dca03da046c6172b0649cc046847b014d02d6a5b8480814f033427f959e811b4b748da82d681030fbc37286830d020c143a084cf2bfa179c01780dd05ad01fe001866a80f31c943938aea80d328ac6508c8914d2325c60f8cab05ea1bdc22c4005800601e4002837500fe01a4040803f02b208543ae874d146a177c0d2808d0db615fc74880ea811b056452c408186ea01a4001825504c200fc939874d01b25894040823480d3000c2e4806902b20234a1685692bda158a046c6d5099615ca034c0690b92070c2cd808d11221602046c6d5059e15cca1384f32b7d01fe1ba807f000608e41d181152c02222a03fc375000601e4002807f003e0234946803e811b0e8c44588b304960234520407f800600fc1ba800300f200140e185c924e201fc252409f8006568a046c4670d2e2bda03fc63f251d01e604880270032023c06380d1261a0a3c10890e7126222b415088a880e728bc1768a5080db2c9434e8691279a342a035c37b163e1a545a540658d3a1a5c4f1400580060dd40028051007e000c010866a80b31b1c17d92df095e015c152402184aa185cac18021045a139a00fc25504c221d2002c003007e001400183750fca518c01681710c32007ca0a868304c64b742c093db04e2256a028c0030cd900160028041800600fe09c83a2800b000c1ba80050c2e18941328057009e00fc20184de807f000c333400580060dd4002866d0043137c27486832b3e4b72007c95106e90016113868280070f1c1e78003007e003c002893b00420d5c38b828329ae05a432f83cd000a23fc020843d0e2e0a0c1f694d702d610342e0866101c602c4820810d06925734028404182861e9201fc021001e000c1ab828329ae05ac1e68005079e49fc127825911fe12a406388e311f6246c4ab82111d3d000e001800f2cfe0f341e78065000a00fc02c8371008101661e78059000a01941e6803f807e0084001866100d628ac0c54065800645b40074059807e003c0028059196a330407a84131c51017e1ba80bd0de1016600783cd0006008438b861d0a1629c2020c003001e0084002850f027a050c9f7893b0fa5003e010805900be003c001828306ae535c38c839303ea05bcac7851f1501003e007835700420a0ca6b8711072607d432f8005079a017c02c84b3096a0f3c306861d24fe14740b386610472049c59b80c4801f0f340108661000a003c0328b9d0a3a00fc65a82e91911003e1e783cd00be0164093805f0a220084388800f08d2237401f8059027a050c0a080410ede11c4148400f80be0164007802080cb1934010405f80b20084002805f000617940b983570e320a0ca6b83932af606b40fa802d024a12cc1f892690c3a03840cb85830cee330202fc0051456) (q (ReplayFast.packedGroup 6 0x402c833b0072050c09e835726ae20ac15e4059800a000401c871506ae000c1a5931d00b202cc335405986ae4d5c31287b080730f34000807d01e608e4b3f803900b201cc0148cb480e730e41c1830880b30014000800302b20f04418826f263a1fcc02c4039800200141e080892cfe06a4079803900e6031c999821122da02ac467891b1292238c4a7818d12a502aeb40808f1d22237c47083bf11a5022601c8585010b45b4000407d800a00e400080f3047201f4044967f07ee0212044c07d01e6001400080ab00e602248b6926c8157130c98f81690fed02260798005000201ccb408906810b02dc18a814c80fb001403e800080e70d5c3fb807305f101f638a8357037a0e5a01cc3cd007101ce38a808902d206a41f4839a80730004287800506ae4d5c00180f3045600e4132806f824654aa01cc0010a1e00141ab93570c7a14f2000c3c700020dcc002806f1062000438a8357000600e4518827700e60a34998865d07d208641e682d72ca2193c32a86f1107a44cc2c08097209a00642b4802114aa1fcc03840218cba025c1d093590b4a28c409689211a2a01c426986c50ff20b6c01d802122ce2712039c3cd019e000401c8277000a1c541ab8073000a15fc000871506ae000c89980f92292021201cc00500de20c4000871506ae000c09e814300fa20ac1e6837f068e0ef41f480ab00fe4d6401c80ca81570f3400283570e2a0dfc0018ecb00620a1c335407d8002001438a835700fa07ac05c85bf01560a1c3d883cd120d02e6000800506ae1c54037807d03d604f4418800301560a34013802f216614c429983cd13aa02e405f83e901961cea05fc357077902e6418871500061e54757913302161d8408240ab800a0d5c38a8001027a55ea03ec143027a067c1e683ee80df00041b983cd000a1c54000806f015601f406a835701e204b407b80030afe126c1a280b90936008489c86d30e020fec63e40b9956a147406c80b908fa08fc05f8fa481ef00143ad8001000a01f41ab871500de02ac07880d51462413437880b1085d03c6518861d065e5192067c005019e000203ec3cd00fa02ac0378001025a000c1a2965f204e594458d80f10afe3aac54780eb01b103c600283570e2a02ac03e800100de28c43ad904d224d03ae1d7898480fb0f3403e40d58c2a034e52a864080fb0014055800100de09dc38a835700060d1403980d30afe03e403e94d681a71e5425a94d680e70b5c8428072819f1c541ab8795010901ce039839a8167185c52a816481570014000806f04ee1c541ab800301560a34aba80dd096a0e52055c0010006001438a83570156047c08c820a8157001438a83572af501be1e6806e80e7037425a406f80d20014059821500de000409e871506ae033c03985bf2576185428885330156034c33a87a901a20ab40b7803b117e22bc46688a9118a240445b40d3800204f4002835700de033c03992bb0a664bd2067d65d00ea387447640738002050c09e80050e2a0d5c039819f03d501ce000813d000a1c541ab800300e61bc428980cf0cea034c3d440cf800200141ab871500e61bc4183864080e700140398000816701a4000800506ae01443ad92bb060e18541b9864081575a0433a816480df01bc2c1409191ba241a046c003239101ce00187fe80df00141ab80010a62000c03792bb0cdd01be0008003027a00143ca816f0a621c541ab820a80030f1c1e680008053545c660400180de000406a86eb01d6001438a8357000600a44188683039604549ac933101665a6c1f4828701e6032c3e684710cba0994a30804f095900a6001866f01aa01bc01480f300e600a407580d50dd601bc341808d000603cc13093db042a000461c8091005a04a409284bf01e23a440558007019e121c31f84a681e325b44b7897112ce1a2ca9c409181d60354375806f00a21a0c046800501e6098438a83570a4205d418782eb095a01ba039d26d038500a606a800100de00143ad87950216174c07586eb00a21a0c3c9969b00d20234039802500521482039c4ef00461d94305406f879a03ac06a81152ca2000437580050e2a0d5c03793592662407c1f484b300e6024410a80b301e60ab411c8a35280e3a444b4951712d902ce9ac816128e9024606a800500061d6c07b4073800a035403780010dd61c5493f835700061ea48ca80570a7d01be08a865d00de001410a800101aa1bac38a800301e628d413080b30386024403940b381d6035408a965100de02cc001800501e6098451a8b1b00021bac38a835709fa4f6c90885cd1872085438a835722721c043d481f30caa3a440388a6c816703540a980b30a2214540d58513000a01bc10a80010dd61c54001927f0cea01ce06380d121ce12cc7489407115101be00280d5022a1bac3ad865d00de041c51a823901d60454b288b1b000600141a280010eb630e438a81f301e22ad46628cc1017e3bf46ea8eb31ebe1cac0da87b700e503c607580d5022a594458d80050e2a1bac3ca84b300021d6c61c850706ae1bcc3d482ad02164f542d2888d2272423c38080f113ba162a083c0050e2a0d5c083406f822a197414d800101aa144c28a80f30cea031c0374115800a0354375871506ae000c41880f3044a1ea2083c19920f2190207bc0f30fca1f12000c583079a03cc06a80f70002160400187e50dd6) (ReplayFast.packedGroup 6 0x934039809e81570014045c6632a9901ee1d58ad280c31a041d48742807305942098005008200e41e983e500f6198c030800500720f4c03d866300820f941af81650c2e104c38d86f10a0e02d443e8815010901ee0028a9c8073185c0b28041000a55343318039015641e4a758413153e01ec06e81a52b3a018201cc00500825534331816520f2185c1af808b0e2a0db401c408b882601841af871b26aa1bc40be848b03a602ea01cc08b007101862be871f10fa205404286d900c1030628784230ffa02fe2158423134102f6048928e8177181c2a7860a81730d8420e40b7921207bc287857901861ff40a240b5a68e42b43f040b392fe3c4a058c71b29d216e2039c073018214b2055c08b008d025665e8c7b18d227d464c409381262b7c34e8b8281271a5434b8ad48123030c3ee4073813e1a5434b8a252bb62b52030d139013e01cc83d8060811f13ac6d88de308aa379200bc881002d01860308d04810b149c04f8b01191501ce34b852d20f628a409b8ad880db219442c4061813e1a74513404782ca53ac0234041800a50ba01fd233227a053a002c3cd079e001201dd3550c321de201bc08f01260e12002c03f00e6001438c80d524fd00161e38003000a190430c86eb02ca01cc01f803b273e01f402080610b0a1ff405c8147009a01842c29347110a20e421784af098a134c2d28b010bea00da030c40309ea267c07f801b0e8900ee00281650c820004627807300fa1bf49a3887d102a01040428061246602e40968755227200ec4478b25082a01b2042c041007e01cc048800502ca000c320807d010a4d1c43e88150dfa18640008c4f0b0a02d491191390076223c592841524fe04b4036c905162e1a446854041800a00fc00186410ffe02e2002c005007e025403e80b70dfa01cc1ab934710fa20540208421085202e40a3811f0ffa02cc2c240418002313c209800320f2010403685172c4d01b689c803b80da2c949e68b170d1e2cc2002c03f012a01f405b86fd0002313c001937d00e6160405884290172051c08c812d000602ac10a803b000a261205cd27f007d02de0428090816710a427a80ff0c7212ac9aa8110815713d493c80bb04e2423416c409580064df40488073007e49fc30b80b304ee1c6c403806f0b020a7a048c09102ca0252048c091012b000400180ab0dfa20a404a91388163572c93f40ab800600044148a9b15a20efc5664091882600fc03986170122104c039803f24fe04b4001934710fa20542968aaa81230d5c000800315822b34856887d102a4f3483d8ac726aa2b12042c3af1396272418b89cc80e701ccaea8143027a059441586410ef60f1c0484073878e01cc01f87190c2a20ac1ab88ab24fd01ce01f842300fa1c8441583570de601cc93f87dd010a02ac1d789c3137a272c3f589c881571c841a7809580060082039c03f000620ac1ab80012d0219b493f813d0a660654ac1807326121512039d27300e61b1cac4937680fb0004001807d156d021631c935680fb00041d789d080e740cc939406fab22560a02ccb8f1601011eac1927305ae03849bb40398c2e0662000c3cf000100de57e8691194d008654786911561001638f913910fa1a4440a892680030f1c1e68005000200e402c803700e6000ca8f8039000a000402c8047204e594401b807326620864a9a821507820a2438a83570006193c32a957126ae295404b91330b0a141c03880210076230c3f94037800a1c54000803900b2011cb3f81f326620864a9a821505120d5c098800301e60ab4498864f0cba4de49ab809728c25aac0278036808f0f34000967f00de15340018005068a00e402c828900021704042821500fa011c02680950032043c0a5409580de01f40268001000a0d5c01c813100b2409cb2880551b36021427e407d800a00e402c806f00fa1c54044c64f107901f60028059007200041ab864f26ad01ce38a83570c2a250441e8a5504c21902037c06900de001401c800106ae4aec28b851b035603cc2de916d01a2031c108808f00e501be01c800101e60f340374059879a0164000800506ae00e438a953526b201f43758615011a014c02b80950b0a1c549ac807d0c2a1bac0468057009e025c00193db2a6a20c41ab94010112454403840958e2a45fc29d40738b0a3a4446c406f800a1c541ab80031282143c046814300dd01661e6807300b2001401c80010e2a0d5c00180f304ee02541e088310b8254d49ac82d70bb25944a3580970b0a44cc0589401016e01c4b2f86c50111025600180590cdd01f6ab88561293d01ce1e68005000200e41ab93570c42143c538805902621c54001846901e6050c3d8808f012a031c98f959721ce241c25684130a6a01cc4ab89fb017901ce047807d1d56239202cc001000a0d5c01c89410c2a1c5406980f280730014001803900b242f49b94059800a016401c8715000603cc13b80fa80b3000c01c8001000a1c541ab9357046203ea01cc03906e60f3401c807300b2001400080510b8220c41e0871506ae02acb3f946b016f0d5c1cb8169028e006402a82b8815701cc01c8059010a0014b2f8a310002170441883c1025a1c541ab80032cfe30e41cb816927f2051c00c805501c616142248089021a01c4447820318cd022610a829d155a060a039c3cd00e601fa03ec3af139603d44e34073800a)))) (q (q (ReplayFast.packedGroup 6 0x2ec04780bd00460f0c34d84a10dea024458095ff1336495c11c820500b202bc07380b90e4a1bfc049926a815f176491a82f308be28e4a2182c725062d4a049d4ef0fd9023e0478061903a008c030408f811e039c39280bb0a1e008c1e1869b2a9a1bd45809257012221c421f91390126210c3f686d1224a18bcb3480af0aa2499c2098b531472018c163813b28861e5c018845f088a27b2048c69b0121023e01183c30d3602ec37a9403011e2c04aff912524ae090c06183cb246a2d4c51c845f058e50da061c50f24ce49f407b819b02b902ee05e80230176085425083c30d3657fc121899b018608142c18dca8177008c05d80f3903a01861e1869b2cf6018205dc02307960f0c34d80bb051657fc12180c281775534082871501f61cb428880bb01e6449205dc629017503ce933858301e504160119257287e21f45bb83c280f701ec54741018e3e21f43da9685273a2da205fc6290cc9005e15380168087010c05f40df9036202206cc7950e2a040205fc3f11aee037c0894023879a2a7400a83d100061bd4a618587017e1984178869301b20414011849324ad008e38c829b0f2a1e4c04d80e309de028c01185692489041600194c3017a0414083cb0124ad0416b34809b106e4cfca9c8a5a81b3023c89240bf8c52199408380d9020e000c3f6860f0c52199419e89992986128410a8583017a1c7c43e8883110a20544278839020a042c05f881d08325164aed880f0a59042e13582b50c9610ec52d8e2b08aa17e205fc58300da112c92b87ed017e042c1e480f0821707fc2f290092bba3f02082c5870e2a20c4082410780061fb43078059224a08e434c8364817f266438f80bf10f503860709452817f02fc346881f204226646318cc3194e324c65c87350b6210ec1ea95290a950416363873d0e7607e43f940ff87ca507207dc02b06c209ecabd40f98d8e170498e85ce81ef067423940af88e61934b2887110a1e08cc93387710e2e02bc2aa867881e701b43b840f188ea599a063c0c72655036627a949c81ab13d423a84ab05fa1b1a006c00d0341034e28882d320fd032e2c184b080f31bd442c8edf025e090c03c405980120164065800301a32abc1d789c68197002402c86b8813b00541e940598196027402c40cfaa1e2aa202cc3cd0002016463d40cb813a4492063c367166d030ea9c8b5e817302e489c40bda9322d8a04ec09d001202ee05d808f012d02ee0478c6881731c9407340b38f2a1c5439d93730ba61f22055c41b0a55027e1f994c2813b1a64580409b8e2a0a0c17740958c3a1df2049cb59011f1a640474091848657fa047c11d082e0a5a046c5790381022e0168832810b188405c40738cc60bfa036c5130971012e029875e808f023413440418c2e027201ec719063d00ee09d856e80731444048803d0179002600480050cbe5532004c00907a20014aa691250fda1bfc331803902ca500c17884b70d3e28e201cc041001201b4002954d0cc6011ca0184130fda1bfc892871f11061fd43a88039018601cc02540398fda1bfc215858708461dac049803b0071011e002806d08260104aa685870cc6019404f925728064d1c44187510fea1fb4892804b008e01ce4fa948080db01cc0b280050de6553440e91250fda198c37f80850e3e21f4a01841500d901ce00483d1001255dc0028413103a024c030404b96be01cc5ac40098082001437980092a9a44942c3804b00ca02ac04287ed0dfe42b443e8039044602cc05d8c1d106e119a025c0052a9a495c37e804b017e198c042404b800a495c390804b2a9a00240208165013e198c209808f0525012e00285872a9a002402080b71332012c032875b193e198c042913880cb1c540b286170856108c3b5833f0a2a1bc2025c0050082002405b899924ae019405f804b01090196580816508260014aa686630082002405b899928061c7c44187f5224a022c0324093a24a024c34a9480811f266438f8885107221ec81088830fea0194047809b0129030e6498c95192231b41ed8c58817f44e458087231985012e4cc871f0cc6220ca249485109e012a05dc3e506be1c543e6840f2b1e56a205ac43b1d8102ce19d85d92505027eb408165102202fa025c68f04a6012a04dc69518de53fc639409580ca32a4632867b18ed023e04a8cc6811701cca4089f50ff501ce5b58b5b13ea2d9a023cc95192231b40328ba6801300140048073011602144cc80468117001403989990012198ca24872322721a3ca5c4085810a1d2c65f40858d2a1a2c63a40618de601b443e871f0d9e5382004c00500e6266400483c90116021403091390e4e303a042c00500e62664045816508260212036c81500d9021638f887d102a1bcc83d85270db2019442c4073802a0022032cc950d2a31b2030cc870d2a31aa025cc930d1e31b2004c009000a02ac58d881d00961c8c51f8490809744e44ba86ff04d9011e89c871f0e4621f45b4881514ca29dc4934039993e44e2004c039000a022c039861702ca010404d94eb20f213f42c2800900c20f9c1f282d7008e1dd4a05804b011e0d3a030c0050072022c00485850c2e026c0398149042a16a40208061069e372c6de8dcd12be36fa004c58509fa052404983ad0012019405940618e2a185ca05804706be01843784073800a059420980ab016a21f440a80850db2) (q (ReplayFast.packedGroup 6 0xe60018cc1013a495c355870b183e18a40408038806f000c92b8c971976307c01b8ca10b6e1434a61808f094206442c68b3b2149023e001925707a22c1c85287b3104100de0018cbb183e1c9c28880370122023c89240918006027a01bd25719761bd46628693006e037c89284dd2985009600c8c97001a009404d875b012102863308cc4812300640018ca10a1a3304006879305361e540718c1f014213bc04884a103221a3439386f5111a0fe407a908f0b4a104c2c8860708be03f2048c7950f2613bc14d809101c502860018ca10a1a330460f86f5224a02843e584a0814332842308c1f07a20ccc58340258032000c64b80251982198404ec68d24ae1c1c37a8cc50d4227a4591845f0b4a16dc32940258032000c64b92570e0e0a0c38c8c1f0e4e003437a86610c3a00946628ca10d2621c42db850d292e208c1ea839102a2196a048c0a1120500e658383d1298600e441284f50121023e27a847501aa071c1e940378a22495c93894c30b4a10ec196402585061c6430e966b0dde009406e85cb06261f8c2ce40258c3a0a0c38c84b307220fc493481d501c1003600c808f19760034012809d006e0f9438d873c806f32ec05c8003191200dca61409d8032325c644802b0e16183c00c80030dea495c04e80b98d36535204ec72101e62db2012c01900060094660800d191226c4a61407b997633142c480f0804b01ec012801900060034644808f1976183ca6180b9083220c407c967f078232843f993cd08c6449203dc0250e2a0064001800d011e32ec64b8c892986106405d40258032023c0068025007732ec0018c892986040401b4025800632ec6448cab192e01eca61400d804a0034015c715003b0f9439e400d804a03fc00c8003011e32ec65586f524ae1c84382801d26c600ec89294c3001a330434686ab01d200ac591400d8006530c28792570e4232ec65586290c460034082403b8032000c0478cbb24ae1c8404f402b910e328200ec0030032023c01280c7003a00ac07d86e70796032a012c0ff0032000c0478cbb0076030c1e088312986000c60f87270b82038c1f9912502561fcc00a809d004a42ba061c0190006023c65d92570e0a0b2c65586f52986030c660868d0d5603a459189e90f763282061c0030032023c65d82cb29860fcc8929257007632ac0618105994203a4080c69b01e3005458340e98b561c1430786f510e221645048b371646442442688350d5e1ac494b916703ae138c22889351272444432591290bd9030e287801524e249f406184730bb6383c0d292330b72006c0214063839a018a01dc0190006023c01d871501f6031e64b8cbb1956530c0639125082e119407440c7992e32eca61843b0b06024c0368215089605ec7c5403b8032000c04792571956325c2d885c3059632eca61858307e610ec892806d018e112c346900919821794288812701e24a2c933803a818f0b2c37a8a0908262db429b8507018d030e00a80c281ff023c05f409380da1dc4213813f0a7d023e330809300060064662808f2cd2495c39080f7a98603dc64440b9998a02e4a6140938cc2024c00c800319561bd4662869329861384047835f2cd229c492b94f719821a84992408f8006530c00c8cc51956000c14a8019139e2db427086930dea24d449c8c1f0e4e088c99286c3267e20d4b05830b041208040c2808f2191024e33080190006331434982830e32530c2c1809306be59a4a71957b24ae049408c87210a722462049c0032986006466280930173322460f872701ed024e00185830e3203ec14180930a4614dc29c80af01720512057c363023202ba05cc4d50ee20ffc32d409380361f0c377957a812317dc425402f8dea00bc5bd8ae117662ea420c869b012500be048869b005d02465898b2d168610642849405017100be017841909d633d466f8ceb0b861424063402f8dea00bc3908091169d01ee20c807a81ef1a4c4d340918486024201bc4190dea00dc07b8a08817710ec385908b0b4a1cea03dc60f0a12501483d80bb1032206c03d8bb281ef1c845d940c78c1e031a079c50906d2117206fc7210d464c9205cd07b0c1e02e205dc705087616c484540b99032206c03dc84500f5024629286d70db233c431a407b8dea18bc319872906ce1b8a01bc02f22f61b6406f8846805f1bd4a58836b0a49004600894f90939009e38a80fe804b104c07a8629004a1332011c02700461bd443b8845004e4aa40178b1f082e2c4a013c6f5004e28245a1402f848618ac5c2934d16f5009e37a850314122ea2012c51d0121008e67584171a3d00663148023005e009c00c80250172099401b954d00b3485493f40378c52008c0178019004e02e4132807b24fe565c02c95b90a6a00da03dc02f0c52008c05c807b0d3608f4aff40b9805e000c2c340af8506535a048c50316d1023e12186f50dbd00be017807d0e42000c011939b0dea023c1d7902b151d023e37a902b130901e638a83e5066d00beaa68023011e00bc03c80f30e3607bc484814506c605a41cb8283016d01e6047802307861a6c0488b0116be495c380875b01710186a6b81192af500be030808f015e45b492b86fd09a2104c484813b03de143c38d802307861a6c9a3810110fa05742b8802f06be163c03c40af80460f0c0488b5f2b8a21f43d983cb16a5024e3908a08811f) (ReplayFast.packedGroup 6 0x3349468018803b00a401d865f03622db465d86f909c200ec00e804306be0f94013826b00aa1a7c9418cc10c2e02c2021c6f909c2010c28e80472649010e37c84e1160e010c0c7932480871cb41bb86a70d4a560c16080430bb20122021c6f914561cac36187d50656307c49a8939194249548eb819322a5007638a8043003a013c023c69f1981010e01d87150c2e010c1af83e5072a1bc494192730b2a011a02ad3250d7e1b5c36794fa808f4a0c93984cf10b5010e02180470b4a0122027c4e1264a1afc36b87270d9e21ac61a884d28b9012630b87152b064a2cab790270b4609440b287432c66421428894ea808f13840c791668087138464b82cd194100ee0068cb48053003465a865f001a32d42708029007600fe37c8b6c80531aec34b806b173a2d3c5a1861700524a2c2d58afa807732ec01d8cc8807b0b2c0fe94f706be185c9aa403b89c2037a01bc06d00ea20b4b2e402d8d2e2c02015c00d18bd00a62fa88a528d1006e00d802d02d2146c021878080330d345818697197d003600c893b00ce0f3c03383cd005201ec38c805f00ce0d5c00680190c5200ac1e394d1006e08e401d803f009e015c04985170b8a5674919803d0aed00fe38c83572d56011c04694d68077019c1ab83c5003200041e3861d2ae2023426c85b900ba0ab4aa08080806f0064006806706ae017c03d802900562c1ca68927f006e0124026805500762ad46cd8cc1047e022c644403b86ae0f1c38c86ad0b8a4d54ace803b0cae00fa024c07b00ce0d5c02f8029005649fc13b8a79028e02140b495d8806f18a4006806700be01ec014802b24fe09dc00c8357160e53441e3871900021874254957103ba29540268ab5011a08fc64485b90122562c63c841b006d00ae1ab839c8053019c1e78067079a00640338001011e53dc03d871900be0d5c0068629160e059c0148089198208fc644802b02b255ec0249195009e02440454093991233046cd808b8b2e31e2015c019001a019c00094f70c52059c0448c89160e08fc660871906ae0f1c93f812d00c228c414480850036013402a808b0a021bc4283802b0123100c337408b991233045c88d9b005700ac63c408992f6022c50f408580ce49fc38c808880530064047807b0e32019c1ab83c70476021411c8028810b0d5c93f80850b7e1ec2047c067079a019c1ab807b0e3218743d483c7048d0236375835702d6556c204408b95861ebc55f407b801a18a4335405f80ce0f3403383cf01161c6c033800106ae006403d808d011e0f1c1e282cb160e1a6c02f8517139e29a46448c1f194204cc076408f847229c4014408d847200640338001078e0b2c583869b023501ee00c808b0e36019c1ab800d078e49fc03d87a704ee2ad4583823f2a2e330433c96510caa42141c9407b80ce49fc096801900020f1c165800d011a2ad4583869b047e01ea046c01900ce00041e382cb24fe022c38d8357001a18a409e850f02864d5c2b8860d02ce2ad40538b068117019c1e780670002006437a8b070d360234165808a811b0f1c033408b9956332464b817b295d00be0178ab4810324c44e740618e32018203dc6f5166e21c436e860f102e14a46a24067801a5532022d57b217a08941ca80dd02dd00ee1e386e0807338841548f72806f3e8c1548e34805f00bc50a80671c5d00be1518299054e38f2006c0030b0e0032012c36104f608a411980448047213424e400d801a00948b6802280573d640554023801a00640118c89004a00ac330803a8057000c92b8721005600640018cc1198a1a4c37a887110864d4ca61402b8032000c662872129861a4c37a841900562d24650402ba4464a4c22f916522490096006802500561c543ca808e80570064001802b1976325c0118c8924ae00bc66094c30e164d4c9528824805f000c92b8019005632ec64b8023191200bc65085b70e16530c21d8440805f0064006800300463224012802b24ae1c8465d94c307e600bc06a912480571984012c0bf0032008c0128cc10032000c6448c970a123a04a614025803233140158c1f0e4e0092015c61d0e320a0c1af87a8804b006400180f70047003400180190c52008c484802519820234650802b0cc200dc60f936307960b5201bc00322da495c00c8cbb0d56134420980b70be6154c1db9125058e117c27a80a9160d00ae00c8003004600340128cc122da495c0f789090af201ec00c8003198a1a84308850f015e530c0a2892f224a15440494025801a008c0f789090af20094330808b02ba16d45d84025801a008c2688413000645b492b8579003233140128cbb0c1e1c143518937107e4084424944f28d24ec418183d50b4a113a012c023001a07bc2878283012a1874222949e8047009401580250032000c64b800d0dea495c3838037197600e41e48b070d36008c66086ab0102000c92b86ab0e0e000c0f485a50e62228442688252985008e00183c9160e1a6c65d92570e42325c37a86292986008c27a80d319425334852402380062c1c34d92570e42008a01cc0250006495c05f80378032325c383835f0e320a0c52194e32cd60f541f184b50dd6187429e8cc108260284350822f0e6500960068019004a00dc38a87950072023e4188eaf0f220b640714039804a02fa01bc003192e32ec38586f524ae00dc660868d0d5600e4040c1091941))) (q (ReplayFast.packedGroup 6 0xd5c8998011072e0e4c0b59141005d00460048007002a005c1e380010036002c0019133079a001458383cf2612004413b8147051a013418d827105ca2ad415380390312273a008c00b0e360d5c001850f26ae050c8598010802f002c001805304aa004417c400b86ae000c1ba825504c200441a84007800e003432e800a801f000c9cf400b80120d5c003800b00c2003c14386150e324aecaa188f100260f3c0018043028d004e1e78a5480170024000800f000e00241ab86150e321ea4378837504c2095429183cf079a160400b835706ea09841e383cf0c2a0f3438c863f0592004c187800a80270d5c1ba86f1038609841e383cf079a19d46cd81b7004d003e0348008801b003400480030025001e00483cf000e00241b98007001200540078003003229acae5864080330f34b2f80050006050c53580830c8214d4a9e8019003e273c65d95c9192d006655d8acb1586039405a400f80120054003882b000a000c535864126fa10a42c0866d00b2046400784f501ae49e2007c21502bd001e003800906ae00541ba826104aa0f34007879d00a2007400bc0090006005c03e9347019e2c0443e869d102a03ac5488a9329e62a5200bc00900060d5c1ba93db146a2c1c6448c79139e4f5400f8a69002e105404c92111d7d005e004800300020d5c1e382cb160e00641ba93db146a563c1c78017053a09c42459196803b28ec93c94e70189003e007858080332af434e8088801f00241ab800f0029005e55a82a114d1001e004801500320d5c1ba826104aa0f1c00083cd0006005c372857f0cda4f6c31f800727aa26ec9ed857f003a00841c8829d07aa2ab44be8979254625da010c807139627444e489cf13821aac0f140078c7e19b49ed838f000e007e2ff8c66800f15fc003801d053a313c55a8021069d0076ac486c513ed001e10a806f08160a740388aad000e060a00bc35706ea18ec0018357002e0dd200cc357003e0dd200bc0450f5242f4013401580fe0022009c0d119690026004954c80231bac30c871b0ed6200401840098026005400486630052011c004c0130032095c00b80090cbe530c01582f7224a325c26e843b002201cc00e841301de3222008c2f7224a13740088cc0803b449417b86950026095c004865f0056019492b803f01bd005e00983d1004a006400982f72986197c12b84a1004616040a4801d0e2a1e541e485690e7603ec0d4805b0ba60cd400b82df0602028c41880e2802f1c543ca848905c2185c0598041096613dc7488077006a293c53793d5002e397435e8e60803b197c17b92570e4200b400e943f1472207443e868b1d4500b632f802b05ee495c351861700e64a2c20983c9005a50fc07393bf103900b62508c97183e37f4650402790761bc2011c02505ee004c32f802b04ae0f7c2128037276e49ec03986ed0dca009c1ea802324ae1e5406c875b095e129c0e48487099e181a013c337004d008ea2794711142325c0118cc080571fb465d402787260e54159811900960512012c01307a2009400c801304ae002410a84fd0b06136c21c40258032197c2c184a1298600dc02780bd13320bc438f881d09c221f44428815107217e452d820511aa266a00cc00d0d95004e00c802522da004c00c800d0d720f0c012954d0cc60bc434b865f0eb6039c392834e804b004c00686b92a9a009433182f0804b004c1e1802d24ad004eaa6803b0cbe004c00c916d0076198c00c803b002600f46628b071976530c92b8697004a449426e802728a2037a013c57901821342012ccc51976495c58385410be20094a288c890d461c1434b88771126037c59189450ea2206c27284d716da24d449c89cf03ca1b0409a8327005500962bc8032802700ec331803b0cbe2db400c803b002633140128c971912142465d870b2986160421d89cf15ca2064409884f103e12742a48cc1030205fc0598a0b1cb2040c7c540258026495c64b8b07198a1a5c6448cbb0d461c8428494c30b0210ec01294fd2249009680596132a3a0122009c03b0cc62db401d865f0032331401d94c31976325c385843b00261c5407d8b070df2273c01383cb183e0d4c02a912509ba00943938cbb0e16331434b875b198203246508613058e1434a2d4025803200eca618c9700ca009411c825d0c7e1dcc650812d0a1a0c443e387c10fea207cae1845a80ab00dc21280d9095e0294031402780760f4c03c8027055e0192009c03b052a0ddc64b94c324ae33145838cbb280a1a5c35187210df24c944a28b2310ee134c26e81e50b6e213c42b912500263284212907f198100ae4829524803b160456b8149010e3c5a00cc01d00320eca009c381002601543d090ca803b006402b801d0cc6025a00ec01d003200ac32f8c610dfe13ac63294df15e9015e0158663003231a400e801918ca00b457a402b803200aa02ac20f00260b0c1ee401d98ce0066aa680190cc6003435c801c80330064178801c809354f4253401d803a0122012c5110e2a185c01287cd0b5a282c1b1876b14ea02b2027c585042a2b5c0a4817b1de9012655a8019198a011e00685428087014c9cf401d852a553200cc019017a32ac00cd54d003a006434b83c28033006401480430dfe197c3f64043a0fa16949419139106e01241454029801a1ae200cc4e10d76041c34b821b161214142d58afb0d76) (q (ReplayFast.packedGroup 1 0xc45e893b075e23aa002c58700030004003871b00120d5c006865d0c2a250417c927f0026003a000c009000600540038017000a00041e3800b0e36) (ReplayFast.packedGroup 0 0xa000c00080da800b0e7c000c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37370 : (runProg 6 (evenMask 217) (s37370,get4 s37370 0) p37370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h64 h76 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s37370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7808 u44 44),(R u1 Z4 1)⟩,⟨Z765,(R (R Z4881 u76 76) u124 124),Z765,Z765⟩,⟨(R u65 Z1692 65),(R Z5504 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩⟩,⟨⟨(R Z190 u100 100),Z3861,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z950,Z5044,Z950,Z950⟩,⟨Z1920,(R (R Z5611 u32 32) u96 96),Z1920,Z1920⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6901,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4272,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),(R (R Z5242 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2079 u100 100),Z5716,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3021 57),Z7138,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4769 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1358,Z5369,Z1358,Z1358⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5833 u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4921,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5520 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6779,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R u28 Z978 28),Z5098,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1954,Z1954⟩,⟨Z2827,Z6937,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4428 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5267,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z5746,Z2131,Z2131⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7198 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z641,(R Z4793 u76 76),Z641,Z641⟩,⟨(R u28 Z1398 28),Z5402,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5860 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,(R Z7508 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,Z4949,Z879,Z879⟩,⟨Z1790,Z5574,Z1790,Z1790⟩,⟨(R (R Z2611 u118 118) u122 122),Z6818,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4010 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5156,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7018 u44 44),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z485,(R Z4500 u100 100),Z485,Z485⟩,⟨Z1227,Z5302,Z1227,Z1227⟩,⟨Z2189,Z5778,Z2189,Z2189⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7278,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z679,(R (R (R Z4829 u32 32) u76 76) u96 96),Z679,Z679⟩,⟨Z1485,(R (R Z5432 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2426,Z6175,Z2426,Z2426⟩,⟨Z3563,(R Z7627 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R (R Z4985 u32 32) u96 96),Z910,Z910⟩,⟨Z1879,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1879,Z1879⟩,⟨(R u116 Z2699 116),(R (R Z6880 u44 44) u119 119),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5206 u124 124),Z1076,Z1076⟩,⟨Z2047,(R Z5681 u100 100),Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7060,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,(R Z4736 u76 76),Z518,Z518⟩,⟨(R u121 Z1276 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z5804,Z2226,Z2226⟩,⟨Z3372,Z7362,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,Z5459,Z1579,Z1579⟩,⟨Z2444,Z6611,Z2444,Z2444⟩,⟨Z3620,Z7769,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7827 u44 44),(R u1 Z12 1)⟩,⟨Z776,(R Z4888 u76 76),Z776,Z776⟩,⟨(R u65 Z1700 65),(R Z5508 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),Z6741,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R Z5052 u124 124),Z961,Z961⟩,⟨Z1924,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1924,Z1924⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6913 u44 44),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4292,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R Z5246 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z5726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z7144 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4774 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1384,Z5376,Z1384,Z1384⟩,⟨Z2310,(R Z5837 u124 124),Z2310,Z2310⟩,⟨Z3452,(R Z7464 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4928,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5541,Z1757,Z1757⟩,⟨Z2560,Z6788,Z2560,Z2560⟩⟩,⟨⟨Z293,(R Z3976 u76 76),Z293,Z293⟩,⟨(R u28 Z987 28),(R (R Z5116 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1973 u118 118),(R (R Z5635 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2833,(R Z6942 u44 44),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4448 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R Z5275 u124 124),Z1195,Z1195⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5752 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 Z3181 62),(R Z7223 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z649,(R (R (R Z4800 u32 32) u76 76) u96 96),Z649,Z649⟩,⟨(R u28 Z1408 28),(R Z5410 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2403,(R Z5868 u124 124),Z2403,Z2403⟩,⟨Z3517,(R Z7535 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,Z4960,Z887,Z887⟩,⟨(R Z1814 u100 100),(R Z5579 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2635 u52 52),Z6848,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4028 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5181 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),(R (R Z7033 u44 44) u119 119),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4584 u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1232 u96 96),Z5309,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2213 u44 44),Z5783,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,Z7294,Z3322,Z3322⟩⟩,⟨⟨Z689,(R (R (R Z4833 u32 32) u76 76) u96 96),Z689,Z689⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5436 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2430,(R Z6333 u44 44),Z2430,Z2430⟩,⟨Z3569,(R Z7656 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R (R (R Z4989 u32 32) u96 96) u124 124),Z915,Z915⟩,⟨Z1897,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1897,Z1897⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6887,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4138 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R (R Z5222 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2053,(R (R Z5696 u100 100) u124 124),Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z7069,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,(R Z4745 u76 76),Z535,Z535⟩,⟨(R u28 Z1291 28),(R (R Z5348 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,Z5810,Z2233,Z2233⟩,⟨Z3382,(R Z7379 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z4862 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1598,(R Z5471 u124 124),Z1598,Z1598⟩,⟨Z2450,Z6713,Z2450,Z2450⟩,⟨Z3645,(R Z7775 u119 119),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R (R Z7850 u44 44) u119 119),(R u1 Z16 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4896 u76 76) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1706,(R (R Z5512 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6755,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z968,(R Z5061 u100 100),Z968,Z968⟩,⟨Z1934,(R (R Z5620 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u62 Z2781 62),Z6921,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,(R Z4364 u124 124),Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5255 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5736 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z7159 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z609,(R Z4780 u76 76),Z609,Z609⟩,⟨(R Z1388 u92 92),(R Z5380 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2320 u46 46),(R Z5850 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3469,(R Z7483 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R Z4939 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R Z5549 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2582 u52 52),Z6794,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z297,(R Z3986 u76 76),Z297,Z297⟩,⟨Z1002,(R (R Z5123 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1977,(R (R Z5639 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2843,(R Z6978 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z452,(R (R Z4456 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1206 u32 32),Z5288,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2166,(R Z5766 u124 124),Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z7260,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z653,(R Z4812 u76 76),Z653,Z653⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨Z2407,(R Z6015 u44 44),Z2407,Z2407⟩,⟨Z3524,(R Z7557 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R Z4977 u124 124),Z894,Z894⟩,⟨Z1819,(R Z5584 u124 124),Z1819,Z1819⟩,⟨(R u116 Z2647 116),(R Z6855 u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4048 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1062,Z5189,Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z5659 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7044,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4645,Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5314 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z5790,Z2217,Z2217⟩,⟨Z3335,Z7300,Z3335,Z3335⟩⟩,⟨⟨Z705,(R (R (R Z4837 u32 32) u76 76) u96 96),Z705,Z705⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5440 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2434,(R Z6477 u44 44),Z2434,Z2434⟩,⟨Z3593,(R Z7682 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨Z938,Z5013,Z938,Z938⟩,⟨Z1902,(R (R Z5602 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2719,Z6892,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),Z4172,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5232,Z1103,Z1103⟩,⟨Z2059,(R Z5704 u100 100),Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7075,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4749 u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u94 Z1320 94),(R Z5352 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2238,(R Z5816 u124 124),Z2238,Z2238⟩,⟨Z3388,(R (R Z7394 u44 44) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4866 u76 76) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u96 96),Z5480,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,⟨Z3653,(R Z7783 u44 44),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z4901 u76 76) u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1726,(R (R Z5516 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z6760 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u28 Z972 28),(R Z5071 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1945 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2789 62),Z6926,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z5262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5741 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z7173,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,(R Z4785 u76 76),Z625,Z625⟩,⟨(R Z1392 u92 92),Z5390,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z5856,Z2336,Z2336⟩,⟨Z3489,Z7492,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨(R u116 Z2589 116),(R Z6802 u44 44),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 Z1009 116),(R Z5134 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u7 Z1987 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R Z7005 u44 44),Z2851,Z2851⟩⟩,⟨⟨Z461,(R (R (R Z4463 u32 32) u96 96) u124 124),Z461,Z461⟩,⟨Z1215,(R Z5296 u124 124),Z1215,Z1215⟩,⟨(R (R Z2185 u110 110) u122 122),Z5773,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3256,Z7267,Z3256,Z3256⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4824 u76 76) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),Z5425,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,Z6043,Z2415,Z2415⟩,⟨Z3545,Z7597,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z904,(R (R Z4981 u32 32) u96 96),Z904,Z904⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5589 u32 32) u96 96) u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2659,(R Z6865 u44 44),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4072 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,Z5199,Z1072,Z1072⟩,⟨Z2038,(R Z5666 u100 100),Z2038,Z2038⟩,⟨(R u57 Z2943 57),(R Z7049 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z506,(R Z4724 u124 124),Z506,Z506⟩,⟨(R u121 Z1268 121),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z5796,Z2222,Z2222⟩,⟨Z3353,Z7309,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,(R Z5449 u100 100),Z1566,Z1566⟩,⟨Z2439,(R Z6585 u44 44),Z2439,Z2439⟩,⟨Z3609,(R Z7704 u119 119),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z166,Z3854,Z166,Z166⟩,⟨Z943,Z5018,Z943,Z943⟩,⟨Z1909,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1909,Z1909⟩,⟨Z2740,Z6896,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z344 7),Z4240,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1113 94),(R (R Z5237 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2072,Z5712,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7103 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z548,(R Z4761 u76 76),Z548,Z548⟩,⟨(R u28 Z1343 28),(R Z5359 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2269,Z5825,Z2269,Z2269⟩,⟨Z3424,(R Z7430 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4874 u76 76) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5497 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6726,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3661,(R Z7791 u44 44),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7812 u44 44),(R u1 Z5 1)⟩,⟨Z769,(R Z4882 u76 76),Z769,Z769⟩,⟨(R u65 Z1694 65),Z5505,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6736,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3862,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z952,(R Z5045 u124 124),Z952,Z952⟩,⟨Z1921,(R (R Z5612 u32 32) u96 96),Z1921,Z1921⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6909,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4274,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R (R Z5243 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z5717,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3022 57),Z7140,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,(R Z4770 u76 76),Z557,Z557⟩,⟨Z1378,Z5370,Z1378,Z1378⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5834,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3443,Z7456,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z4924 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5521 u100 100),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6784,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u28 Z981 28),(R (R Z5102 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,(R (R Z5631 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2830,Z6938,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4434 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7199,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z644,(R Z4794 u76 76),Z644,Z644⟩,⟨(R u28 Z1402 28),Z5404,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2347 u125 125),(R Z5862 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z4951,Z882,Z882⟩,⟨Z1791,(R Z5575 u124 124),Z1791,Z1791⟩,⟨Z2613,Z6833,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R Z4012 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,(R Z5163 u124 124),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R Z5649 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7023 u44 44),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z486,Z4532,Z486,Z486⟩,⟨(R Z1229 u96 96),(R Z5305 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,Z5779,Z2207,Z2207⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7283 u44 44),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1487,(R (R Z5433 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2427,Z6209,Z2427,Z2427⟩,⟨Z3564,(R Z7639 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,(R (R Z4986 u32 32) u96 96),Z911,Z911⟩,⟨Z1893,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1893,Z1893⟩,⟨(R u116 Z2705 116),Z6884,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4116 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R (R Z5209 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2048,(R (R Z5685 u100 100) u124 124),Z2048,Z2048⟩,⟨(R u57 Z2948 57),Z7061,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z519,(R Z4737 u76 76),Z519,Z519⟩,⟨(R u121 Z1277 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z5805 u124 124),Z2228,Z2228⟩,⟨Z3373,(R Z7366 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4856 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5465,Z1591,Z1591⟩,⟨Z2446,(R Z6639 u44 44),Z2446,Z2446⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R (R Z7829 u44 44) u119 119),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R Z4890 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1701 65),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6743,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z964,(R Z5054 u124 124),Z964,Z964⟩,⟨Z1925,(R (R Z5616 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u62 Z2774 62),Z6918,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4300,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R Z5247 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5728,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z7148 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4776 u76 76),Z599,Z599⟩,⟨Z1385,Z5377,Z1385,Z1385⟩,⟨(R Z2316 u46 46),Z5840,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3454,(R Z7470 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4931,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5543,Z1758,Z1758⟩,⟨Z2570,(R Z6789 u44 44),Z2570,Z2570⟩⟩,⟨⟨Z294,(R Z3979 u76 76),Z294,Z294⟩,⟨Z997,(R (R Z5117 u32 32) u96 96),Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5636 u32 32) u96 96) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2836,(R Z6955 u44 44),Z2836,Z2836⟩⟩,⟨⟨Z436,(R (R Z4450 u32 32) u96 96),Z436,Z436⟩,⟨Z1198,Z5282,Z1198,Z1198⟩,⟨(R Z2161 u46 46),Z5756,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7231,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z650,(R Z4802 u76 76),Z650,Z650⟩,⟨(R u28 Z1409 28),Z5411,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,(R Z5869 u124 124),Z2404,Z2404⟩,⟨Z3519,(R Z7538 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z888,Z4965,Z888,Z888⟩,⟨(R Z1815 u100 100),Z5581,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2637 u52 52),Z6849,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4032 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z5185 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5655 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z7037,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4616 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1233 u96 96),(R Z5310 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2214 u44 44),(R Z5784 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3323,Z7295,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z692 94),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5437 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2431,(R Z6335 u44 44),Z2431,Z2431⟩,⟨Z3570,(R Z7659 u119 119),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨Z917,(R (R Z4990 u32 32) u96 96),Z917,Z917⟩,⟨Z1898,(R (R Z5598 u32 32) u96 96),Z1898,Z1898⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z6888,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4140 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1095,Z5227,Z1095,Z1095⟩,⟨Z2054,(R (R Z5700 u100 100) u124 124),Z2054,Z2054⟩,⟨(R u121 Z2961 121),Z7070,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,(R Z4746 u76 76),Z538,Z538⟩,⟨(R u28 Z1302 28),(R (R Z5349 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2235,(R Z5812 u124 124),Z2235,Z2235⟩,⟨Z3384,(R Z7384 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z4863 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z5472,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2451,Z6715,Z2451,Z2451⟩,⟨Z3647,Z7777,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4897 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,(R (R Z5513 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6756,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z5063,Z969,Z969⟩,⟨Z1937,(R (R Z5621 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u62 Z2783 62),Z6923,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z5256 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5738,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3056 121),(R Z7163 u44 44),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z615,(R Z4781 u76 76),Z615,Z615⟩,⟨(R Z1389 u92 92),Z5382,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2321,Z5851,Z2321,Z2321⟩,⟨Z3471,(R (R Z7485 u44 44) u119 119),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z4940 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5550,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2584 u52 52),Z6795,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z298,(R Z3988 u76 76),Z298,Z298⟩,⟨(R u116 Z1003 116),(R (R Z5124 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1981 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R Z6988 u44 44),Z2848,Z2848⟩⟩,⟨⟨Z453,(R (R Z4460 u32 32) u96 96),Z453,Z453⟩,⟨(R Z1207 u32 32),Z5289,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2171,Z5767,Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R Z7261 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4813 u32 32) u76 76) u96 96),Z654,Z654⟩,⟨Z1461,(R Z5417 u124 124),Z1461,Z1461⟩,⟨Z2408,Z6029,Z2408,Z2408⟩,⟨Z3525,(R Z7561 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4978,Z897,Z897⟩,⟨Z1822,(R Z5586 u124 124),Z1822,Z1822⟩,⟨(R u116 Z2648 116),Z6857,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4056,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,(R (R Z5195 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2030,(R (R Z5661 u100 100) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7045,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,(R Z4668 u124 124),Z499,Z499⟩,⟨(R u57 Z1242 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z5793,Z2219,Z2219⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4838 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2435,(R Z6489 u119 119),Z2435,Z2435⟩,⟨Z3595,(R (R Z7684 u44 44) u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,⟨Z940,Z5015,Z940,Z940⟩,⟨Z1903,(R (R Z5603 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2723,Z6893,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z341 7),Z4176,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1104 94),Z5234,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2064,(R (R Z5705 u100 100) u124 124),Z2064,Z2064⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7076,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4754 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u94 Z1331 94),(R Z5353 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2239,Z5817,Z2239,Z2239⟩,⟨Z3390,Z7400,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z4868 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u96 96),Z5488,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2463,Z6720,Z2463,Z2463⟩,⟨Z3654,(R Z7786 u119 119),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4903 u76 76) u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1729,(R (R Z5517 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z973,Z5072,Z973,Z973⟩,⟨(R Z1949 u46 46),(R (R Z5626 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2790 62),(R Z6928 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4416 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5264,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5742,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z7176,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,(R (R (R Z4786 u32 32) u76 76) u96 96),Z632,Z632⟩,⟨Z1393,Z5391,Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),Z5857,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z4946,Z873,Z873⟩,⟨Z1773,(R Z5564 u124 124),Z1773,Z1773⟩,⟨(R u116 Z2590 116),(R Z6805 u119 119),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 Z1012 116),(R (R Z5136 u100 100) u124 124),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u7 Z1990 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z7006,Z2878,Z2878⟩⟩,⟨⟨Z473,(R (R (R Z4464 u32 32) u96 96) u124 124),Z473,Z473⟩,⟨Z1220,Z5299,Z1220,Z1220⟩,⟨(R Z2186 u122 122),Z5775,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7268 u44 44),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),Z5427,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2417,Z6067,Z2417,Z2417⟩,⟨Z3546,(R Z7601 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,(R (R Z4982 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2665 u119 119),Z6869,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1073,Z5202,Z1073,Z1073⟩,⟨Z2041,(R Z5668 u100 100),Z2041,Z2041⟩,⟨(R u57 Z2944 57),Z7055,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z514,(R Z4732 u124 124),Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z5799,Z2223,Z2223⟩,⟨Z3355,(R Z7316 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4849 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,(R (R Z5452 u100 100) u124 124),Z1568,Z1568⟩,⟨Z2440,(R Z6587 u44 44),Z2440,Z2440⟩,⟨Z3610,(R Z7708 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z945,(R Z5019 u124 124),Z945,Z945⟩,⟨Z1911,(R (R Z5607 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2741,(R Z6897 u44 44),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),(R Z4248 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5239 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2076,Z5713,Z2076,Z2076⟩,⟨Z3018,(R Z7114 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4766 u76 76) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1346 28),(R (R Z5361 u100 100) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5826 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3425,Z7436,Z3425,Z3425⟩⟩,⟨⟨Z754,(R Z4875 u76 76),Z754,Z754⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,(R Z6727 u44 44),Z2485,Z2485⟩,⟨Z3663,(R (R Z7793 u44 44) u119 119),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R (R Z7814 u44 44) u119 119),(R u1 Z6 1)⟩,⟨Z771,(R Z4886 u76 76),Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z5506 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6739,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3863,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z956,(R Z5049 u124 124),Z956,Z956⟩,⟨Z1922,(R (R Z5613 u32 32) u96 96),Z1922,Z1922⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6911,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4276,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5244 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z5722,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3029 57),(R Z7141 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1379,(R Z5371 u124 124),Z1379,Z1379⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5835 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3446,(R Z7457 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5529 u100 100),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z6785,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z982,Z5111,Z982,Z982⟩,⟨Z1963,(R (R Z5632 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2831,Z6939,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4440 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5273,Z1182,Z1182⟩,⟨Z2145,(R Z5748 u124 124),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7202,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z646,(R Z4795 u76 76),Z646,Z646⟩,⟨(R u28 Z1403 28),(R Z5406 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,(R Z5864 u124 124),Z2401,Z2401⟩,⟨Z3505,(R Z7518 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R (R Z4953 u32 32) u96 96),Z884,Z884⟩,⟨Z1805,Z5576,Z1805,Z1805⟩,⟨Z2632,(R Z6835 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R Z4020 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,Z5164,Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2923 116),(R Z7027 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4540,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1230 u96 96),Z5307,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2210 u44 44),(R Z5781 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z7287 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z684 94),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),(R (R Z5434 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2428,Z6313,Z2428,Z2428⟩,⟨Z3566,Z7652,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,(R (R Z4987 u32 32) u96 96),Z913,Z913⟩,⟨Z1894,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1894,Z1894⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6885,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,⟨Z1079,Z5211,Z1079,Z1079⟩,⟨Z2049,(R Z5686 u100 100),Z2049,Z2049⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,(R (R (R Z4738 u32 32) u76 76) u96 96),Z531,Z531⟩,⟨Z1288,(R (R Z5346 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4857 u76 76) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨Z2448,(R Z6675 u44 44),Z2448,Z2448⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7837 u44 44),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R Z4891 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1703 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z6744 u44 44),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z966,(R Z5056 u124 124),Z966,Z966⟩,⟨Z1928,(R (R Z5617 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z6919,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4318 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z5730 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7154 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z602,(R Z4777 u76 76),Z602,Z602⟩,⟨Z1386,Z5378,Z1386,Z1386⟩,⟨(R Z2318 u46 46),Z5842,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3456,(R Z7475 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5545,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2579,Z6790,Z2579,Z2579⟩⟩,⟨⟨Z295,(R Z3980 u76 76),Z295,Z295⟩,⟨Z999,(R (R Z5120 u32 32) u96 96),Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5637 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2839,Z6975,Z2839,Z2839⟩⟩,⟨⟨Z440,(R (R Z4451 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1203 u32 32),(R Z5283 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5759 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3211,Z7257,Z3211,Z3211⟩⟩,⟨⟨Z651,(R Z4807 u76 76),Z651,Z651⟩,⟨(R u28 Z1410 28),Z5412,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2405,(R Z5871 u124 124),Z2405,Z2405⟩,⟨Z3521,(R Z7542 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z890,(R (R Z4966 u32 32) u96 96),Z890,Z890⟩,⟨(R Z1816 u100 100),(R Z5582 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2642 116),Z6851,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4036 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z5186,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5657 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z7038,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z491,Z4619,Z491,Z491⟩,⟨(R Z1234 u96 96),Z5311,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2215,(R Z5786 u124 124),Z2215,Z2215⟩,⟨Z3326,Z7298,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5438 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2432,(R Z6387 u44 44),Z2432,Z2432⟩,⟨Z3589,Z7660,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z156,Z3829,Z156,Z156⟩,⟨Z924,(R Z4993 u100 100),Z924,Z924⟩,⟨Z1899,(R (R Z5599 u32 32) u96 96),Z1899,Z1899⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z6889,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4144 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1098 u30 30),Z5229,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2055,(R Z5702 u100 100),Z2055,Z2055⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4747 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1313 u30 30),(R (R (R Z5350 u32 32) u96 96) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2236,(R Z5814 u124 124),Z2236,Z2236⟩,⟨Z3385,(R Z7388 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z4864 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u96 96),Z5476,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2452,Z6716,Z2452,Z2452⟩,⟨Z3649,(R Z7778 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4898 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1723,(R (R Z5514 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6757,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z970,Z5064,Z970,Z970⟩,⟨Z1940,(R (R Z5622 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u62 Z2786 62),Z6924,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z7167 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z620,(R (R Z4782 u76 76) u124 124),Z620,Z620⟩,⟨(R Z1390 u92 92),Z5383,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2332,(R Z5852 u124 124),Z2332,Z2332⟩,⟨Z3472,Z7489,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4941,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z5557 u124 124),Z1763,Z1763⟩,⟨Z2585,Z6798,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z304 7),(R Z3992 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 Z1006 116),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1984 7),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,Z7001,Z2849,Z2849⟩⟩,⟨⟨Z456,(R (R (R Z4461 u32 32) u96 96) u124 124),Z456,Z456⟩,⟨Z1209,Z5292,Z1209,Z1209⟩,⟨Z2177,Z5768,Z2177,Z2177⟩,⟨(R Z3234 u64 64),Z7265,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,(R Z4816 u76 76),Z657,Z657⟩,⟨(R Z1469 u30 30),Z5420,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2409,Z6031,Z2409,Z2409⟩,⟨Z3531,(R (R Z7563 u44 44) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R (R (R Z4979 u32 32) u96 96) u100 100),Z899,Z899⟩,⟨Z1825,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1825,Z1825⟩,⟨(R u116 Z2649 116),Z6858,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4058,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,Z5197,Z1067,Z1067⟩,⟨Z2035,(R Z5663 u100 100),Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z7046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z500,(R Z4704 u124 124),Z500,Z500⟩,⟨(R u57 Z1248 57),Z5330,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R Z5794 u124 124),Z2220,Z2220⟩,⟨Z3351,(R Z7303 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4842 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R Z5442 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2437,(R Z6517 u44 44),Z2437,Z2437⟩,⟨Z3596,Z7697,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3837,Z163,Z163⟩,⟨Z941,Z5016,Z941,Z941⟩,⟨Z1905,(R (R Z5604 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2729,Z6894,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4204 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1107 94),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2070,(R (R Z5707 u100 100) u124 124),Z2070,Z2070⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7078 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,(R (R (R Z4755 u32 32) u76 76) u96 96),Z545,Z545⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5354 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2240,Z5820,Z2240,Z2240⟩,⟨Z3415,(R Z7407 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R Z4869 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,Z5493,Z1605,Z1605⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6723,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3656,(R Z7787 u44 44),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R (R Z4908 u32 32) u96 96),Z811,Z811⟩,⟨Z1735,(R (R Z5518 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z6764,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u28 Z975 28),(R (R Z5075 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1950 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2792 62),Z6933,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4420,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5265,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u124 124),(R Z7184 u44 44),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z635,(R Z4790 u76 76),Z635,Z635⟩,⟨(R u28 Z1396 28),Z5393,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5858 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,(R Z7497 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,Z4947,Z875,Z875⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨Z2596,Z6807,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4000 u32 32) u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 Z1015 116),(R Z5146 u124 124),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1992 7),(R (R Z5646 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,(R Z7008 u119 119),Z2888,Z2888⟩⟩,⟨⟨Z476,(R (R Z4466 u32 32) u96 96),Z476,Z476⟩,⟨Z1221,Z5300,Z1221,Z1221⟩,⟨(R (R Z2187 u110 110) u122 122),Z5776,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7273,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4827 u32 32) u76 76) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z5430,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2423,(R Z6087 u44 44),Z2423,Z2423⟩,⟨Z3547,(R Z7608 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z906,(R (R Z4983 u32 32) u96 96),Z906,Z906⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2693 116),(R Z6874 u44 44),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4084,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1074,Z5204,Z1074,Z1074⟩,⟨Z2042,(R (R Z5670 u100 100) u124 124),Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z7056,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z5800 u124 124),Z2224,Z2224⟩,⟨Z3357,(R Z7339 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4850 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),Z5454,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2441,Z6589,Z2441,Z2441⟩,⟨Z3611,(R Z7714 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3859,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z947,(R Z5027 u124 124),Z947,Z947⟩,⟨Z1914,(R (R Z5608 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2744,Z6898,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4262 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1116 94),(R (R Z5240 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2077 u100 100),Z5714,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3019 57),(R Z7124 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4767 u76 76),Z551,Z551⟩,⟨(R u28 Z1347 28),Z5363,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5830 u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3427,(R Z7440 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4876 u76 76),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5501 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6731,Z2487,Z2487⟩,⟨Z3665,(R Z7795 u119 119),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7823 u44 44),(R u1 Z7 1)⟩,⟨Z773,(R (R Z4887 u76 76) u124 124),Z773,Z773⟩,⟨(R u65 Z1698 65),Z5507,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6740,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z5050,Z958,Z958⟩,⟨Z1923,(R (R Z5614 u32 32) u96 96),Z1923,Z1923⟩,⟨(R (R Z2770 u118 118) u125 125),Z6912,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4284,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5723 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7142,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4773 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1381,Z5374,Z1381,Z1381⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,⟨Z3451,(R Z7460 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5539,Z1756,Z1756⟩,⟨Z2556,Z6786,Z2556,Z2556⟩⟩,⟨⟨Z292,(R Z3974 u76 76),Z292,Z292⟩,⟨(R u28 Z984 28),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5634 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2832,Z6940,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4442 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,Z5274,Z1186,Z1186⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5750 u124 124),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7206,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z647,(R Z4796 u76 76),Z647,Z647⟩,⟨(R u28 Z1404 28),Z5408,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2402,(R Z5866 u124 124),Z2402,Z2402⟩,⟨Z3506,Z7531,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z885,Z4956,Z885,Z885⟩,⟨(R Z1813 u100 100),Z5577,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2634 u52 52),(R Z6838 u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4024 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,Z5171,Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5651 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z7031 u44 44),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4548 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1231,(R Z5308 u124 124),Z1231,Z1231⟩,⟨(R Z2212 u44 44),Z5782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R (R Z7289 u44 44) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z686 94),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5435 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2429,Z6315,Z2429,Z2429⟩,⟨Z3568,Z7655,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z914,(R (R Z4988 u32 32) u96 96),Z914,Z914⟩,⟨Z1895,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),Z1895,Z1895⟩,⟨(R (R u116 Z2714 116) u124 124),Z6886,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),Z4128,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5216,Z1082,Z1082⟩,⟨Z2052,(R (R Z5691 u100 100) u124 124),Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z7064 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z532,(R Z4742 u76 76),Z532,Z532⟩,⟨(R u28 Z1290 28),(R (R Z5347 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2232,(R Z5809 u124 124),Z2232,Z2232⟩,⟨Z3378,(R Z7373 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4860 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,Z5468,Z1597,Z1597⟩,⟨Z2449,(R (R Z6697 u44 44) u119 119),Z2449,Z2449⟩,⟨Z3644,(R Z7772 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R (R Z7839 u44 44) u119 119),(R u1 Z15 1)⟩,⟨Z799,(R (R Z4892 u76 76) u124 124),Z799,Z799⟩,⟨(R u65 Z1704 65),(R (R Z5511 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6749,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z967,(R (R Z5060 u32 32) u96 96),Z967,Z967⟩,⟨Z1931,(R (R Z5619 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u62 Z2780 62),Z6920,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z386,(R (R Z4320 u32 32) u96 96),Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z5254 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5732,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z7158,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z605,(R Z4778 u76 76),Z605,Z605⟩,⟨Z1387,Z5379,Z1387,Z1387⟩,⟨(R Z2319 u46 46),(R Z5848 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3458,(R Z7479 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4935 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5547,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2581 u52 52),Z6793,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z296,(R Z3984 u76 76),Z296,Z296⟩,⟨(R u116 Z1000 116),(R (R Z5121 u32 32) u96 96),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5638 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2842,Z6976,Z2842,Z2842⟩⟩,⟨⟨Z441,(R (R Z4454 u32 32) u96 96),Z441,Z441⟩,⟨Z1205,Z5286,Z1205,Z1205⟩,⟨Z2164,Z5760,Z2164,Z2164⟩,⟨Z3231,Z7258,Z3231,Z3231⟩⟩,⟨⟨Z652,(R (R Z4811 u76 76) u124 124),Z652,Z652⟩,⟨(R u28 Z1414 28),(R Z5413 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2406,(R Z5872 u124 124),Z2406,Z2406⟩,⟨Z3522,(R Z7548 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z892,Z4969,Z892,Z892⟩,⟨Z1817,Z5583,Z1817,Z1817⟩,⟨(R u116 Z2643 116),(R Z6852 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4044 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1053,(R Z5188 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z5658 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z7041,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4644 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1235,(R Z5312 u124 124),Z1235,Z1235⟩,⟨Z2216,(R Z5788 u124 124),Z2216,Z2216⟩,⟨Z3328,Z7299,Z3328,Z3328⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z4836 u32 32) u76 76) u96 96) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5439 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2433,Z6457,Z2433,Z2433⟩,⟨Z3591,(R Z7681 u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z935,(R (R Z5000 u100 100) u124 124),Z935,Z935⟩,⟨Z1900,(R (R Z5601 u32 32) u96 96),Z1900,Z1900⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z6890,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),Z4168,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u30 30),Z5231,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,(R (R Z5703 u100 100) u124 124),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4748 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u94 Z1319 94),(R (R Z5351 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2237,Z5815,Z2237,Z2237⟩,⟨Z3386,(R Z7392 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4865 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u96 96),(R Z5479 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2453,Z6717,Z2453,Z2453⟩,⟨Z3651,(R Z7781 u119 119),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z808 u96 96),(R (R Z4899 u76 76) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1724,(R (R Z5515 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z6759,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z971,Z5069,Z971,Z971⟩,⟨Z1943,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1943,Z1943⟩,⟨(R u62 Z2787 62),Z6925,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4396,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5260,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z5740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R (R Z7169 u44 44) u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,(R Z4783 u76 76),Z621,Z621⟩,⟨(R Z1391 u92 92),Z5389,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2334,(R Z5855 u124 124),Z2334,Z2334⟩,⟨Z3473,Z7490,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z4944,Z859,Z859⟩,⟨(R Z1764 u100 100),Z5560,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2586 u52 52),Z6800,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3996 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1008,(R (R Z5126 u32 32) u96 96),Z1008,Z1008⟩,⟨(R u7 Z1986 7),(R (R Z5642 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z7004,Z2850,Z2850⟩⟩,⟨⟨Z459,(R (R (R Z4462 u32 32) u96 96) u124 124),Z459,Z459⟩,⟨Z1212,Z5295,Z1212,Z1212⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5772 u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z7266,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z663,(R Z4822 u76 76),Z663,Z663⟩,⟨(R Z1470 u30 30),Z5421,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,Z6041,Z2413,Z2413⟩,⟨Z3534,(R Z7584 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,(R (R Z4980 u32 32) u96 96),Z903,Z903⟩,⟨Z1831,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1831,Z1831⟩,⟨Z2655,(R Z6859 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1070,Z5198,Z1070,Z1070⟩,⟨Z2036,(R Z5664 u100 100),Z2036,Z2036⟩,⟨(R u57 Z2942 57),Z7048,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z503,(R Z4716 u124 124),Z503,Z503⟩,⟨(R u121 Z1265 121),Z5332,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z5795,Z2221,Z2221⟩,⟨Z3352,Z7308,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4846 u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z5445 u100 100),Z1565,Z1565⟩,⟨Z2438,Z6581,Z2438,Z2438⟩,⟨Z3606,(R Z7701 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,⟨Z942,Z5017,Z942,Z942⟩,⟨Z1908,(R (R Z5605 u32 32) u96 96),Z1908,Z1908⟩,⟨Z2735,Z6895,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1110 94),(R (R Z5236 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2071,Z5711,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7091 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z547,(R Z4759 u76 76),Z547,Z547⟩,⟨Z1341,(R Z5358 u100 100),Z1341,Z1341⟩,⟨Z2241,(R Z5821 u124 124),Z2241,Z2241⟩,⟨Z3422,(R Z7419 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R Z4872 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6725,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3658,(R Z7790 u119 119),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4919 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6775 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z976,(R (R Z5089 u32 32) u96 96),Z976,Z976⟩,⟨Z1951,(R (R Z5628 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2826,Z6934,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5266 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5745 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7193,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z638,(R Z4791 u76 76),Z638,Z638⟩,⟨(R u28 Z1397 28),Z5396,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5859,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,(R Z7500 u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z877,Z4948,Z877,Z877⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R u116 Z2602 116),(R Z6814 u44 44),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4008 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1017 u92 92),(R Z5155 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),(R (R Z5647 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7012 u44 44),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4468 u32 32) u96 96),Z484,Z484⟩,⟨Z1224,(R Z5301 u124 124),Z1224,Z1224⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5777 u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7274 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4828 u32 32) u76 76) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2425,(R Z6155 u44 44),Z2425,Z2425⟩,⟨Z3550,(R Z7614 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3822,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z4984 u32 32) u96 96),Z909,Z909⟩,⟨Z1871,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1871,Z1871⟩,⟨(R u116 Z2696 116),(R Z6878 u44 44),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4104,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1075,Z5205,Z1075,Z1075⟩,⟨Z2044,(R (R Z5678 u100 100) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z517,(R Z4735 u76 76),Z517,Z517⟩,⟨(R u121 Z1274 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨Z3359,(R Z7349 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4852 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u32 32),Z5458,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2443,(R Z6597 u119 119),Z2443,Z2443⟩,⟨Z3613,(R Z7723 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3860,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z948,(R Z5034 u124 124),Z948,Z948⟩,⟨Z1919,(R (R Z5609 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2764,(R Z6900 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4264 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1119 94),(R (R Z5241 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2078 u100 100),(R Z5715 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3020 57),Z7137,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4768 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1349 28),Z5367,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5831,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3428,Z7453,Z3428,Z3428⟩⟩,⟨⟨Z759,(R Z4879 u76 76),Z759,Z759⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6732,Z2489,Z2489⟩,⟨Z3666,(R Z7799 u44 44),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37370 ok37370)

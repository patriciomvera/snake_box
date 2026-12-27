import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s39145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 117655797940248) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167501956) (lf 1008922872280514644) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772459235) (lf 720652912099065868) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 15637815433) (lf 954857684640104492) (lf 15637815433) (lf 15637815433)) (node (lf 58829979623499) (lf 134699301928968) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 909808494495481876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7674638256168252833928) (lf 1053928081825431563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 119854821228596) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 1103478676869480486) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 7453376406470775062560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 128650377510923) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 1035930176393625658) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108003719927611542) (lf 5903633718300100444168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195149) (lf 1071953475720118320) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 128650914381848) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1008923972329013334) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727093284) (lf 7453340366678639755276) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 774704907479523460) (lf 3506539) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 918828890037256236) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1053955576194228418) (lf 1103512759985618956) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 747680007421476886) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004497941) (lf 7516618763) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 1035937872303685686) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1103496269726875696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 7305766427282834440228) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 94561490010136) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 8265105225299742343240) (lf 1597507) (lf 1597507)) (node (lf 66526426865737) (lf 7231916385199915925512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408153) (lf 107758448476228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 85769423601692) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 1035947769116541018) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 1071933684510818316) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 3375481) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 1053936878321745964) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1103512760522489876) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071985919098699946) (lf 909809594007109654) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238650343447) (lf 112157702848523) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 123153356161078) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698602707) (lf 1103509465343000646) (lf 14698602707) (lf 14698602707)) (node (lf 8121147497) (lf 891803991590617126) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914386137229) (lf 128649974415384) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 1035937873511891016) (lf 46734143692867) (lf 46734143692867)) (node (lf 14698561690) (lf 1044909887320686600) (lf 14698561690) (lf 14698561690)) (node (lf 3244321) (lf 114355518242896) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 963856089681149980) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 1053968764158951526) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526567) (lf 747678907909849108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 94567060045848) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 109959216431156) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1103490771094913056) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 7453376403172240179226) (lf 16040943847) (lf 16040943847))) (node (node (lf 48929945346069) (lf 119854821228551) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 900822187572265018) (lf 102816351084699) (lf 102816351084699)) (node (lf 134154714497172) (lf 6272523563778688778248) (lf 134154714497172) (lf 134154714497172)) (node (lf 211114286514272) (lf 936842186887659562) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 6375858207) (lf 109958679560216) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1035940071998275660) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)))) (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 1026943867054456856) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 1026937271326900308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 7305658327697637818380) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 3506533) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1008900880973873196) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1103463281961631756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 1071938082557329428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 85769960259595) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1035953265466703924) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1103496269055787046) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 909815091565248544) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 8053981195) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564847) (lf 102262635364410) (lf 1564847) (lf 1564847)) (node (lf 48934106603593) (lf 7305586267904576503816) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 909831584239665214) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 774704905331245084) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 8634112172065223917654) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 7453376395475658784780) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828892453707908) (lf 3260783) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 954857687056285740) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 765694405930991638) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83417800140907063963435012) (lf 123154362794038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 112158239719478) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1103512762401538096) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 891802892078989348) (lf 2007269) (lf 2007269))) (node (node (lf 10477894764999764770828) (lf 1008900880973791256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97322144410151951708749891) (lf 981894677446475848) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332287234073) (lf 7305793433487435923464) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 8781695121958818873412) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1026943867859796064) (lf 57730333745221) (lf 57730333745221)) (node (lf 65428391780423) (lf 7305586274501646270484) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 117653515976756) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 1103478675795738646) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1071939182068957206) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 1008922871206674443) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1053968763756265526) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 1103509465611436106) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 1044926379995103270) (lf 2007229) (lf 2007229))) (node (node (lf 846763051944411276) (lf 7516635160) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 954875278705459276) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1071984262045827160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852209157) (lf 3342681) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815463) (lf 981870488727535644) (lf 15637815463) (lf 15637815463)) (node (lf 114912455598217) (lf 1103458883646619656) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143297191) (lf 7305703368091958116372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 117656804573208) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1008922871206674484) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1103509462792863776) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 936833390794637338) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619751945) (lf 1053965465221333003) (lf 18143619751945) (lf 18143619751945)) (node (lf 846779546229620890) (lf 954865383637680186) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232775721031) (lf 5534689829625983565832) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 7305766433879904206896) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 963886874261880856) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 112158240014412) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843408) (lf 7010438364923710062604) (lf 1843408) (lf 1843408)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3162431) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 123153356161048) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1053958869091172436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 765688908372852748) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 8486340038001930223660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 1103475376589717516) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004680) (lf 720658409657204758) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497424) (lf 126451891093556) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123709085573325) (lf 1103512761730449446) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 7305658340891777351716) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073901723) (lf 954848888546885656) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341473) (lf 918844283200045128) (lf 12819341473) (lf 12819341473)) (node (lf 66526963769431) (lf 8559964864919107715080) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 891820484265033796) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1026906483658752028) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1053959968602800214) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041039229124) (lf 8560181039900245147660) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 981879284820557868) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103486372243030036) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 882787996242837526) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 8053506059) (lf 117108525670533) (lf 117108525670533)) (node (lf 102266595197074) (lf 1008923970718318646) (lf 102266595197074) (lf 102266595197074)) (node (lf 5839151171) (lf 1103496271069052996) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 90166262431780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 3624304664) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 1008916275210747976) (lf 15235326147) (lf 15235326147)) (node (lf 1794139) (lf 7674737322161552801800) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 8560226107782356140102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 918820093407363100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1053965465624068192) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643271) (lf 7305604288900155785236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 8053506100) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 134700241453078) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 7305649328194964455450) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 116557293224020) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629402) (lf 128650914381878) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972254741) (lf 1103512764549021776) (lf 48933972254741) (lf 48933972254741)) (node (lf 2015470) (lf 8560081977201117233194) (lf 2015470) (lf 2015470))) (node (node (lf 2214846487) (lf 102262098051096) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 963882478497087564) (lf 55531042021381) (lf 55531042021381)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326247))) (node (node (node (lf 9740205143286557491204) (lf 3473755) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450149) (lf 8486529180390187106332) (lf 1450149) (lf 1450149)) (node (lf 936859236700815496) (lf 1103472077786349576) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8781695141208057757862) (lf 855765298966937620) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 9060679704) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 116555749425204) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1103489671851704356) (lf 14027448519) (lf 14027448519)) (node (lf 7584211049) (lf 7305676353091263610912) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573015638421454868) (lf 123153356161031) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1548461) (lf 981886980865081402) (lf 1548461) (lf 1548461)) (node (lf 103367511432038939215151126) (lf 6493920521460625080328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 18144022470681) (lf 1053958868151468056) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111747289221) (lf 963886876006727764) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101198496) (lf 8559964867118130970636) (lf 15101198496) (lf 15101198496)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1053968763756265496) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 981902374564741206) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 7453277316283856453644) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293049477) (lf 3359083) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 7822320301741961707564) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416439491) (lf 1103492968776024076) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638257865) (lf 7305649325995941199894) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 94566053412875) (lf 12013756563) (lf 12013756563)) (node (lf 1450157) (lf 1008908577555300406) (lf 1450157) (lf 1450157)) (node (lf 123709085556881) (lf 1103509463463952426) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 8560054952304818077732) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952629915) (lf 1035913683047514136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 8412670170690432434248) (lf 1548465) (lf 1548465)) (node (lf 66526426882073) (lf 6272631650169745866760) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 8560199085085080240196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 85769960456220) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 8486529214475047567450) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 936825694615896076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 385055) (lf 3473779) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 1026915280557473836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920055308) (lf 1103496267847827476) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458690250) (lf 891795195497594902) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 116558232961156) (lf 963880280480464968) (lf 116558232961156) (lf 116558232961156)) (node (lf 169328347742228) (lf 119854284357686) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430150867) (lf 1103492972668338246) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7305793449980110340134) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 117653515960344) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 1026930673720262728) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224275482) (lf 7674755336560062316552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 936859779073704010) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8486457122796149047324) (lf 15503581351) (lf 15503581351)) (node (lf 99135754527527676485877768) (lf 1035953266674679908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407277777063) (lf 720657310145576980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140957193) (lf 117656804573195) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 954873077803057204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1103472079396962336) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8560054946807259938842) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117657878806662) (lf 117656804851798) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399583387) (lf 8043681238323460374586) (lf 103916399583387) (lf 103916399583387)) (node (lf 1531270608053633044) (lf 134705744511070) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510730430) (lf 891806190613872682) (lf 16510730430) (lf 16510730430))) (node (node (lf 4228112411) (lf 963880277192015896) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1008918474770874444) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3260715))) (node (node (node (lf 900799099506311300) (lf 3277151) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1908901) (lf 1035913684256079900) (lf 1908901) (lf 1908901)) (node (lf 1044949476249731208) (lf 1103489669972656136) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 7674737328758622568468) (lf 1908841) (lf 1908841))) (node (node (lf 14026940553) (lf 954848891969896476) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 117655261069364) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 134701180977188) (lf 16040714439) (lf 16040714439)) (node (lf 7584210993) (lf 7305793446681575456800) (lf 7584210993) (lf 7584210993))) (node (node (lf 50031738724379) (lf 125352379449351) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 1008908579166224442) (lf 34638576148511) (lf 34638576148511)) (node (lf 135804116066455) (lf 666607517547266056) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 936845485422542896) (lf 3260681) (lf 3260681))) (node (node (lf 87046200935750735069642768) (lf 1026938369496236056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 981901275053113428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 693631314334793740) (lf 7181492323) (lf 7181492323)) (lf 3473717))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 1035947767908483096) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 1008922872817385556) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7453223273088327909388) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 1908873) (lf 1008900880973856812) (lf 1908873) (lf 1908873)) (node (lf 50033081278531) (lf 134699301978120) (lf 50033081278531) (lf 50033081278531)) (node (lf 62129454243913) (lf 936830092259754004) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 85770967580700) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1026943867054456884) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 1103486373450989606) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 7674737335355692335136) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421711769747) (lf 128651921129578) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 1035930176930496570) (lf 12819325103) (lf 12819325103)) (node (lf 135254360244374) (lf 6051207670890045292552) (lf 135254360244374) (lf 135254360244374)) (node (lf 3244301) (lf 7674737351848366751806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8053981208) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8486529212276024311894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425509) (lf 855760900920426508) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 918820095555379332) (lf 3539307) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 7896161321232462676012) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053962173398221003) (lf 1103464382010146836) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545429098570) (lf 6494019608349008805910) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46731190542357) (lf 8053489671) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 109958679560246) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 134701986283568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 882795692824231972) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 900814488306286616) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 963880278936961096) (lf 4765294659) (lf 4765294659)) (node (lf 48933972287513) (lf 7305703361494888349704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490073) (lf 1044942872669519940) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 85769960472604) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 1053962167626055770) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 1053936878858616876) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1103469879702585366) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 936831191771381782) (lf 15906726117) (lf 15906726117))) (node (node (lf 47830836387863) (lf 112159246712908) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 1035953265466703926) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 1103512763877933126) (lf 14430134467) (lf 14430134467)) (node (lf 8121032793) (lf 8560181054193896308774) (lf 8121032793) (lf 8121032793))) (node (node (lf 720662262378037388) (lf 7516618776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150531) (lf 1053952271484534856) (lf 55530505150531) (lf 55530505150531)) (node (lf 14698496154) (lf 5534689831825006821388) (lf 14698496154) (lf 14698496154)) (node (lf 3277089) (lf 1044949469739286608) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 963856090218020892) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 1053968764695822438) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 7453250299084138692628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 9060122648) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 112157702848564) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1103492970118201376) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 7674737332057157451802) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768329) (lf 119855828107354) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221098) (lf 900822188109135930) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1098995421161226388) (lf 7231754255613330292744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162371) (lf 8560226092389193351210) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 109959216431128) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 1035940072535146572) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338081) (lf 6051207673089068548108) (lf 6510338081) (lf 6510338081)) (lf 3506477)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 1035951066443415576) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1035944470044786772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3539301) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1053936877918666796) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1103464381473275916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 7305604289999667413014) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 94567060127788) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 125351842578484) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553901350691461298454544) (lf 134701315194918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 936836689329520672) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 774704900767711256) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564831) (lf 7896125307828606435400) (lf 1564831) (lf 1564831)) (node (lf 66526426882133) (lf 7674521149379438624776) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 936853182003937342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950718084) (lf 3293511) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 774704905868115996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1035945569556414550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 7674737324360576057356) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 139275) (lf 3285391) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1103473178103300116) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 7305703369191469744150) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 83418980732527781374738436) (lf 9060614198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 1008922871206674486) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 1103496270666399806) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 909817290588504100) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635348) (lf 1053936877918584856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 981894677983346760) (lf 13356277955) (lf 13356277955)) (node (lf 66526963769369) (lf 7674728314962298044424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 909835982286176326) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 8486403079600620503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 1026943868396666976) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 675621313871790100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 123151745204276) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1103489670912180246) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 6125039693076896153626) (lf 15906676909) (lf 15906676909))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 126451354222646) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 1103512764146368586) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 7305703380186586021930) (lf 1941693) (lf 1941693))) (node (node (lf 846764701413179532) (lf 8053506072) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55531042054213) (lf 954875279242330188) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938767) (lf 6124985642184786214924) (lf 52232909938767) (lf 52232909938767)) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 8412724189696705167388) (lf 1368201) (lf 1368201)) (node (lf 128106595131529) (lf 1103463281693196296) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805189808295) (lf 7453277320681902964756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 123154362794008) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1026937269984591924) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103473179177041956) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 1044919782925336602) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233365) (lf 123152819290119) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548475) (lf 8265105217603160948794) (lf 1548475) (lf 1548475)) (node (lf 52232775720983) (lf 5903624711100845686792) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 7305793455477668479024) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1008922871206674456) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 8265105231896812109908) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843360) (lf 7305586270103599759372) (lf 1843360) (lf 1843360)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1035953265466703896) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 116556286525524) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 765688908775505932) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 8633913990591875072044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 1103478675124649996) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860044872) (lf 8560009908611962896406) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660481040) (lf 128650377510964) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 123709085573321) (lf 1103478677137915946) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 7305676355290286866468) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 963856087935844376) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564849) (lf 7896161336625625464904) (lf 1564849) (lf 1564849)) (node (lf 53332287348761) (lf 5903651732698609958920) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 891820484667686980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 1035913683047710748) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729259987013) (lf 117655798153302) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 909804096448970764) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 8634085127377715462188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104516) (lf 1103489670777962516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962027) (lf 8560172038198548529174) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85771907383428) (lf 102262098051083) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347856932) (lf 1035945568885194806) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151123) (lf 134703328460868) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 1044925280483475492) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 102258474123288) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1008916275747618888) (lf 13624729795) (lf 13624729795)) (node (lf 52232909840411) (lf 891787498916200456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 108857960104006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 918820093944234012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 1053965466160939104) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 693635712381304852) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 1035930175722176564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 1103509462121775126) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856929895) (lf 7305658335394219212826) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 116556286296075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 8053981238) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1531272257522516036) (lf 16442441816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16510730430) (lf 882798991359115306) (lf 16510730430) (lf 16510730430))) (node (node (lf 4228128799) (lf 102262634922008) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 981896876469731404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756454942) (lf 7231790286609372577804) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411))) (node (node (node (lf 9740205143287027277830) (lf 3490139) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 1026906484464451612) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 1103473177297993736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076843046387410583718) (lf 7453367392674450538516) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 8053260299) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 116556286296116) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 1103490771363348516) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 7305703374689027883040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 123154362990688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548445) (lf 981886981401952314) (lf 1548445) (lf 1548445)) (node (lf 103367511405016791359471638) (lf 7231790284410349322248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 891809489148756016) (lf 3178761) (lf 3178761))) (node (node (lf 18143888220177) (lf 116555749425176) (lf 18143888220177) (lf 18143888220177)) (node (lf 125907840311429) (lf 963886876543598676) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3457347) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 126451354222616) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 8412724221582542372950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603338648727339076) (lf 792710506137124876) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112710479093893) (lf 3391851) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 900814490990870572) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 1103496267310956556) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241481) (lf 738672808166719510) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161240211) (lf 116557292929076) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 102262098051126) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1103489672657010736) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023651) (lf 7305703376888051138596) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 1053928081825431576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548449) (lf 8486457146985404858440) (lf 1548449) (lf 1548449)) (node (lf 53332287332425) (lf 738665111585325064) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 8781560013969997512772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 837755296490635292) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 1026940569324912730) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3506547) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 1026915281094344748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 134700107235348) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458690218) (lf 891795195900248086) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954848892909928580) (lf 1008916276754251848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680295) (lf 119854821228598) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698586323) (lf 1103496271203270726) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 882796792335859750) (lf 2023655) (lf 2023655))) (node (node (lf 88521223348365) (lf 123151745187864) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1026930674257133640) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224209946) (lf 936823495189987336) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 111056983359562) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 8634031075386093895708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1053967664647323748) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 8560009907512451268628) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 123154362793995) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1008916274136809524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 1103473178908606496) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666798638) (lf 7305703371390492999706) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117658348609670) (lf 117655797940235) (lf 117658348609670) (lf 117658348609670)) (node (lf 105015911276715) (lf 8412616119798322495546) (lf 105015911276715) (lf 105015911276715)) (node (lf 1531272257522401300) (lf 1103512766159634536) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 909820589123387434) (lf 991345) (lf 991345))) (node (node (lf 6375596059) (lf 1008916274136809496) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 8486529206778466173004) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 666609716570521612) (lf 53332690018385) (lf 53332690018385)) (lf 3375405))) (node (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 1053928082228723740) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 891794095985967124) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587985) (lf 954848888546885643) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 117655797940276) (lf 16040468655) (lf 16040468655)) (node (lf 1071971074416656582) (lf 134701181026340) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856716849) (lf 7674728328156437577760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738740763) (lf 125352379449355) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 8486529196882861523002) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135254360342726) (lf 666607517949919240) (lf 135254360342726) (lf 135254360342726)) (node (lf 3293449) (lf 8560226095687728234544) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 1035945568885194776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 8412724220483030745172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 8781343810401557757964) (lf 6913024067) (lf 6913024067)) (lf 3506485))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 119854284357656) (lf 10805813393) (lf 10805813393)) (node (lf 56630151028807) (lf 8486529211176512684116) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 738667310608580620) (lf 15369789603) (lf 15369789603))) (node (node (lf 42333143965709) (lf 3424613) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044931881714614408) (lf 94565516607532) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 58829174300739) (lf 1103509461182251016) (lf 58829174300739) (lf 58829174300739)) (node (lf 66527500755017) (lf 81370169409556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 85769423388683) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 123152819290164) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 1103489671985922086) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 891800693055733792) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 128650914381835) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1053944574903140410) (lf 12819325087) (lf 12819325087)) (node (lf 1108003719927611542) (lf 6272568599774962565128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326221) (lf 891817185730150462) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 774704901304713244) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1026938370301657174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 7305793435686459179020) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918828891648401540) (lf 3162479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 8265096202707324796972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173263995074) (lf 1103466581033435156) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1630363545429098538) (lf 7305676347593705472022) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801155093) (lf 9060679732) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 109959216431158) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 134701986332720) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 7453376408669798318116) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 963880279473832008) (lf 5033730115) (lf 5033730115)) (node (lf 66526426865689) (lf 792708307113869320) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 1071964470836396100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 837755300114546716) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 119854821408858) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365607) (lf 6124994653782087483412) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 94566053969964) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1103472078725873686) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 936831192174034966) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447000599) (lf 112158239719435) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 125351842578486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 1103496271471706186) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484952) (lf 936839987864404006) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 846764701413228692) (lf 8053489688) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55531042021443) (lf 1053952272021405768) (lf 55531042021443) (lf 55531042021443)) (node (lf 120410617757850) (lf 5682263784414951669772) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 1071971067906162768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3473751) (lf 1630343) (lf 1630343)) (node (lf 1450151) (lf 8486484144393913319452) (lf 1450151) (lf 1450151)) (node (lf 128106595147913) (lf 126451891175526) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726941383) (lf 765693306419363860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 109960223064088) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 112158239719476) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1103496268653133856) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 8560181047596826542106) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233367) (lf 119854821228555) (lf 48930482233367) (lf 48930482233367)) (node (lf 855787295844221082) (lf 918836586618650682) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134154714382484) (lf 7305541231908302716936) (lf 134154714382484) (lf 134154714382484)) (node (lf 3187075) (lf 1044928579018358826) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 112157702848536) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1053954470507790412) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 6272568601973985820684) (lf 53332287299617) (lf 53332287299617)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3506491) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 1053965465221333016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821732469624815622) (lf 1035944470581657684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442819) (lf 7305676342096147333132) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 94565516623916) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1103472078054785036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 6051252714582900473878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 954857684640038923) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497452) (lf 125352379449396) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 101553901350691461164236816) (lf 134701315244070) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 1044923081460219936) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 85765531074584) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 8043699260418551283784) (lf 12819325087) (lf 12819325087)) (node (lf 48934106603545) (lf 675614716802023432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 1044939574134636606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 85765531271196) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1035945570093285462) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 891789697939456012) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 963864885774172204) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1103475377126588436) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245291) (lf 792716003695263766) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 83418980840614172431630340) (lf 7516635147) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 116555749425206) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 1103509464806129726) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 909817290991157284) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635340) (lf 94565516541976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 8412724213885960978504) (lf 13624713411) (lf 13624713411)) (node (lf 66526426767385) (lf 882780299661443080) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293467) (lf 936857580050448454) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 900805694897848348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1035951067114553440) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 8559964871516177481748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 126450682740788) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1103490770423824406) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7305631313796454940698) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 1053958868151468043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 126451891093558) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972369477) (lf 134704133767248) (lf 48933972369477) (lf 48933972369477)) (node (lf 16376496316) (lf 7453277332776530870314) (lf 16376496316) (lf 16376496316))) (node (node (lf 1302559) (lf 963872580610506776) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8043744298613848326220) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 6272559594774731063308) (lf 52232909938719) (lf 52232909938719)) (lf 3260711))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1908903) (lf 1008892085954936860) (lf 1908903) (lf 1908903)) (node (lf 128107132035209) (lf 1103464381204840456) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394310) (lf 7674638249566820237332) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731940489) (lf 9060614168) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1035944469373550644) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103475378200330276) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 7305649331493499338784) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 123154362925152) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 963872582355566650) (lf 12685107373) (lf 12685107373)) (node (lf 48934106488855) (lf 6051198663690790535176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 7453367408067613327408) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 1026937269984591896) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 8412679184486756958292) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101198496) (lf 7453160222693544607756) (lf 15101198496) (lf 15101198496)) (lf 3260721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 125351842578456) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8265123247394833252438) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139264581) (lf 8560054939110678544396) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 837764096207568940) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 1103486371706159116) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 6272631657866327261206) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 94565516541963) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 128650914381876) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 1103496269324222506) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 765702102512386084) (lf 2007267) (lf 2007267))) (node (node (lf 837756402579759250) (lf 1008892084880637976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564833) (lf 8043735289215570313288) (lf 1564833) (lf 1564833)) (node (lf 66526426882121) (lf 720650713075810312) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 8560181070686570725444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1053928081825628188) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1008926170815397978) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003056068993060733092) (lf 909804096851623948) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647179) (lf 3391859) (lf 647179) (lf 647179)) (node (lf 1351106279510458404) (lf 1008900882047959084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 1103490770289606676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411765419) (lf 7453376400973216923670) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 954848892909928580) (lf 102263642062906) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169328347856916) (lf 117655261069366) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586627) (lf 1103509465208782916) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 1071946878650351652) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 109955995041816) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 50033349713947) (lf 891787499318853640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 1044943972181147718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 7896161312436369653788) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745161) (lf 123153356292192) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726957799) (lf 6125039689778361270292) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 927837191354318982) (lf 3277185) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 102262098051124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1103496268250480666) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076833839) (lf 7305676349792728727578) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86871553228934) (lf 1008923973335646294) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559979) (lf 7822320309438543102010) (lf 105016045559979) (lf 105016045559979)) (node (lf 1531272257522515988) (lf 134705744511064) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2015422) (lf 8560172049193664806954) (lf 2015422) (lf 2015422))) (node (node (lf 6375612447) (lf 918844280247222296) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 981896877006602316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393488019486) (lf 7305577262904345001996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195179))) (node (node (node (lf 13490004101) (lf 3539291) (lf 13490004101) (lf 13490004101)) (node (lf 15637815461) (lf 1026906485001322524) (lf 15637815461) (lf 15637815461)) (node (lf 1044945627757707400) (lf 1103475376321282056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 7674728321559367811092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715081) (lf 774704900767711243) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1008923970718318644) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1103492970386636836) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 792721501253402656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 123153356161035) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 8486511182484352008250) (lf 12684992669) (lf 12684992669)) (node (lf 103367511432038939215052822) (lf 7305577260705321746440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 116556286296088) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 8265123246295321624660) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 126451891093528) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8634085150467459645526) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603338648727339044) (lf 8560081960708442816524) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552835717) (lf 3441003) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 900814491527741484) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 134699570364428) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108541542600) (lf 6272640665065582018582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 7516618759) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 102262634922038) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 1103490772168654896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 792723700276658212) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 85769423388696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1450145) (lf 954873079682203720) (lf 1450145) (lf 1450145)) (node (lf 66526963769429) (lf 7305658325498614562824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 936856480538820676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 954848888547098652) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 1026940569861783642) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273482279) (lf 76972122898444) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 647215) (lf 3539315) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1035922479812231212) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 134700107284500) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458493610) (lf 8560181045397803286550) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 116558702747780) (lf 109959216431111) (lf 116558702747780) (lf 116558702747780)) (node (lf 30239992635415) (lf 1026943867054456886) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916739) (lf 134703462678598) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 8560172046994641551398) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638229) (lf 125351036878872) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 8634112164368642523208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558295504352788506) (lf 8560226073697495678984) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 1044946171204403274) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 954848890426392604) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 1053967665184194660) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 7453223277486374420500) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 85770966892568) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1035937872303685684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1103478676466827296) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 7305793443383040573466) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 1008926169741606923) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 8486403096093294919738) (lf 105015911276699) (lf 105015911276699)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 909820589526040618) (lf 991329) (lf 991329))) (node (node (lf 4228112407) (lf 1026930672914726936) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1026932872743518284) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 666609716973174796) (lf 53332690018337) (lf 53332690018337)) (lf 3391789))) (node (node (node (lf 221195) (lf 3342687) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 1053928082765594652) (lf 1450121) (lf 1450121)) (node (lf 50033081294923) (lf 1103492968507588616) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 891794096388620308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027071633) (lf 1008892087498440732) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1053962166686400564) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103509463061299236) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 882793493800976416) (lf 7584161873) (lf 7584161873))) (node (node (lf 85231410240267290920763402) (lf 126451354222603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1432179320012783646) (lf 1026922977138868282) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 118211594469526) (lf 8559955857719852957704) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326217) (lf 96763332198448) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164750401552) (lf 1053959967663112216) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412670170696942895236) (lf 8486511196778003169364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459523) (lf 6125039685380314759180) (lf 7181459523) (lf 7181459523)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 119854821228568) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1026937270790029396) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 8560027917512914272268) (lf 15772475619) (lf 15772475619))) (node (node (lf 42333143932933) (lf 3457381) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 94566053478444) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1103512759717183496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1044916484390453268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 85770967646236) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 123153356161076) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1103490771497566246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 8560181050895361425440) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 9060679792) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564859) (lf 1053944575440011322) (lf 1564859) (lf 1564859)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 8560181067388035842110) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1026938370838528086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 882782498684698636) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828892453732493) (lf 3244399) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 954857686519414828) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 1103469879568367636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630363545428901930) (lf 7453250300183650320406) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 8053489675) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 112157702848566) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1103509463866605616) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7674737337554715590692) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 963864884028997656) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8412697192288196706376) (lf 5033746499) (lf 5033746499)) (node (lf 66526963769417) (lf 855758701897170952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 1044942872669569092) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 837755300651417628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 8486529217773582450784) (lf 44535120437257) (lf 44535120437257)) (node (lf 56631493189671) (lf 7010438369321756573716) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 116553870131252) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 1103473178237517846) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 1044917583902081046) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832446984211) (lf 963886877550231636) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512780695877238806) (lf 125352379449398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 134703731114058) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 91265774059558) (lf 2007277) (lf 2007277))) (node (node (lf 846764701413228684) (lf 116553870131224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 46734412161093) (lf 109959216758856) (lf 46734412161093) (lf 46734412161093)) (node (lf 120410617757850) (lf 5903624713299868942348) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 127550328914008) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 981870488190664732) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035269) (lf 128650914431082) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941351) (lf 8560054943508725055508) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 116557292929048) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 963886874261880884) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 134700912541728) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 909811793030365210) (lf 16040943823) (lf 16040943823))) (node (node (lf 48929945346057) (lf 1026943867054456843) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295844155546) (lf 954865383100809274) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1761367) (lf 630578720528236552) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1071950177185234986) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 112158239719448) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 1053954471044661324) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510223393) (lf 6493929530858903093260) (lf 6510223393) (lf 6510223393)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 123152819290136) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1053958868554301524) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442787) (lf 7453250294686092181516) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 94566053494828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1103473177566429196) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 7305631311597431685142) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 963864887317676076) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 126451354222644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 1103509463195516966) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 1071944679627096096) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 900805692213133336) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 918844282663174216) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 675614717204676616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 7674737355146901635140) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 900805692213329948) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 1053959968065929302) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 891789698342109196) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 963864886311043116) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1103478675661520916) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900137643) (lf 7305793441184017317910) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670547) (lf 9060679734) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 116556286296118) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1103490773510832196) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 936838888352776228) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 94566053412888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 8486511190180933402696) (lf 14161584323) (lf 14161584323)) (node (lf 103972048137830297584074776) (lf 8560172030501967134728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326235) (lf 936857580453101638) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 900805695434719260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 1035951067651424352) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777123) (lf 6125012668180596998164) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 7516635188) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 1103496267982045206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1067481769849749676) (lf 720660608680460314) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 116555749425163) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 128650377510966) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972369429) (lf 1103509466014089296) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577847487) (lf 792726998811541546) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214846491) (lf 1008908577555300376) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150469) (lf 963882477960216652) (lf 55530505150469) (lf 55530505150469)) (node (lf 12913153249393756520526) (lf 6493920523659648335884) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 1008892086491807772) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747652) (lf 1103469878763061256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266394278) (lf 792714904183635988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 8053260295) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1053958868151468084) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1103478676735262756) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 7305658338692754096160) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233353) (lf 123152819290123) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 963872582892437562) (lf 12685107357) (lf 12685107357)) (node (lf 52232641372183) (lf 6272559592575707807752) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 882802289893998640) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1035944469373550616) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8486466160781729382484) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101198496) (lf 675616915825278988) (lf 15101198496) (lf 15101198496)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 125352379449368) (lf 6644097059) (lf 6644097059)) (node (lf 118211393167559) (lf 981902374027870294) (lf 118211393167559) (lf 118211393167559)) (node (lf 55531981545509) (lf 7305703363693911605260) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 837764096744439852) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 1103490769752735756) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257893) (lf 6493992586751244533782) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 94567060668460) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 8053981236) (lf 1450159) (lf 1450159)) (node (lf 114912724066449) (lf 134701583630378) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007251) (lf 765702102915039268) (lf 2007251) (lf 2007251))) (node (node (lf 981871590655615122) (lf 1026906483658555416) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819243169) (lf 8265096218100487585864) (lf 12819243169) (lf 12819243169)) (node (lf 48934106505241) (lf 8560009900915381501960) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 7674755369545411149892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 85769423585308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 1008926171352268890) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074083391570215076) (lf 936825694213242892) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385031) (lf 3424627) (lf 385031) (lf 385031)) (node (lf 1351106279510458380) (lf 1008900882584829996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495237412451287052) (lf 1103492969312894996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 129207851638955) (lf 7674737329858134196246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 116558702747794) (lf 102262634921995) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387137825643986964) (lf 117655797940278) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586579) (lf 1103512763743715396) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 7305703377987562766374) (lf 7986798647) (lf 7986798647))) (node (node (lf 86322065875085) (lf 116553870114840) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 8634103157169387765832) (lf 15235342531) (lf 15235342531)) (node (lf 1558297154224275530) (lf 8560181037701221892104) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 1071965570348023878) (lf 3473693) (lf 3473693)))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 8412670146501176623132) (lf 15503515811) (lf 15503515811)) (node (lf 99135754527527676485877828) (lf 1035953266137808996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 7305631310497920057364) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 112159246352395) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 102262634922036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 1103509462390210586) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503521126143666995246) (lf 765696604954247194) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963857191810515078) (lf 117656804786262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559963) (lf 7896107285733515526202) (lf 105016045559963) (lf 105016045559963)) (node (lf 12544182333624451366932) (lf 134706147213400) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1949886) (lf 7674737340853250474026) (lf 1949886) (lf 1949886))) (node (node (lf 2080595991) (lf 954873077803057176) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 1008918474234003532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244331))) (node (node (node (lf 13490069641) (lf 3162463) (lf 13490069641) (lf 13490069641)) (node (lf 1351817) (lf 1035913683719208988) (lf 1351817) (lf 1351817)) (node (lf 1044949476249747592) (lf 1103478674856214536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870067985174806694) (lf 882786896731209748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 85770967089180) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1035945568885194804) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1103496268921569316) (lf 16040714443) (lf 16040714443)) (node (lf 7584211025) (lf 7305766425083811184672) (lf 7584211025) (lf 7584211025))) (node (node (lf 50029859676187) (lf 125351842578443) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1008908578629353530) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 7674512142180183867400) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 909823887658270768) (lf 3227913) (lf 3227913))) (node (node (lf 10625473221738958618640) (lf 1008923970718318616) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167502018) (lf 981901274516242516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 128650377510936) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1008923971792142422) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 7305766414088694906892) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 918828889500385324) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 981897982156300482) (lf 1103509461450686476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925227) (lf 7305658333195195957270) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 9060614196) (lf 1220629) (lf 1220629)) (node (lf 1450129) (lf 918844280247222326) (lf 1450129) (lf 1450129)) (node (lf 941365585509941392) (lf 1103492971191943216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 8560081973902582349860) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 85769960259608) (lf 1286173) (lf 1286173)) (node (lf 104466222547104) (lf 954873080219074632) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332287332377) (lf 747672310840082440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 8560226106682844512324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 963856087936057372) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1035947768579670106) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 1044912086343942156) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1035922480349102124) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1103509461987557396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062978719843958954) (lf 7674755344256643710998) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 109960223457352) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 123152819290166) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 134703462727750) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7674737338654227218470) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 126450682724376) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1035937872975020104) (lf 1613893) (lf 1613893)) (node (lf 14698561738) (lf 74773099642888) (lf 14698561738) (lf 14698561738)) (node (lf 3211553) (lf 1071967769371279434) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 954848890963263516) (lf 1368229) (lf 1368229)) (node (lf 110514274869385) (lf 125352379547748) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 7305658332095684329492) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 85763786211339) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 109958679560244) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103489671583268896) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 8560172040397571784730) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13745439023113) (lf 119854284357643) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8633977048683239768122) (lf 105015911211163) (lf 105015911211163)) (node (lf 134154714497220) (lf 6051162634893771505672) (lf 134154714497220) (lf 134154714497220)) (node (lf 925793) (lf 8560199070791429079082) (lf 925793) (lf 925793))) (node (node (lf 6375596055) (lf 1035937872303685656) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1026932873280389196) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338129) (lf 8559955859918876213260) (lf 6510338129) (lf 6510338129)) (lf 3440941))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 1908913) (lf 85769960947740) (lf 1908913) (lf 1908913)) (node (lf 58829174317131) (lf 1103496267042521096) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731273498697) (lf 7674755343157132083220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027202705) (lf 1026906483658555403) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 119854284357684) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1103512761596231716) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161841) (lf 882793494203629600) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590831888008332066826) (lf 126451891093515) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179319744348190) (lf 1026922977675739194) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135254360342678) (lf 5682272789415183171592) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178765) (lf 1044931877553242160) (lf 3178765) (lf 3178765))) (node (node (lf 10805829789) (lf 117655261069336) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 8634085149367948017748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 7305631306099873546252) (lf 15504023779) (lf 15504023779)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p39145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eae03e87aa8857019421547ab83020a4c4f887aa8f9f21ec40a47ad8f5a1f3a1c0c2ef03b20d2c83683810f9622fc409483d902e20f23d2c8cd0f4944ae8368289210944a603d80dd056200dc0455127804e0ffa892c063224707940aa512183ca0352862c02907fd3fd686282928f1b01147fa424f80b6093a05fc78d017d447e07f911d89e203525e6c56f179943ce00a90f30f0542ae855808ea2370c5c06a479591561e5288cc6fb0a11445e4118772a22b1e9c41251138c9a22d444751118bbe142a51aca3503f5424e84980bea21f0ba4836510d81fe440a885c8251073233c41c510385ea03523c3c057017e1e1c466877300de001c83850958bbe174a413c0bf212a05323c5c0bf0f0e1e2c46688bf0ee6209c8818408a213018c17b80d4a20f111c283407380e642fc0fd510183b201f4880510580ae440e004806ea0f70cfc83d510182120cfc85c50ff805e023a3ebd0bd0fad43f607184e321d143e626d8057074e43e287dc05721f310ec20547778eee22fc87bc7eb062143d642585088f231e4405f50f3917e1da2878c0bf0f0e23343b9806ea1df015c0b1814ca1db1a8424650eb8bc23ffa874c4410ed7015c3b550e78f0e02fa838d071049d22d646888b50e21437602b90dca1cb42f43f550e382c6438607090df80ae01ca86ec03300d5436e0b180e105c641ea86cc057006a1134036509f8bc2142a83dc057213e21ec3e7824d0022001c83d509f80ae1dec3ce909ea127424c1284789802a02fc3c48766903f22fc40f50d78216431a416c81710591eb643d87aca1ab416486650aba15602fa7ffc0bf0a163ffc3c350d3a17e07da858d0bd0f052bbe084814a94b714bc2e485b8851f01fc147480791a2201a51ac7990f8127c645587d8859703c416590b09383266c4e08aef024628d24cdc99b0242049452d499b93e2049c4cd486d91a221b2462c8c711891e3e3c780be90ab234442a50d1864a0cd280cc32506a11f4e3e990190615433e104839ea19b0c94199508d81de4232865c4f301a91f1e07687c6a19305e485b50c780c207b40aa50b7864a42da862c0bf0f121f52861c8cd0fa5430645f87caa17f1f0485ec8bf0eed42ce02d90b2a177058c0fb50b980b202fc84a8152a16f0ccc82a8350900b234c40250b58faa4264187500f8082403a859c03100d51e064678780a0cf419c18750758e2241d444050b180920282857c8cf0fa9424e84987caa147016c85150ad817e0234855c787119a1dfa847c0dd05620c3a3e3c03f01411dbe01f804103911d963e387cf0eca1dbc3b9882b211d42a63c580be8ed702fc3c3878b0eca1dac3b98827211f423c03750a7917e209a852c7cf10f620aa851c215049d42861d3856f0821427e035800502954276045830b21371e0484cc8cf0fd1425e27780d4a123424405f4799917e1e6284ac799212722fc3c550918f1a402c0a547ef8ede1fba847c009081542360dd90628f2f23343cb508b80b200cc0708163211301ac832c0bf20ca1dca843c8ab0f55421680d830aa0ef41dc3e3508383ae052a840c8cd0f8d1e9e46787a690472334411507f817e1e9c3c4c8cf0f1141f608581548f371e6c45587cca0f7052c03590798f2e41de46687728f27233c3c9507591a622ca839c76f0f9d226e468889aa0e31f3c05f876f0f1d41be17f82a2a0db0854126506b82260672834c30b20cf02fc3f39065919a1e1a831c0470141418610185eaa0bf1cac1f1855ea0ab4154402505d84460894393504186e6410282dc1790355416646187f591a21fd282bc21d00551ffe46987fea0ab234c3f950538a56155245bc145068921ae45b871090af231c42b47b190d6234c3d847a38236046439347718ee21e8a828c87310fe2032827c8d310d5413610485f0a097214c42fc8d310bd41261b28367065a0a82823c335208b1ed43fbc8c70fed410e1148301054141061028095038d40fe39c8593028a15c281ec7151fd940ee17f829ea0730bf415050378d920fbc26745258d8a125c267451d8a3a031c29250358e52157a819c589206314a42a9502f8032009c1fc502d86ca0da410d902b85fe0a82161c21b05860a7a814c38706c9409e08781329ff70ecc7fd502589ea0ecc2535023821604ca5edcbdb2043408433d868717c540865f4867d17c12f6e5ef8bdd0d022f6a80fd01f1b7610e46d9501fa02636f421e8db08003001c00082e3049e4076187901b8f8e406646687e690232334408501786e21d3280ac0c701a20832809c44f086e36da808c065084a1cfc211500f80be03d403c500d9052402e455879aa0131094328865b0e4d401e066802a843b087410f87268afb1cfc2be806509ea1092802c06509ea108a801c71b0e4215fa800c73d184121de46688769fff23344254ffd8e761a727fdc4f5093d160e2c1871d0af93fce1d68ff29ff313c4032845b075610927fbc05f09e2118c2124ff580be03e423480789fe712ec277849e9fe31b3438b8fef86ea1d327f6c3730e993fae3568fe986020a8a7f3c221053d3f9624086a6910723444414fe38e2e3f86366874c9fbf12042de4fdd8cd23f427edc111023607127ecc5130a3603527ebc11b032d3f567ea8c010b16307a7eac5910b3a2fc27e9c53d0a7e00aa7e8c22105fa096a7e7c5c90a5e16da7e6c5010a0a2f627e5c40708ad) (ReplayFast.packedGroup 6 0x42ae30290aaa3cf14ec2df51e586da1d32103c207040203528f1c3070ddd478609381aea3bf07bc0d6497f8fca0ae24bec97f12f9477614d86baa3b7180431951d985360d8a8ebc84510e147561928352a3a70c048e8c21b05414736040807b2399473e040807f2395473628184b492ff1d6c4bf51cb8bee1aa28e4c52b0b79471e03e808100f606a425a88450f6d471602d882b214e41cc854800d049d410682080d4a387012c05151c1874e11048dfc40b237b445c037500d80b215bc45e900d02a546ee01a80e3089a01ba3e7c6070d710dee172878f0f9e0dea8dcc0dd095e00e484551b7806a10d4205911700d93dae7b78f7308963daa7b7c435087e3dba8dac03f014546ce17d84f30ddd46c60898aeea35f07a40898194a35b1b3426a51ab8e7a1d4a8d4c1e902a944060e990d28a5b077419f814a825b4404174821500ae01fc01890b3020a1dcc3ba87632102430c3c9910f21460a4c39b833d067e17ec85b8351025a2024296886aa34f15042df51a5821a078c0d98194a25b1b0c89651a3832a066408d85bea16b0aac10990b4a3431dcc037519f8ad6054a8cec03300dd44ce3079132a337197c3328726876f0edc1da87269feb01fc175834b1fe9466683b824e93e30cfc4f8879b049945fe19f917ea32f13c421251958a72157a8a6c2cd2299464e435886f0b6d464610890dd20ee09328c7c45d0849463603081ed01a9462e1cc874ca3131cf43aa5187809a408a8c2c6c50d7d460e3738750a3031804318517f820a052c3ce9073221d44860309120a2fb17d430f517b8b6206020bec34b05d61e94861817d00220a4a0bec34b03b205f28bcc38501a945de29c905ea2eb0e8c204513983da018489c43a98752206a8b9c6fb0db545c685f81f89f7f3efc2768fbaa2df0c941a7516d896202328b5c4f10845428607790a0a2d307043a6516780520fea8b2c45521bd407617186410dea407412751638ade054a87ac87f21e9458601282468f2b028405281c1224500563ca8014a2bf1afc300860f048d45761d5842aa2b7159c8acc63b0855455e10e8246a2ab42f4037515389f20eac212510181c60b841559100a2a31db43f9514f89e210aa8a6c4cb0149452e36382d4a2930c1c16bc4f901a90b4e16b874b05a5451e088905ea16b0b8485a8290a28b0eac22e83fca287012407782cf037f06fc050514187ca1b2481e8630a27f18b41fe486790ce22ca89ed0bd00d544ae0e781a10062434a88fc0f309920292883c3ab07f94406109803305221f5c03550ff8d8e0b623e9c07f0556084c3e950fd8fae01ba87dc1bf0e990ebe1d883af0e4d43be39e8750a1db1ffc3f950e785c6436e06e80370562424a855c603005542960b19082a143448c28f509f84a24294205509d80b644aa039c05700e51f4e17087d2a12701ec84e508b80f642aa838c05b20e1407e02d9092a01301948045013810243f23b2c05d0ec923560e8908a8afb15f42bf438180b60e02469c0e5220d234626f909e919f0b9418848cd810243b2463c4ed0bad22fe1779100917b139485048bb8cf2407a45cc065223d22c60e890ee915f074486d48ad89ba43ea455c07b21fd2296228901280df015c037406b80ae01aa038c05700e101b602b806c82fb01f40be424d80b60932047c07b011d0a4603f829082ff01f40bf418180fa0602206c05d0819102e02e840a811701ec045448981021222204c05d0811104602e8410881f0174207425380b6094a128c05b04a1054e02c8152829b01640a6414f80b2053a0a8c05902a1052e02c814a890f0204243448b8102122a046c07b01190a4e03f8292891b0204246486b918e21aa431c8c710c520ce46388329007231c4014885918e2212420c8d110811f7646887dc8f6723443d94769917e1da2449c8bf112521fe46690e68ec723343b14837919a229240cc8cd106d203e40c880e8ffb20643fe47e590321f923ddc8190f7521ce43f887290cf21fc433485b90fe216a423c87f108d1ee643f87b8875322c41d4489f9162227a422c8b1108920d64588834910f22c4443476d91a61db244cc8d311312236469888c902f205c4574897902e225a43ec81710f921a640b886890a3205c4284821902e208243dc87b1159225643d88948ec322ac3b04879915621e23e1c8ab0f851d9e4678766903b233c40e47c5919e1f123b0c8d50ec11c4645e8710916722ec388481b91721c423b6c8b30e210ea640d83a8802b1db400a47698ed200523b3c76700291d8e3b18014a1a7038402b90d2a21f016c887508382120164841513b809a04ca813c04d204d18ce39486329fbb018c7ee425b80c6096a2b0c72b0ac11096032842482ab01840aa415b80c2056a03cc05f00f10566030815882af01840ab46318e5218c231cc7290c7118d639486348c6f1ca431b45658e5615922afc72b0abd158e3958562884f0194213442980ca10a2211c065084540161d990049fa3018c7e85139860e432a3e9c7d3052144de0b781f8877b180c1de50d3a1a601aa89ac1e520fb018483e40738bca114403951338c1a00aa898c6c50e9944be3fc87e191621f82859c0e3216544b630086bea247132c3a650998e9a1b24123506d8d921d32577c06122451f2e17280e706150dfe3e588bf10260dfa3ead0990fa927c60ec805b067e2bba40ac75f03f5)) (q (ReplayFast.packedGroup 6 0x14142168ec4a1b7018c7a282e300c23b0c06480c102c63c2c106819f0376436c71b532d8e7e4cc233ad32d0e9919c633a871b0ce14d1e3669016a67b169c2cd858f12a24cf44ac513f8046005c89f5345801e1042766d3451d9a06946ff5345834e06846fa534382c6392a9a0c06500c23a3c0af8e56a66b125c35c45058a0a4cd299fc211263949e60eb9278a67b1cf4998533b8462188299ac75d130d24a699a8928a37f004c00391bea6730f5440e8774a66f17d430d53358a0a24aa999c6cb202d4836365874ca36f0e8c8db4d9d80ca018c02f843708a23672872d151066524ee90692229273439418748e591ca24ec4aa85a9127124ee2c985971275239647588e50b1e23a2998c06500c214e42c04d8f80ca018402f8dbf1b1e15b46da4ec580c201942c180cd0182148c7e08ec51f5e10fc2b68938a65f094c3cd8152a65b03240608373041948961ba9224a6570e1c47bc36b073d237647b88dca653049486887fb10b64a7a993d29521a14c960328063264717fc3395321819a0304291531f8d6a1adc336531d85c641c23b2c765049d4c6e390872504554c6608c810f03894c5e1b68364a62b0e8c2188408a6270844988c2f1049d4c3e20580bd049d45562839155109d4c3601f80ed00f14c2e00e802300524c267e98562a60f13e4212530589864c0e1d6849ea603041c0d2817ea5ff0dbc3a652fd8b66060297dc1d70212054a97cc05903be1e3a97bc3bb0e4d4bd61748252a5e7013c23b83faa5e307740a952ef87ea013431b491b8416246a976c3752583071c0e5810d03392bae27b86b10776128252bd1fb0bd644d49604a31840e17b24cbc89f10e123e644c87f28e131cbc39887330e121c143ae875b11f2228c4078b3f166a46241bb8997070e2ce458d921f137b05d41a84997a31243bc183837707160e1c5a5892b16361bac370834f06a203545a7828902ea05e41058a8d14820dd404981c691f32cfc59a918921de1b4418388f907162d2c49586eb0dc203545a7820b0d461204593891b8a3217b247cd0ef0da22d2c59c86e1234e2d3c23d86a291cf1fcc3fe876d119618543a248e391c6239c4cb812514ad239e090812713d9238e4de8a3102462baa46ec8dd11ce049c47148f7923623dc09288f89237048c090891a8f631ec40d652eb86d61d32974c73b0ea1453e23a914f08f14b9e1e592e58bee186a971c7070e124a62970c5410b7e484c2c250cf8e96433a96fc1e7247d4b763a592db838e071402380a4a42f180489692170d714b6624b84d4a58b17fc96252d789664b564238888a41f18cc3188051241d10062fb84010d454b4e36985f90d454b461ba86cd013e0b62967c3db07da00aa893c019224d4b3602580a8a59717dc30e920da41a222a8ccd19900dd4b26091929ea58f181c37086c0a58b1a5431852c386ee1d4a960c539257f1cf42bf52bd8a2a17c295dc6d10ead4ae645992b790b6154a95ac85b11654ace44387f8a5630c8c0908334a55f0c8c19a52ad89ce1b7443d878ea5570ddc1cf52a98bee1872953c4810d454a962fb82890d494a8e24085b6a543167c82948b78e7222da94fc5290b1a1552825c739028a163409185712096155294ec5f705124a6e24086a8a533155494bc335252b1ff442e52938a5e3f7a327c64f0e4d4a4614483530d4a4a3e44f880aa51b221c30d4ed9851205e476c51c189c6470289ec5f910d51f0689e87c0a5171ccc193833521da0d12944c1a51c014a1e02580a4a50b089c1148726a50701fc170878ea50348441ba80a2a217138c1d384112216123293fc0ff0a411d8e02d82110ec5463e1d5918ea4fb139c1d3864b082149ee325840ea4f304244135277a43e129a93ac08109ca21fa939c2ef03c242a2938c577076a10aa936c04724d949be2ed85d49dff49bc2ed85e51dfd49be7d085e11df949b607882bf014949ae0f5835f032949a607d9236a4cf13e4214526585ea0af4931c21b053d010e0218078a4c31a2c3438bbea4bf1a04342867d177149460309250a4bb17dc30f525b9fa20a1292cc4ad0956374a92bcddb02ce370a92ac6c10d8a127a929c15f02da3ab2928c0650b05493e27c8750a49b03f40778dd8a497137421d91bd081d492635090b4a48f013409c52458cd2096a921c6a10911490689e8782811742c404546db8d421b6a91fc2ff01a948f636286baa47704140848dc4a47304640ce523783ce0352413c059104d1f5e3eb828ea46b0ab4919c215051d0dfe10982af051d0bae1758215067e0dfc1295231863a0dc4366809705b11f56170830b0faa0a3a148c2e104260aac148522f89d618fc205522d8df60c42915c1e90226055a909c4f5242548a61af903aa44f0b3407880a4a44b027c0e552238bea1872910c5290b0e155290fc5410b8104f60868194826f04f400c8136a43b1c84318521b8a76417a90cc53b0abd485e18082c2a42b03cc290521387661092200c61b110a22721fbc3f7003a1002908c0f30149483e1d683f8a41b1ff4199520b83de17aa904c53b0ac1481e24b91a6a40b2154441861b0e16154a901c53b0ac5480629c8562a3ff0fa42b251fd913e1aa28fdc5390ac147e61f78636a3ef415486851f58c021ae28f9c4970b7d47c60c685c0a3df181401551ed80fa02048e4852b10de215c2aa51eb87ca135a8f4c1310ac5) (q (ReplayFast.packedGroup 6 0xb3e065806500c200840d388fd06de0dd414f89111d4a0ab41578eab04e23a62163c06500c20b1c0e881d51d750b1e21680cd0182148c6da814302d2038401887c10bb236d40a1816901c20324032806300c2007c0fc819f034e0b1c7048ecd1bd60654167835706b2387c8bf8e0c859f01940a18db5058e069c21682cf1f5e38942258e2c859f019464b874c858f067c032842d0182005c05184c9097e0b1c1678d2f1b450b3e032844b1a7a10b46d142c78182067c00b80a1034205a4070803101920194031806100aa007c16382cf06da06547708ed11daa3b747698e8b074a437408287670ee936d6032805f028636d47578db28ecf01fc10a87669d5f017c03280611b12058473dc58311d139e61cd874c9cef1c742b04db580be01940308d891b6a15ac6d94e698c62397e390856292e7163c2ca89729c93190c17180e7238a104400780132639368e3a680cd0182132c28f4d7588724cf26b9c33f115d25560b1890fa2e201aa46dc77300d52366158808e880b084412641bd90ba1ff419c414382864944031806100be4d740de8e79080a236c2748d8f121e36946dd8d8d1b3e03ac171856f11b209e497c8d9b20e60844126833f1b4e17a41ca932c921f494421685e911c9236e032805f24a201846d88db31b12176c2b585e912a91016928806500c2101446d84511d6e059c9b248db80ca39f46ce80611f5a3dcc75c84df05c609e49aa85e926ae3c142f088db11a91016928806300c235ec21f843b1e8a3b0c7bc82791ae63cbc2f490da837b10b4030890f26a635d421a843f214606f47258e7b1d6106f6216890f26a635d421a8441087e428c0de8fa31cf63a1a0dec1431aea10b49ae890f26a610d421f8da3214606f473b8faf269906f60ef842d087e10d48519251019a030402a81bd0a3e12a49b98f6f01c635cc034816304f23bf479190a1080a389a6d1c0631cc23cec0de93729aeb243c9a9842d00ca018c6ba8f411cbe112c0de93731e7135d64879353085a01940308da3199a3ae4724844b037a35d47574da3a6ba243c9a9842d00ca368c7348f6b1a3a39ee0de8d749b47050c0ef890f26a610b406680cb0182019402a802105c6368c0b381631cf634f478281bd0e9a3ebc7c890a126b6147c8d68e2d1f561b1427282a123720ab47ac4da385c6243c071814303be4d4c928907b1b464d962b588e89b4701947c28d99872a17aa6b9c4e900aa077c2b788d91ac7038c171887f104e1dcc002806a921f4d4c6b9935d0286494421680cd01960304032806100be005c01081bd1ac632046d28db31b1a15bc28f8da30d9a1b14265890f054236646b34da380be32043a64d63828635cc9ae8d629b434d843a64d65887a11246d44d63837a494421680cd01960304032806100be005c010851f1ac631ec6d18d890ad61d3436686c50996243c1508d991ac9358e060842d019a147c0de805f0ad210c49b993651b42017c92880cb002e00843a686cd0d8a132c48782a11ac6366684c8d98a6e74d846bacfaf0e9906f60de85ea9ae710b4032805f1aea31ac6bc84311ae64d467d780cd0182148c9a6c74d073617aa73cc065269a4d4473c534d80ca017c9a68d749b1f019402f8d7b1176363c21b8dbca6e34dc47c884551f294dc6225844d1f694dbe21a8441087e3e8a9afcd3b088e34ba9aec42d073a17ac9908ec49af710fc6bd532da4a2018402f8d951b7636342f0856f12a93b16184806500be09fc76288a5265a4dbc6d8532d887a10fc6de4ec59b1e35ec9b74d8f80ca017c45d8dc09af710ec2208fc28287363c762843b088210fc0a18d7b04fe3f0a6bdc42d086a10fc85184411af63ebc8c54d7b84fe3e8a6b0c21520e1050e6c78ec5028635846bd524184620ce47c9d2b30c41050e2168435087e428c7c98142a1474d846994f93887e10d4216874d1f5e3e820a1c43f088210d421d842d00c6018402a8023002e3f0c7a28d4d1f3a3b0c7bc874d04f2038c31493591e5e0fec996803309521b342668e370562050c2024ec59af63b147c98d8e9f670ba48514faf819a03049ae4f118dc21f3a455c0e300ca018c7888e0900660ac492088aa9ac3007c00b8d609f2710b406680c100ca3ecc69f844b08a23e4c7d785eb037a4d7a9b7c0651cfa09fc7b884511ee53df67e3827f1ef923860ee907a828723840a1890e837b007c00b81bd02654db61b68194a6d71f143f453698182033428f508b9b6e10c46d7440585c60844158908b011e10143c19367a182093a9b2c06500be320463d843118f135861b981329abf032c02f802105520a7c6cc8d5f055635826ccc2ad056236629b1c6e10ea54cb6996869ca6c3008c00b872b0e520ff26c7c05f1b7e363c92888e90b5a25629afc74d26bb131c28f535b819a030425e851ea6b3008c00b83fd0d920fe277dcef908763bea9abc0c901820194106819f0376439c7164ec59d8a25b64b689729b3b01940318f411b3a3cfa9aacf2908a23c9a73ece7d08a2114c7da4e7d9f5a11547d8496d8eb625b273cce7908a239ea6bdc0651af639f29a9c42d26414d4621f843b1d0535ee6bd843f1d0935ee02f8d7aa69f1d143b688c0a69b35e421b8d769d8b1764762533d886636aa762cec5085a0334060852326794d2e2ff8632a6931c8438d8580a67b141402f933d1b754cc6177907a9d8b) (ReplayFast.packedGroup 6 0x1f06362860d092a1ae23c9c21904b519d614d82d48bfb0b9407587011ffd141602580a0878316342c985991805050e325931080ab0184216805502860f0421f843b1d864c840a18055085a0f0421f806108763b0c21a8eb11f5e33449a643c180c2017c2168c6d1b1a10dc2188d8b26a2361a1d4c52b0aa50d5e3e4824e868309fc1d442c386aa0b0a167c07b0102382a0a1c143020a01540318341087e10ec0af82cf1b1e3d1413f8f7921661dcc3cb812d1f810b3e0a1834102be01540828357059d0d660d381a11bf10b3e2168055087e10d48518143023e3e843e082cf00aa11040a18031087e018c7e38f471c7a3eec7be807b074e42cc3b9876304f23cc21abc56f06ad0d0602a8341028605842b6835780ca018473d434180aa0d0402f92511b7e15bc474434180be01540a1842d02ba36541a08dad085e36ec08f85fd26410d0602f814302ba36540318d9f085a0d046dd8357072a369c19f892886af01542168143023e017c0ae8d950682363c64080631b3e0324011801f002e00841ce8395073608246d28da70e9a0cfc9ac8629241215841fd81970e4a3f8c26690292132357c485434180be32047d7934d1f5e19d219ec3a721e50b3e7d780c1002e1324282412d83be04ae2b7814c80ab04b46da8143085a0334060806500c20e741ac805524a63dcc22884551ee23dd428f80650fae385c06c8031095204ac3ba806a8257036403280611d56018c79b8031003e1e04046808f04f2067c0d28f1b1db60abc1ab8f4b232249ac19f8f6880ab10b41ac9361025a050c6da803100ca0304011801701c6235c0af810500aa0d043eb8d9d05c642cc3ba877b0f261f143f7827926aa084416784cd02560ff43098237055243ec050412b8182005c2a5812b033e0cf2167c0c10046005c05183f9033e0b3a1a0c0650182005c1a08e7d07821416940874c80ab235c082815f00ca018c02a850508aa3d0c85987730f2e14b41ca8f868a0b057c1ca85048f83008c00b84bb1fe648241fc405591ae057c0718031085a019402a8d9d21661dcc3ba87970f021f1413c93550f8238ac2288e2c8f83084401180170f820ac425482370c260fea02ac0cd0182147c25d84a902be038c018806b0ee61dd43cb878104f222ac17180550f830194010808d011e069446c82a9055a1f0476892291e25015603280551c5e38a40ef927491af038c0188065085a018475c845102da115475b806b1d7a1dd43c087d71bd64da4254808f056209e474c47d7a6c2033406080172142132494047c180ca018474c8f21020a14b21acc12d1b6a050c0328359023e4d4c2fec56504122372282c0e300ca018c0308eb91e823e1417188e0890b1214223844d1f6112167c784531f290f0621680651cfa3ebc9b843a984e218ca1acc35908a2112c7c743599f22111c7d643419cfa13249b842bf889a34ba096cdb500ca04b415f8ef30682019422a8f04868309fc78342bf82860194030812d1d1e04140318eef023e36d49a080c9003e42cc171877321861e5c2968ef7057e067c1a08dff1d9a49ac0ca8ef1069248d21a0c1431b6a04b403282bf033e047c9a080631dde42cc3bd87ef05c6038c0608017067b0284163c2a906150afe03280611d1e041408f934100c63bbc85987730f2e14b477b87750f8a1e4c3c080e3006210b4095854b057e3c0c1638ef9089a0f1c1e08f07011a37fc13c8eed0ec6020446b84bf1e010b1e0328023002e0fe425484c9011a37fa15fc06300ca3bbc071842d019603040118017004213f422384531df63c1c89f83f907fa3bb425486130422023411b8dff05520aac0508ef1053e48a41b781c4825b050c6da806500c601840708169058e04b415f833d03a23a7c75b8eab0a0a42cc0fec7790f8607f219ecdb5028605a4070803100ca018c030833d1e7e3adc7b8810521661dcc4aa87970bb222c44b98fac867b36d40a1816901c200c4282890e859f152c09542cb83a2434a15fc2c71d8904b61638db5028605a407080c9018201940318061003e005c0cf81a7034204b479f8eb71c563b8c0e880a1032a0aa41a482cf05960afc7938f5721ba084417487d6859f007c0648195069201840328eb700c63cfc7b88357216641ec3b98f83218649ac9198f56825b050c0d3819f1b6a05a407080650182018c0308017088e114c167812d1d3e37ac75e80a1055209fc7558357216606e63bd87ef061504b61638d9d03a2050c082819f003e36d42238453059e06840d3816901c200c40328055037238c413f8e1706ae42cc457907b0ee61dd41a0833d1c3e1e5c93588b11c1a01fc096876710fe14c424285fd075106e60dc82c71b6a0d64060801701460284366806509864d7c3a643598182005c05180a10d9a10b46d084ce86af019400f82e305de0ba47b4926b1e950b3e0d0819f02d2038403280c100c6018402a80171d9a3b4c7458edd1dca028c0e884c31dc209fc04084db1db642cc171906483730b1c2f882c7037236d40a1816900ca0b3c8958ee2859f36d40a1816906ad06e66da814302d201940dc82cf1c560d5e28288ea859f050c0d381b9059e07446da816901c200c4064806500c6007c3e085051e7e0dcc0ca835906ae3d5c7c182e920f51f060e880e112a90b3e0a1806500c23adc6f58505059d06e606480c1003e005c0dc936d0141)))) (q (q (ReplayFast.packedGroup 6 0x1d2c90b4ded83b64bf24cdc1df233d25be275927a92d319f4930496781be45b24a5c2f924d12506294904a922705a489548d181d22342467c0e7119d233627388cc918f078446348bd80ba22f2485c4db121524060f28156909319ec9114847860a491237cc0f32501178e08991a88bbf03cc8a642cf86d640a2161c6c323e90b0617f82c2835b1acc82141a985fa3f9a055ce3d00fa020403d807f128206a405586c70d8624544bb823105721f6c3f18805108e23fc25b8933077e0f344a782cf035a383c6fb8e030d5a0a741af8247009a158c38e8752835b02ac0d486c312ee38f4363891504621a7c0d682cf015606a436189771c7a250403d808100fe1b1c48a823105721f8c42387db100a23fc49984b50d3e0a7416084fd010217a448985df1e590b3e05581a90d8625dc71e894100f6020403f86c7122a08c415c87e3108e12d434f86af059e13f403d807f0bd2384c2ef8912859f02ac35781a90d8625dc71e86c7122a08c434f81ac8583012412341ad810201ec4a0807f122a0ae43f18847096a13f43ed880511fe24cc3dc904f095201f42f48913035a252c4af85df0b7506b603e807b00fe241405481ad0092178478b40ab835238f44a084a900fa020403d807f13021be42f18e351c1e37dc05588dd122a1b3c1678849101623fc499835f1c421d5439e892d24560cfc6f640ab80f601fc0408e0f128202ac05a80b305521b2c16089771c32473c18788a10fe2211c42884b7096a0f2428585db1c65237e38e87548bc71be471e81a913022504254807d0102240448a86cf10921edc405887111fe24cc2f1890511be252c4af84a523920eb41dc855f129d178e03e807b035a06bc09381ef023e253c4ae84ef0bda25bc2f185e71c71257625184a10a7625361d6856291bf01f403d88dd129a034c27b84f505420a8c0148229094a06342e08df31bf637d438e88de929b128c2508029077247c415248fb8c961d9237cce3d035226044a084a90e961be447d894d01de03c448a86cf1092202c47f8933070e0e7a4a6c98111f62504254807d01024a1c05380a5008e24543678849101621c447f8933129a257c2de91c90a4e158c4a741f98ef21f0c2f181f8929b06342e148fb928202ac05a80b3010201ec03f82a90d960b3416489771eba3d348e788a1061e211c3f884b7096a21441e4850b0bb63d6a37cce3d035226044a084a900fa01fc4ae80c701e603bc25184a10bda007437c88fb129a02a237cc6f9128125764c08941095201f403f8901014e029400d801d094a128406982a1129b252c48a86cf12662124192880b06a5252e3a5890d831a17043928368920326044a0808100f61b2c4bb91cf1142211c25a84fd0bd21be64b7808100f61b2c4bb91cf1142211c25a85df0df123fe03e807f23a923ee06280c7054200a425048f58602035246fc64b0cee25f2424c08100f601fc3f08845113e0ae425b86a9045a0efc2f985f90c6a1a5c4be46f980fa020403d86cb12ee473c450884710e612dc2dd83bf079a257c90c894e835338f437c81a90ebe244a3f2c71f06c506a671e86f9128201f4040807b0bd217ac27e81ef01fa080c10484b510921eec46f88fb035206b448041a9810201ec4a084fd096a21243f287bb095201f403f86c70d86029c486811f035223fc47a894984620ae2486c07d010201ec2b0856524123f5c7f98df691bf12a471e854b026e243436380a71292049409388de9293020403d807f1b9a1abc6eb490d9202266c8e348fb928201f4040807b00fe253436386c3121a252c11882b90fc61ee442384b509fa17b40f78209035a23ea489c941010201ec03f89690d8e1b0c489896704620ae43ed87e3209e211c25b83bf079a25242af807d0102149c29d85bd12b939f60c689548df3020403f86f90d4e4b4c36892e912f91be64a0808100f6228442384b509fa12dc1df875b239a228c3dd86f900fa39f44bd8975079a254c2b285f1023e08240d789089cfb1b2c48c46f9810201ec03f86f90d4e228c45087e5108e39f415b46f980f601fc74586f9056d3a2e040807b0fc6211c37b84b492833a2c3648eaf12813a2e74589770eb625ea745c07b00fe3a2c74f89410d8a260448a897fa39e08c44bf88a29d3f1b344a04e8b9d3e3a2a757c75b12893a7e03d807f04620ae43ef87f71d3e3aae38683329d3f01fc03d823105721f6c44c91cf0fbe221430e8687130a1b144a24e99824a4a7a745c75b12321b344a24e7d8e0612d273dc08100fe1be43534e3d92421d6c49341bf81de06fa718c6010d8618ca717d2550d75389683c806c9c3f05a401891009c2f0e8c2064e0d81e6029a705c2ab0f95382627b83010d6a1bba3b2d1bf0ec937fe10a92f49bd71cf42a0857a9b7f013409d4b7b8d0e1a045bd4db5879a49726d3c991131e16844cf435986b24a247674da38d121a0c3468c589af710ec24249df93c61a044ef48bb9af622ea6d0c369057a40b2452cd7b1b7a22946e04d7b9af639f26cecc0d079a2f8a6c7c67b0d121a1c5e04bb59776497c5da4d8b88a217942854d878f3605426afc21105de09324b9c0ed2369255629d85c092531c9c1d789118c1600aa487c3ab22d5242e1d284ab090d23f632b930691d71ad493b48e181f211b403c48dd844240e246bc73d0af522ae01e84450c320f523ebc113218d) (q (ReplayFast.packedGroup 6 0x300c5ec8eb718a62d042408323277a284443781251de54ee63ae875b27724f1c9e4c5a5141d4f1e3ae875b18a24d549dc852b17ae12049de886f10ae15549b8c125141d426684c9370a77f1cfc9df53c5883611da9e1c22d0c694f062ff8634a097106c82553bf883619ca9ded38d0b794eee3b6886b0fe620fc44e8333096e0abc35453b991ca3e1a9dbd38d1fbd4ed64228858a76714ac2dc53b1838a072407780a4a75f14ac7ef53ad803600a41fc53ab848618e29ced39d1e254ea62ce85a10b4a276a9d3c3e5274b1a6c318539d8b3e168c5d9539b86461ccc1a14eb7986e14ac6014adb95b62b84583859b15e52b6e56d8eb70b4e2b6256dcadb0b422ba2789ca1113c6166c4fa4ed3a73a3b4c789939aa7473f0c78685e11f8d4e869bf8362a73b4e8c9d0939ca7472fac6018595172d4e862c585a117414e7e2118670a73b2ecc2c48c20a7372fcc2c78b9e91cb23949ccd3950eba4e5e3af8b16a72b2c1c9c9c75b16094e360ba937aa64b17e436986a495931ccc3988ac893774c944dd859915e94e16138839ea64b16ac2c889b89de3079c0e24add8d1a2b72494cadb0d1a2c12472ce7d26ea0fd41f0836f11ca14e439e935f270a1cf439480cd070e46ac3a6862926492396778937507c20fbc252836f07d214741fa8729070e4dcc3a6812f0aba18a49c688e527124e440d9937f073e24a413e8427114a1d7c5e35391a6fe0d929c7c9af0b262aba9c6c51d0eba1d7c6228c6717d22f1c24084ff1f713bc69ba83e107de12941f48ef127171cf49b4532581964c943774ef186de4dcc09781591de24e0c3ad8c5117ae30d460f8b3f141e12040a28ec0a6e74dcc2b053898b5616442d389d8a70f14e481c538586de4dfc015818920554e0e9c185990b5a2e829c1c9db0b2a27da9c0cab114b62aba9bfc32d065e00aa9bec60504554dee84c9368a6f30ddc3aa4fff9ffe13529bbc2f505414dd69b9855e9de30e1c9b487e50eae1cb439d9001186e314c5a08bd9050e1b447788c4ea6e71c749b44ef186463f9429785f91de14dc61c3904906ce0c043a9536f8e621ccc598536d86c606b43935369870e1d529b2c3ef26c30eb4250535f8e520cb43028726a6bb08141cf4f758a4e1c3c7ba8562a6b705d47ef53598ce619bc9abc4f908453d0e3648f42a6ab1ca436492fea6a71f1c23949298e7624a2431c86f10c640fa9a8c3ad09494956431886e976f4954343868d176d495662d868b17853b6e1b58edb24a94d060aa8584a67b0224823532d87de157a990c1b70ac540ae1b4902b06c94c462278449087a3e3a97ec72306c54b163fb8885066e4b1430f50478646048482381aea5ef181411d8632a5eb0efc2af52e7a46a4972962c3bf023e158a95bc11f24114a5e3fb91a8a5134b9495b8888a50314a460c527b80a20ff2939c3cd240949be01282a0a4d303bc05052618e261c54336525f8ade377292ac3870fc9494e94b855aa49722544155245824e43ec92e50b3a16622228f7c3230e6e1db21f9c6390c660fcc8f75235a5660ce24c7c125131d48ce94b8e98a45b1cfc90bc41b0af547d61918231066547a625b92d50c3d471e95992e4a3731fdc19951b5809202a28d4c3230665467e1dc92f6a2ff162c2ce8c1aa2e3022425b516d8e2e1d328aac23101120ae28a6c323066d44fe38e85c0a26f0124051512ba5660cda87dc88911161ff442d90db066d43d627785e8a1e7090416a50db8e1e1562859c85b0ab5428e1bb87ff068542862a481930b81426638f82cea12713bc2504ef7824e3bda832cc4b0b0e309a828c3cd2061412e39f866ca0870ecc27a84a08fcb1f943aa50398e7a1c9a7b4c3711ed140b67e9855f0ac20eb4097802aa0531a1c3458adea01b1a1c3458a4c9fff129c27784d6929b00ac099894c9feb3fd45d685ad14113fd62d385ab13b93fce343868917893f9e1f891e89f8346942f54fbb80aa24fa7d7d05106a53e1e7c3875f0eb6300a7c3cc010eba304a7c2c027003a04e27c1d2950aa53df6012819c9eeb047c19a4f7186ee0d0a7b7c51701a93da618c82dc9ebb150c0154f57a0aa45ba7a6c85b11113d2e39d86769e8f0eec1d686309e8b16742d08bb09e870f949624f3f8bfe1a5c3364f3983d2044c0cb4f37845a18da798c8c30fea215419a8f2d8e1e1552793c0fd0a453b6e1c38eda9e47090431c4f218632090416e4f1b8e6e3bc278bc7f706713c4e2c885a717253c1e015832f1177151439348a591762292782c0eb21e93c0e389874c9e03106c6f54efda3aa4154866464d880e193277dc86b113a1aa277cc3e50c6d0f9e1f384d69def1ff49574245848a18da779c7f706693bc6435889c9ddf078c06a4995824a049c4ca4eed8eb63142772c59b0b3a2eea771c1bd0ab53b8634492e69dbb088417e82a69db71d5c3aa873b1c113b5606280c3054e00940ca4ed38b3616742c38ba49da316444f44ecf86360b72762c1ef25553aee2ce858715f53ade2cd859d15c13abe2ce859f13893a7e33d893a9d1703948aa4e3d83b23fd2039c0e500e538e606e90929b1703946c548eb89ee23aa71ac0eb2459388602d92729c33038489b42eb83ba0baa709c4df24dd37ee072924a9af7077c80649f185de27c246cc4fd1af519d63638674806f00dc46c476780b61d9a6bac4411ae937de9b793709beb) (ReplayFast.packedGroup 6 0x35e2a30c14d001621fa082c10502993a466ca8d8d02d23a426cac15d02be36521dcc3b9093d22be7868dc11efe3b1c4578f488307060c0e281e50239517e2b79278a7cb10cc6d9539d8a9216fc2e084a10316401a940cc1b25022fe20c3c1870b812e862b78ba0a71300c40365383a7124e0a88fc1170e4d358e025911e8b372a7455b859b15512e5e6b189d70b562e5a6b1c5a50b3a276a383c05b1ac5154e38385529e274e7478993e5180530562a983a90a523052a2ecfd3005604bc2b0545b813e134aa2cc3310e4d515e08781110e4d51560ba8862a8a71b1c3a64b19864a0c8c58c4e3d842a38f2a26c4ff2899514610380d501264bb2a27c5490b814d5698c8726921b0dd414d890d26aa1804363829b0d761afc27b849f075a090431b544d878e166c7ce51798a5e16f21c1c38322f1512e3639016a8930dd4049831d05b1511e2a384a0a88b0054a21c2090bd5510657c859515bd50de2cc89f2a86b50dca1a85a30b1a2e9254ccc131446163461949a3953216842d289a295332a642d689a4a87f16842d689e895472a8c2c585a5134d2a8e5518599134950f63ad89f2a87712f43a654398e7e19baa1bcbf313ea165c5cf543593c61624500543395522abc2c689aea86330642c68a069f273e4c199542f8cfa1a1c587542d8a2a17a2589c75b162550ae0c685c4a8531c742af5427957e08c458854258756109aa11cb170d122b82a10c5f70d4519fe33f8c64a82312045e8540d91861d12a03c52b0a52305a9c0c5f711cd475e1e691d694b7296c9c0464d8da619329fdcac504622c5a6cccd9923114ece2fb8231064650429c0c38d002a0dbc1048387073e0d8c17a82a100423aec9b4936f8e26505275dc2091d754db683a8848871b0dbc1c6818506c9475e1e58b90971b0f345c64ebb97ea17c25c6c3cb1719306e295852f17e52fd628c851101a9239650485991835005600a88e51d762fd46254997932e3f7a895c59122553aee3ae8ebaa25716ac4fc4eed8b222fb275dc01511ca2ba275bd1d7066539f6118912b24b92ffe1ee855e802b005452dc71f26d1005652d80151dda314a00ac0150e560dbc75b8e7d0eb6296c55a8e7d14b64dbc75d82310eb617dc00a836f070e0b3c1b1828726da2ffc3ef82b506120e7c0d98560a6db149c2b88b3e9cfb0054395836f1d6e3aec52d8ab70462005473e8c370bee30842978b410e7215c292ac73f0e4e2446304891091cf1ccc473460b8c16095c3394ebb9d761d6c52d8b04a4430f742b14ebb960e296e3ae801514b60dbc3958eb697ff22143fb83390666047c38694070ac5296e5ff85b1059e05d4910875f14b62b0c5478aaf270217dc297942094b705d41188c3314b621bc3fb8ebb23522d4275dc52f0bee3aea910cad115f6218c4e250e5877e15925ffc0150e560dbc5ff8eb78a720e1c39e936d23552ffe00a8e7d188617dc60c8ab106de2ffc118838706c62cec143940d113a4aec3524bff802a39f45804b3191f25012595c41b08dd0056472801516562cc45fac75b18912cc63ae8b2b802a239457acc4b15d31d7c62f4015a7160dbc84c818d002a2ba4595936f17ea30745558af5166230542fb8231064614ac8724bf5802a2cac3ad8c51002a2ba4595875b160a14a42c5936f0bee2cfc473c3230eda4ae447388c1066618643a24b2b86de42640c6801518a62adc6108eb7168217dc39c9221160d2ba61b79099031a00545ff8c03154a2fac5fa8b2b0bee4dbc2978ae9244308c42b8c32321c900561b79099031a05d40cf875d0ebe15c400a8c3306de42640c6817524422b0c6218b510462296c94b886ea44314a42fb8c4514b621bc75dd40b16a515c63ae93fb165d051e14386d10d49005657d8b01124e248c58a8ad11d7614a42e48a5b0bee1ce492a93b30ae221bc1e283d1028e215c435801524415086a05886ea83f16942c589f6a4ab1ce40a29254a7f72fcc5fc89f507824feaa0ed2950ab145468a88336a837149c97a535da6ba0352a0cc3cd07962e3aa0bc32324654a6609285a3253143b68768334a3af4acc92e45718ae216e2259d1d709655056367874ca82702fc43c85d0a8231db444092a8a81f0c8c0928334a81b0c8ca0585272589502e191873910d550260ba81c4890f1da4273883b090d45860269160a80f0efc30f54058bee1a92a01c323280308c496553ff8fea1e829fec48f0b854fee0a287390a5e49562e48a5b0ae349542b84417882e160a9fcc4f7233e129a7b7c50f1edd4fde4cb86a285af019416b53d5882e1bba7a6c5591e9a4b929d9d3d527654fd624084b290c714bc2e4886314b54fce1e69288a7e30c8c2959298a7df140425953ed838a071c9f5c04702714fa60929252a7cf1cd429492b8a7cb16a45cf53e3880e3ed29f0c3010ead4f7e08b8158a7bb034429053db8a8640e27e7d2551f9d4f6627784a2a7af11ec1df84cea7ab21bc42b83a8a7a74ec49e8c04b039140fe29785c9207d4f3e1f68634a467049491953cd877e4f0a472c36f11ca063484c447f88fe1a8a9e5c3c720654ee62a0935891cb23949dc9397a72e2c1a9dcc8e527271d749c941298da21d4200ac329002a04a2472c8e527724f1e61b875f18894ee63ae875b18692396472935527724f1c3af8c671f0e2fa42958481277a21bc42b8a232543049495053c791ca))) (q (ReplayFast.packedGroup 6 0x8c46048ee518952776ac289dcab4b011488355a38e521cac88355938ebe2eca5ccc7290e5656924eec7292b262e642d085a513c21a1c4ee4b998e521cac5cc85ad0d1627b25ccc7290e562e643438b9cab271ca439595a32b2656966048c130d122e7aac9c1252b25568e3948a1714461a244f15593938a168c5705585ab0a1ca4ac795912b42564c4f455a18e521cacaca559f8e261c5c0f2857eab231ca4ac685a52b22284cacec68114292ff65fe85ab13dd564eac98b0d0cf62c5aacdc9c50462285aaccc72b15e627d40908a5e941716742d28a0aab2f297c0928a38ab235634343867d2b214f262ce93c8ab2b3024609867b1819564e39489e9024a288c33d8a16ab23169450d558f8e261c5c90b558d8e521cacac68c058d021a1c602558d8e521cacac5cc070cfa302aac4c7130e2e01840328580ab0f29e433d8a7eab0b1cac3a18afb17e6049450046ed8e2a1c4c12c86ed0cdd560e2d289f8ab03049451149e9943a049458840ed81e603b423b49b98e56264e4dc8993024e27a2abfc56d0ad634faabec3252af70a241a9557983c64deaabbc6072aeb1b8435d55738e563fbaab8c5c7235e1612ab7d28505414b0e36892c2aadb1b8433651678036459aab5c047015155a6507875b1421559e3ad8a0eaacb09043658632aac71cec370866eaac315041dc464d8d0619326c4c05700b201746c4555f83ae073c6c0550d81c61c04a86555d8e96071aaadc1b921b929c63438a70aab31cac3a65481807e5202aabc0492421408e29c91fb0abe013c8115555809e157a951c52f2545421615880dd2109554e3648638aaa312fc0239210aa9f043408885c0aa9b0c04a4c554b8e9207126f9c1a7034237caaa4c6c32749551e6168a1d0b1a3032aa2c2ef04a1550e3219502a13f190c177909eaa83083ca9fc6b5054123ee27588faa67300d41d284af267254f606c806eaa770c041535539850e05d41a5836716d1531e27884289caf523c3aa4e558bd203f42f54e519ca23752727ce4f1b95394e6ed8e5303463962728ce5703463942727ce4f034639523f6c7c30fd9360e6c1816f298d360e6cd81651b0554de0128132aa6b28ac3ad8a28aa6704240a655318eb62932a97d457026554b61b981c6aa574a1414f552983d60d7c8d1552783a2058c0fb55258b62065aa91d285207554861fd80270265547e1d384e30815547606180d10a3d546e2779360aa3302244d75517832a543e00c950eaa2b0c9c1a85513950a434454a47d584260aac3ea435785d20d5aa88cdcf1b921f4c6e6550f804e0fea1d7c029004e0cc41d7550d85c20c42410c78d0be11e164108784aa17010409c550982b60564061801900f1541e27a83b30855541632093130fa2225c3475503a38a102ca80c00f29ff004c83854cb8d86532aa75c5ff29d51d9e27686de86af1d9c1ab54fd82160562a7dc1ed02b553e687a85bea9ef049c957493981c624e403754f580a24314123450989b61422a79c051048d53c622f82848c13182420f8672a9df1c9438f857e954b2a944d4859d134950ce5548ab70b3e26ba552c5ab0b4a2a92551caa3286553b67e9855ea9d71a5c31954e98a8a1602a73c66908e941a607584df20d153960289462a42b12fc90a504986de0d9438c92ff0d8a1b3482454e383c603f484b54e183c6065288cc0eb223143c602b90f0a9bf19748c754dd81d60c3c28494db90a21fc2455c4ab115504160ef856b020953662749314a9af0bf406a54d589c60e9c204422985460a7c11486b8a9a717740ea8e18a9a3075c0a654cf87221d328b1c1df22c5476e361869b23b55336363869b0c02090431954cb8c021aea418c855106153261f19286a98f058c74d54c581c601baa61c77900d953060ba9018a97f06343928364a97b41140d554bb8e3a47c2a5cc0cd01961b1c37750bf8d3e1bba0fbc0e103ee42fc03654b7886a3e7aa5ac96d0ebe261aa59c15f02ba365aa58c3250ed946860198763234143b619190ed068d47661b691d8a95f477414d92fca3bb1b1c8ee4f2186e23c8271ac2e71c6946b604f91aca3f31b248fc467586da19d201bc0dd006d4b6636292d89203042c48052ad81024ab2848c05921210dee0e9837aa13b0a2c84e54ad888e00d403654ab8f9a1de4a54c06b000e093a93cc07d24f1529e18e831501a952960208078a9471cec3768752a94314bc0bc85b8a93f46cc3ab549d8c624bdc967549b824e4342a4cc0fd2195525e1f48478a92b416c82290d0a927082ca47549196a21d6c5a7548f87160e2406a548d87121d4c17d90cea91713cc3a8548985ba0b6c18a82a6a90f024c76754858d7606a433b53e59bee36b49f28dc0a9071c7438f811ca90303b4052547f8c060f84318547d8c7218cc30183f8a8f71e9c3ba54798b4a16844ec54778cce1c9aa3ac37328e708240e554718a561562a37c53b0a7e0672a36c1e3033951ae0e581c7021a491aa27c04f02714e3e015818927210ad614482b4a6174e3c55b4f7d91f21a927a7c7fd11961d1278ec3e1261522ee39f88ba9e2b3df414f4e059c0a3d3c70d82af1e39381670282ab05623842702ce05055a3c529dcc71d2771062e0c5944ea8730bd4151539fa8724e7aa34c289069d259e01c8966a8cf086c152546583d60672a08cc19282230c2a31c3ad00554d0e7488e592686) (q (ReplayFast.packedGroup 6 0x352b17c349033e0652b16c1d305ca21fa886c2e305d2373c8868dccabef57dc6ed561d85c6137402e80eb09ee37746eb80812c3a371c0ea90a9214e2384b16561d8102137402e88e12c3a429c85481df03b6370c8d88dc4ac5b5854a6a562b81ea49346ae88e12c5300cc139562780664702b12c1571b85588e2708de0ac4313a46ee561da9aa159c92f8dc30bfb07940ad427381ca01ba007c0f511c2017c26e805d2c3a003c1d38dd72c4209cc27b96230c86372c18280d5039a079c6ee8dd10bb617f4b0f562391c21374b0d840eac43378471a961f84fa373ab0ec8e109ba09cc204961b8ad23772139d0a7109e20ac839882910f2238426e8ddd0ad2176cb0c8dcf04e637241338dcb0c86084412780b91c25586607587010a15585e155830ea49718fc6e995cf086648bc925868ea21718fc350910b2c2b15a46ed5613850219c26b0c07f1ac158460098142ac1f03ac178843b11f558366e9951b8976546ab05c6f50c82083c00682151b9a0bfc153835f1b8a377427681db20cd582637a864105c61b5a36cc6f50c820b8c833807f00fa00346e68dc5203a093c1af82ff05521f4415188170d3e1b62833c2e300b641c43c7933f20ce083c10a887b1b920aa46e686d9058248a481d869f06b640aaabfc641233255fab03cdc703aa3772affd6052bfe3742b02c1e11bb957feaff96039b8a58060ed8ddcabff37740ef87d71b854666001800d233157f604084db0f0d41ee6e1925720f557ee28585db1bb538d671a863f05ce1bec26e87e7106e1b72882cdcf05ce1bec26e80eb087657ec6ef95fd10561dec882922eabfb18fc43d86dcabf70b9c075843b11f6372c37d82631b9200cc3bbc77700dd238621b8dda887b07b40aa80191bb610dc21f843d1bb235744708ddea86710fc6ed50bba176371c57781131b8a07649d4c3951ba142ee0e785e31b893c4e0a18dd491530bcc2708423084a159c31d8ddd1bb6078436e8e1310f222a274bc6f30dea37646e782f9117119568fb90188c9f19543274e4388ba23f2049c3750126072a6f3cde71b5a10ec7ce4de7885e10d46dd4de39e262e5e5cb93a90b5a169c4f54aa58b4a16ac5fd4a8182ce05b40b78e42944f038485d4a25944a0abc1558de6944b378c1568e96934b2a94a1949a18af21c9a4c5c98b1342289c0928a24934304840918a80931726944c58127134139d692c8e74896312c473f84af1bb112c625884ab1bad57e61a58292abe733e46628cf32be632a20a8c1d10ada0542afbc4dd0bca10dc28555f59ab635043258d0eabe715b42a755f180a20ffaaf7c0470275568e02587290e56568aad6c04f0275568e1d695ac8a1312ac28450c58e521cac00d90c4aaff0bc43c34ccd999a34f465a957f0a9d350ead186410c86350aad1cd110c7e341a565c54f18d5296625f90429467012cad146db85da1b6a4ccc99914b204945194a8995962a241188b3cabdb04640ca54a581f25292ae3d5c7050957ae1b98136abd310ec2178daeabcf11147d655e5a41e0fda953c5f9254d578e12d8284abc305e494845718e6615c2aefc089024e06c2aeec5290b161552729c52b024615521acc3591ca54fde1f491949e431b2c79045b789024fdc2db55db8d9a3fbaaecc71f0e4619b2aebc089097157562fc95d38a5e47ba242c67908821212766c16d1d2137f60d28dfc9ca33b3472855d18556373aae7cdc90c32374a88ac36b06cd22f645e91151bd955b639d86072ad90fce36483f2ab9b484c8cb84d2ab9700a40138330ab931b2431855c7803601e2ae2c52f0902502c44e86a29cbf0fbc72f91f8ab87151c2df48e986ea23a2ae0c48f0b7d091636583f5048956f614d836d0cea0b6cadcc0f10145567e302823d23f1562634c9004ab031d743ad8b3e961332145848d4ea6bb1d7c5084991ab1226424fbc9f715e5271e3958b172b02304a4d8c43b088e4d724c6c9b1138e049c4c6558f89221ae2ab3d1af0afd529e33b869ca8f319f450d535dab723502584c43b1a812c1ea178b090d022c2a4fbc3cd15c9277607280e31a41251e25c92d50c4107f60fe806c924b08240e248e9a94e4d722a7c94713ba153c2a88925024a2c1c2ce85a10e26559c4fb947911d217ac2f487550ea208041838fd8aacf1c4c38b857b2b1e56a42f49566ab1f56243958991172d2c1e5838da78ebe288a583ca0111e2264450849b9897e03cc277851e936f03ac18549259d5e26dc4928afb13222c1a4dbc5a514a9251e4a389b70e563e1a4a3c72b2b12251a4dbc72b13222fcc3ad8bf09323462487785e90bd60c1cacf94988a9f26e4395872911c627744c885510a9e26dcade8127133e369c4c687330646563c4cc95bf8bea41d683a861aab7b26dc52a55bba31243bcaccc5e90bd650f61c4838b293129564e2875b138526de2d28125024628e24c8c9b90e5627744c88a55287a26da4c8c72b132250f60b5816d287a0a0c5738c6ea87b33a4573c39523112b6e124828494ab0484acc872b287926e639589b915b6169452a812115cd56e669a80512b4556de22584511a6156d610895b385c6093aad8cb9d0eb62e7aad7c279190956b626183fe81db11d423b80ed2b5713248e155a988b6118469a55a78bea47baac2c729161a049c53a4ee5824e293a56dcafb0e562fcc0938a628b371cac56d87290b36) (ReplayFast.packedGroup 6 0x372cb37863b1f66093c1288dcd041e0044b3a8dc3067e37440f38dc72bfe3772b3ac1cd01a2033c0f48dc51bba13946eb83b30d6a45ee15384a7069245eab37c797218659bc6e895f91bb959be0f381ed03d6371c6e1923b1bba22c427285672a0e375aafcc0b1017a03246e581cd01a213946eb83b32a0e41ec0f48dc524ee23ac34f8dcd042a57e2b31d2571ab9597e229966e8193598cb3580c92ccd5966b3e81fa81930324a9fc0e701c61f2e6e383811ab90326b3c81cd019e09ac136825f1aba377c6e480572cea1dec6ee87ef2cb2374417292751bae03246e181e51b8e382c3e5965d1b9a0aa46f082212a7d032613596591ba20b946ae96750ef61fbc1368ddf1bba097c6e496790f2e0324b2f8de11b8e078c91d830b025a0aac6ea8fdd1b995966b3c8797039a07b40f5967b1b8648ec6ea80c9029a3784b2c8846acfb17746ed567b839a07b40f58dc3247604ae0958ddcacf31dccb3a9662acbb0b9cb2e5675acea377c13482631b9e3724b3bc0e321b959d6b3380e32cca437ab39c06b00e2039422684411bb2374c7fc8dd4a10707940f18dc321063712b30c1e703da07ac6e396611b8559c61318dc8acdf137c8784e179c2e374ab16cddb2cd635741c08dc702ca370c0f4826b050609f46e28dcb1bbe373c03e805b01ce58b43f386ff119d59b643c8828acd7376c92b816f03ca371ab34c26d1b954be62b7840e81934be40f38dc70192058cb31c26b1ab94be61358d5d25f201f46e281e31b8e058cb3152f99aba374417981cd04ca09b412f8dcf1bbe37246ee80e30dea00cc27692f921e221ec220844d08a61b746ea8dd31bb218ec7fc566784ca373ab32c4551bb5598eb2f927984da377a064c26b1bba13b40f58dc51aba03840649278acbf0994b2f5661a14a3712b2fd65f1bc2033c6e7955b9aba374417280e104be3724019955b05520aac6e682211fba3f441508dd50c761ad48e08dd6acbf35740708dd104ca373c37a88cf0fd6097c85e90dd1b91597637a83108193034406180c91aba02bc17682f305ce37346e88dcf25be07b40f58dc71b8648ec6ee816304ba3724019806b0ee61e5caffd31d116149e693c931d8ad6376a8a4c06501aa48fc18182f91b9a372c6e7807f042a452407195ff2639596e17884d90db95966b2d86692cb1596e2b380292ca2596692f8dd4acab19a4b28c4f908551e4e22080bd015e0b7c1d396550c76096c3c980251b9200cc0378773104610242b396512caf07b40ab5655815e47040199638ac4f02bc16f80ff221222e427984ef1baa37846eb863f04ce357412e96271b91594e12e8dc8abef03ec890511189ba00cc22982730efa21440728ddd0dfa44429b5c30509f21bba925c4651bbd427e6e983a32495266e133826f1b9e38d46ef42819b9e0a046ef438184d6003e6ed95f71b960a0c6ef80f500be594c6e98449001e3764279899b1baa0e8c1c08dcd25be0c046e891211bba370c274833f213d0e066e582831bbe266c6ea86432bee003c6ec96531ba6112407a805f0702033c1838dd126d63ecc6e187d1105a385cae8c56702b54dae19f910f0fa220b42b68e169337003c6ec84632ba10e066e584f307025262007d6532bee372c1418ddf01ea017c0078dd509f2266c6e6936b01aa0e0689081e703c6370c6e88dc5067e0e029b5d5f71b960a0c6ef82fb1b9e03ac380827726d5406e80d910ea6d708541748dd31b92573c01e82ab2c2e4dac11b55d19b9657dc4cd8dcd042a0a0c6ef965301ea010c03c8dc92b9e007401693070c763ecc3e487c5046e09f4ae855f7abee594e6ed80450506377c07a80790f1a117c6ec800f1ba957de1418ddf1b9637846e996531bb6112413b95f6aca70a0c6ef86f52c3d57de6e495cf2a094cbe216844d084a0eac6e9499b89f203d402f92df0602374406a912105de078c6e18ddd067e48ec4cd879d20e61014b19499b9336376a8a4c6430c8237548a48de09153378437d80d3083622a2129c1dd00b20cfc00590a92172430400882528017002c006932e9153107c45452fb80fe085498e511f85be0bdc17c8dcb1ba2085419f82530f364bea782c6fb1e0937ee6f08d8b89da377246ad64d03f5084e3348dd50cb2377c06b80c7018603141098d5d01f203d407b8dd91b8e373c38082e105560c3c3f888512bed084e109822d0cd2375432c8ddf0c76035c0638033088201bc8e087730eea1dec6eb90c311aa1f143f78dcf05c20aac1488237061e1a7cae78701075a376425d84a091ab03fc6ec88d509ba13846ea86691bc1235607d8dc701fe376406b80c3006618ec03f8c891b1637546fd856711aa0bb46f086610cce447cb28d25f1b85447e0ab8115223d235602b88d510fe370c0e7922b1b89362e07d8dc701fe3764019865d1bbe114c139863b0ee61df484088512ca2372c334865d1bc2377c3798d8b1bb5594610982e9049d41de83b806eac9f137c6ee564d82c6592e0aa8dc2ac930b84155955aac8f44146ae56458ace15bcb1251b183be076c0ea8dc31b8a46c46e3564390463f747e88dd50c76196420784411bbd43ae26f90eaac8310b406b8dd9249a03e46e38d5d1bb658fe0b790deac7b512c153563b8726373ab1cc25f1b9158de34f82a6ac6b0a0c6ef563384ee3722b18c011049d5186427884b0f32518207bc05f01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2f405c80b701660b7c08180250dce0a8415382bd06920d7c6e48dc5042216cc6f687a90f5e1da443e80330ba635742f082509c4b0bc46f0800f09e644326c3c74f0d661c9a6afc7510e361ae251ac4f70d6249da4f8cddb02de21de1ca8dc68b9f357422885db01ca437c26f80e50ee61df443b88510a0e12a47fd85b10b9d234e0078156917f015c2ed84df01ca003c854887f217a212ca5688d30b5e495c2548ffb0b625744a0948178c820bc412787d1102e596a455c46122d50086012800f2c9618ec01082571b95008643480e5041e008400782f1115601fc0408dcd1bae0bd410d84f51b9203dc06a8d5d01f6371c127816321021dcc86e48ab85e21384072820f20e121a60ef8ddc909b13842758dd91172375240fcdc904c6377a3e5c87d105a374c3e58dd509ba586c98a47cb885a17940728ddd09be075446896190a0e1bec6ef84a91bc23fec32b85b12a0e159c2e845af81ca13f46eb84b109b6141a039c16f00e50a0627c800f05f603da125c2fb2195079e070816f00d906463e89081105a1dcc205800900e1054607c807881d30cfc6c39544801f003c6ee40c98702079c6e3400f84963574007842d0322376407281511baa03246e581cd01a2030c26f804300f2372400e8045084a374c31d844501d24cfc140424b801e06446ec81ed88a2376a007c1911bb2593c0c88dd9039a003c6e3824b1ba207b40f58dc3247637742f081e71bb615ac0a6879f10a221a4468875b0b5d092e0c88dd901ca092c074800f1b8e03246e5805b039a0bbc05f87c31bba1784b1681fa83cf05946ed40e98322376407280c91b9601f40598dc503d207ac6e18dd11bba4c74129400f83223764072824b0192372c0e6800f03c6079c6ae8dc51ba201f4177878681cb039407487ca84a30e046e3424b8c7605446ea81911bb203246e5824b1aba0e046e388bf08ca117c6ef8dd31bb619042f28de104a205446ea81911bb203246e5805b039a207ca838567109a02fc43f88791096141c2548ffb0b6217446ee484d82a237541d980c91b960bbc1748dd11b9a07ac475481f832237640648dcb00b607340678dd709620e94283884f109a212c40f883910fe22ac24482e905c6372434f8dcd1b9e086c15e82a0917f05446ea80d10186109400e8078849722fc0648dcb05de092c6e894d120f2598245fc63b02a237540688ddb2cd622fc6e9918f1bbe4044001966e917f00d4b374251810201f46eb8dc52a0e07ac8c441518322376426e81511b8607a46e2807d039a03246e5805b03ca371c07481ed1ba20bbc05f88791bba376c2b48e1282a3376c0c88dd909ba03246e5856d02a2371c00781e303ce35746e28dd101ca22fa0a8c1911bb2073407485e502ca28d40a8419184a2373c0c8827584fa35720a8c1650192372c0a8967b2bfd09461288ddf032235741c08dc70192372c0e682e301ce09d421684631baa190cb1095028f7f0cfc6af427581a2030ca8e80c91b960b8c1288ddf03223574067878d00f2010cae79553003600740168dc9042209d412787c90f8a08dc15482ab1b9a0a8436284d50d6a1adc6f0939f0dea315a13ac63b0c863fdc6ea425183220a0c6ae41918192372c02d81cd0322377c3df8dd103ce07b40f594d11b8e370c6e2923b1bba038403e8e2504ea37544f88251201622c42b3827f121e373c6e982e3006a4222128c1911bbe1efc6e88ddd29a207b46e181eb2476079c6e380e11c4a09d46ea89f11b8a01f40648dcb00b607343bc90dd1b92094405f49f189da13946f089f11bad09460648dcb05c6094213ac7bf1ba207ac6e2807d03ce371c0708ddd03da370c91d94d10322377c0648dcb039a13a42b7812d0e0e402c6e7877921ba09d2712c42d08ce11846e98dd5006a389409649f1876623f23dfd66b13e2370c0f28dc701c237740e696592cd627c46e181e51b8e03840f48dc500fa37740648dcb05de016c0e687bf0f7a1f0c857887f2956362c274863b1bc257e46ea49f1acd603246e5833f05de06446ef96732106371c0708d73232227c213ac2751b9159ce3ce90730192372c19f81911bbe07349988d5f01c627c66e4825184ea373a0c8c0c91b9606440708dc703ca078c0f38dc31b8a374419f966b210627c43ce900b000e41cc3bc96730c7655120c8c2510192372c0e681911baa190c220950305de3744a68967b20f341e486f4191acd60642a68c1e703da371c0b18dc2832306446eb808104a2376c808c0c91b96377422a90df0ee642f43cb8e211ba207b40f58dc31b8a15ac91d94d0832303246e58251039a4044216845b2cd6374c86f80350ee61dd43bd87a5103a22541eb8de12cde0ba41718dcd1b9e1ad40c891b2acdf59ac0648dcb00b60734844807d1b8a07a40f5966e87af0bc4abf4191883618ec22d8dd31bb610b48219025095214547a181910436573c348917f07ad06462d881cd019e0a9c1508349032237142e081810e4a042498b81ed1b8540461d980c91b9619e406880cf1912484c80290110c7659e46e98035089a01bc3b990811f663734b3e902524ee15040c89285054d59f630386b50cdd59e606880c32ce9094606880c31bba13946eb8251085a11346e996758976147a128cd8b1bc202c46ee84e91baa09443b9966b21bd59be83d8dd0abff0cfc6e84251a1021e943cb80bd0192) (q (ReplayFast.packedGroup 6 0x37346b0863b0ddd103e34f8607091a59441d38dd488171ac43b342678166372c20582671b9a085426c82ed1ba2016c0898dc500fa045c09f80af0206193c6ea84f509f237742e38dd71bc2076c2d986a10f1e103c3d59073221e2bf49458c428c9f194c6ec80b31b96102c1338dcd09b2016c0898dc500fa02bc3278de109ee37746eb81db0b6602fc43c90948c9f13640898dc5015e193a329c40b04ce373426c80c705da37440598dcb0226371405784f1227237546f0864f9bba192c0ed8d6088170bb46e880b30226045c07285d11bb213bc2e3840b1aba038c0708dcf072e371a205cdc501ca37642778dd71bba16cc2788de10702371c0e180e71b9e584c1c08dc71b9603946ec84f11baa192c53281f31405099e0898dc52c0213640598dcb00b6044c6e2807d015e02fc3c790a90f22421c83990a7107a099c6f0864f09ea13bc6ea8dd90c96584426c88e10815193e0898dc500fa02bc26c80b31b96016c05f90870f2220f413382ed1ba2040c0128dd7081e0a9c1a48ded1bb9103e6eb84d900fa02bc02d8791107a42a485e869f0586103c2d98ddc881f13640138019091a122c1d383a5095237546e983fb085a117c6ae89f121bd099e26c8103004a13e427b8dd51bba375c2d98ded074e099a176c0b31b96016c0898dc500fa04540578103004a0ddc0ec840f0ba2194c84382ed09b213e427b87911baa37746eb883d0b6637b41d3834b0c9e1232176c653210e103c2e881131b8a0ddc0598dcb022e04540128c890cc618ec8cd8dd50cd60bb46e6466b83b202bc0818027042a0d2c6b08fb30302138c3e485b11bae42bc253869f05250bb637082ec8cc7103c2e881131b8a01f405781d90166372c02d8027022a045c3318791107a194c8438377020600946448ddd0cd6375c2d98ded0696373417686b30d3e1c9c24683a71baa15e4b28466b9b8a19ac3b3c5c1094d19ae02d869f0d6a38f46e646639912377427484e51baa375c330d651146a2682329c40f0ba2044c6e281d90166372c02d807d022e04540578027003e003c3bc80bf09b203546ee8c8909be13a46ea919b2c824c1a2e8c01f001e035c07280d509e63762207c1131b8a02cc6e5801f001e378420780d701ca03546ec84f109de37546ee8dd70b6658542e8464f8d3e0bb46e645d1a4fa59b4463440f9bc2044c6e281d90166372c02d807d015e17446c580bf215221e4853840f0ace193c6ea864b29fe1042327c567022637140ec8027003e003c6ee8ddb118e384c2d885b31bb2375c8cb8f6f1ff5103e0898dc500fa02bc0ec80b31b96016c6c58791107a1e3c43d80271bba103c32586411baa377ca8384271156375c22e8dd90b66242c6e9440f815e1d9c34f840e8ba31cec2e8440f822637140ec83770166372c08a80af004a103a2e8c63b1bc2044c6e281d906ee02cc6e58117022a02bc0128c890e4e181c207c2ed1b9a362c6b042ed854e4c5c150425189d6266c6ae9105087609a43b5863f1bbd02ce08b8115004a322412d80b31baa02de331866b0e4d02ce6448117022a009412d82511bc218ec0898dc5015e02dc1358d5d016613ac081802501ca038c6ec8dcf09de09a46eb8ddd1bbe0e9c2d984410816442c4128dcd0f4e20e46f68267891a0d24b1b40b384d602cc6ae40b79912045c08a802504b609446f0801f001e035405b8d5d133603e46ec40b7803e003c06a80d7022e0454012825b0226371405780b3991209446f084eb0c7601f4007815b0e7e1c9c3298ddf088242ec3b540af804a322416f80b304ce378412d80af1b86045408b8250815f0b7c00f800f016e099c6f080250166096c37180d50cb2377c31d82ed1baa02f405c8103015e17441358d5d088204ac0a28163081e371c416825f0efa58ac6e445d1a4be054a057c2df003e003c05b82671bc20094059825b0dc6035432c8ddf0c760bb46ea80bd015e1e7c805882d0ef20c6c1aac43924be103a18dcdd9249a03e46e38d5d02c6110486f42ed81660af41338de0857b0094423426781660b9cb334213803e03e488e40b781660b7c081801f001e02dc6f082f305da0b9c6e88dcd1b9e3b7446e835f06920af46e28dc904d20c6c1338ddf01aa3574b1380331bb2114c88882731baa1dcc27a87a51bba37b46eb40b781660b7c012825b0dd602cc16f801f004a003c06a80b7054e37341708dcf0dde084cb2940b785be007c0598027003232249bf80b70dde09463309476816f009c1a480b305be040c01281170a92046c6e184a71b8a375c12d863b0cd2375445e8ddc816702bc16f8103004e006400f800f1b960bc417782e305d237846e88dcf1b9a38946ec80b3129603dc6e38d5d016e0d249bf835f06aa37141288da11b921bbc0198ddd0e9e17842e881170a92370c25381631bae4374a3d8dec8ba318ec05e80af19121c9c8cd864f1baa377c21d91c11d16375c2548aea84a337746e582e91b9a0bc46f086b51bae1a7c1778dd1016e0d7c6e2834905c6373c00782df016603dc6ae801f1296371c7128dd9017a02e408180270bc216cc6f687a90f5e42f441e887d091a174400483a70ace37549ab8ddb085a079a05bcdcb05c6373c00782df01660bbc6e8801f01aa0ba46e68025063a40ea059cdcb05e2378427b8dd709f237541d38ddd003e38946ec82e91b9a0b8c6e782ef1ba2) (ReplayFast.packedGroup 6 0xe046e381d1057a084c6ec80e50c76322413e82770506373c6e48ddf267e1b6403e8de11b8a199432f87a2857b18ec17c825905fe373c6e58dcd2a7e4bea036c06d1aba002c0598dc3057a11966e8833f07af09ac6e542bd80da357426c801f001e0af406a83071bf50af607c828080db02cc92b806d016202ec26c80c90c7602cc6e180af0206009c86f842d0846159c0a6900b2956372c32e83d68503593c6ec406d820602ec0598dc30ee61e5c036814c829f374491f8dcc8193009c0a78425019237642318d5d08b6374c01a80b324ae10b421585671b86040c6ee81df029a402c3bc80708193377407284fd004e053c212842d0856159c0598dc300b202bc08181df09be0a046ae838108ca03246e38ddf1bb617bc413946111a217744be868112e90a06013814f084a10b421585670166370c057810305020534413900b0006530a140c0b324ad054e0578fd11b9a01fc878414f8166370c057810309b213d42788ddd1bae37640ef808101ca053c413815182a6370a0a7c0b31b8601b698e8ddc801702cc6e180af0206002c26c84f509e237746eb8dd903be0204072931d2171002e00c82810016376403681511ab901b60368dcf2a7e009c14084250c76108c05980af1bb6495c0a7900b0ef252ac6e5865d22ca377a036c00b1bb2007c007806d01fe092c6fd400b9bba03940138281084a18ec21185450ace02cc6e180af020632240ef84df217201f40058dc51b96046405b4281816610b4296900b0ef20a046ae85af1b960af46e792572a7e437a331d4df1bbd193e230845b24ae377c86c8dd2857b003c03682f7109a0af22d7c2811aba14b480587790f3a41cc21680af0cc2193c6e780b100d90a06296879f10a210b41c0846308be371c6ec8dd31bb617942d787cb1b9e01b414096228c9f10b4057864f00dd1986a62864f800e0932296c64f0a59053e0598dc30206159c92b814e8a5b02cc6e181030296054e064966280db02cc6e18059015e040c013806d05f60bdc17c82f51bc2372c6e88dcd03ba01fc0a990a901ca376433084611bbe19046ff907308c61e746ae92570a59198621184250ace18ec97886538f3637fa036c0b31b8602bc0818027003e003c64480d5117203dc06b80fb1bb235746e3816303a2052c848900b00fa000c3bc8dc500da046408d842d08a640246ef464f816610f64348dc2881f09946e542bd857a37820a9c7992182054c8ad8dfe84cf495c86f4261867e0932059c0af0206009c6448113022a045c6e2807d0166099c1308de105f60c1c18083051b9e37446e68dcb2a7e0d2c02d843d081e37546ee86611bae37b4272907e881f02cc1308de1060a372c20783011b9a085405782fb1b9e093c3218ddf060e37440898dc5069654fc13c87d51b91103e05982611bc20c146e5805b022637141838dd1060237341a5821505f6373ca9f826701a601f40578103004e1f2486090af0f4e42a4149818109c61a7c207443d816609846f083051b960c046e6821505f6373ca9f83071ba2034c0898dc5022e04540578c890c76466c6ea866b0f5a093a130c0b304c2373c17a82f71b9a372c21e87c90c9e18ec7d9464f887a1f2405982611b9e0bdc6e582f51b9a085478980b304c2373c17c86d101a6009c8d5842a887b044c6e280b304c2373c17c8dd105ea37341a582f71b96085413380d3015e040c01390af0f4e0a4c0c0869f0d42103e2d884a71bad09862078dcb04c2357402b81131b8a02cc1818dd105fa37341a5953f04ce01f40578d8b0f1e1fbca9f87d52cba207a130c1131b8a02cc2078dcb0606374417e8dcd069654fc3ea82611b91103ea9f82670166034c0898dc500fa009c6ee84ed081e35742468dd5087a18ec320924b084910f6a9f843c891b54fc325843da67e58ca207c26700b6044c6e2807d015e42a4853878f20e6003c2078dd50c96050c00995d10821103e13381131b8a01f405780b301a6045c08a802719120bb4216900907af59946ef42ed8f0e43c41eb863b006a377c8c78dd284cf044cb0140bfa86623ea059c1131b8a580400f800f04ce035405f8dc7249a103c6f095f71b9e1bec27080d705da37440598dcb0226371403e843d20cd02fe2078de11b16044c6e281cf087a12346eb840f1bc2007c007826701aa035c0598dcb00b601f40578103004e009405f878f210e21ec6b086df1b9a1a7c8bd443d887a37542078de104ce02cc6e581131b8a01f405780270c7619042128ddf085a463c23084651bb637746e98dd9117e357221ec40f1bc2007c007826701aa035c1768dd10166372c0898dc5015e192c275843c891b103c6f0801f001e099c06a80d705da37440598dcb0226371405784e7091a3754325843d8c9e371c0e7843c8c9f035c1c0924d11c223ec6ae448d881e3784273801f001e099c06a80d705da37440598dcb00b6044c6e28117022a02bc0138c89091a10ac31d873b0e4e181c3288ddf1d2e4ab436e81cf114e371c86095f7049e582c6e7448d881e3784273801f001e099c06a80d70166372c02d81131b8a01f405785671bba076c2d980bf10f2175a21ec43d2a05103e00f800f04ce035406b82ed1ba202cc6e5805b0226371403e8117022a02bc0818027004a32243a787271bba076c2058dd709ca16cc05f8791210e21e441e8ded0bae0d242b3840f054e))) (q (ReplayFast.packedGroup 6 0x357402b80650016003c6e58e2500a6375c0598de1015e373c8dd8773210203dc6e880c91b8e55346e6910f067e2bbc6e140c9aa7e015c06440f7801e01940578dcf2a7e0c1ca4c8dc70193377405bc1d524e902ce0298dd7010201946e58e251aba116c6e98461085a13c427e800f09ce02cc06a80d7249a581c17640b39bbe372c32084e7074a02046ae8035001e03148a48dd10166373417a8dcf2a7e581417640b3801e08547d986a10f92420485788390ee60a4c466807106920d2c2d8925720d63712029c0651b9638946ae845b1ba6118423d80531bc202cc05b83171b9d02de6ef8dcb0c823574184953f23761bd414287730ef608b484088370fde3ecc127830f042e0ae43ed88990d521b5a059c45b1ba600d42308ddf085a13c4032800f01aa22e47b780d71b9e410c037869f0ee620dcb0440538766019471284611bbe116c6e98d5d09e2002c0078c89015e014c6e791bb0ee6430c84080b31ede127c8218aeb0d3e1ad46e682151f660a4c31d83492ca2150439e9039043a0cc2059cd5d08c2377c22d8dd3001e01940578dcf237642f4a9f8307060237446e6807f1bba38846ae80b1017602f4005800f191213b42728de11bae014c12f8dcb01660c1c6e8815520f502ce007806509da3784058845b1ba600d4216806f0ef21f0c05d8ddb2932371c0b785dd03f5014e1d98065015e116c23084f1050a014c182866900563dbcb2882250446558481c40af81fe092a009d3311b95002e0058dd52c4237740098dcb0166370c0ef800b1baa15bc05782651b9e54fc135825f016e35746e4803300de1df40a990f1105a18ec9a240b784da09ac6ef84411ab9004e0648dcf001637540098de10c9602dc0058dd50166370c08182f505f237346e8833f0ca6458a05bc0b31b8603dc08d80b681ef002c6ea80131bc2192c0598dc303be15bc057806c802703246e780b31b86077c0058dd50ade02bc08182fb0ba2004c85c8143067e371c1cb8dd08027004c6e28027004a01fc0408dcd01ee375a0a1c0c91b9e0bec2e880b31b86077c0058dd50ade02bc081882702c609d2064c0b31b86077c0058dd50ade03246ae83811b8e3924b1a41198c9601b2064d53f0166370c0ef800b1baa15bc0098dc5015e009c012806d0c963784064807f010237346eb830101ef13dc35a82a70326129a064c0b31b8602bc0ef800b1baa15bc0819257104d01b68e295010821004e03680131bc202cc6e1807d00163754057801f001e0bec2e880c901aa03dc07d80ff1aba371c6ec816309ba517c6ee40c9802637840598dc303ae01f40058dd500b202bc26c84f709e61e446eb8ddd1bb220b4064406d802637840598dc303ae01f40058dd500b202bc6e7953f02321e44416806d09ee13cc6eb8ddd1bb203261d3856f11c21022036cdcf2a7e02cc6e181d7015e01f402c81190f2221f40368dcb01920cfc6e88ddd001637540598dc30ade004c6f081d7004e32242eb85b10b66375c25386ab02570e3c3a64119801658846ea40c980163754b108dcf2a7e0322009c06d1b9602cc6e181d700163754057864b09d6004c0958dcf2a7e046419f82bd1ba104ae009800b1baa01b46e5864b0166370c17a8dcd24be447a009c00b1baa01b46e5864b0166370c009953f016e373c08dc33f07263742009c00b1baa13ac0368dcb0c9602cc6e181d700fa0164057878f0f2241cc41681190236373c24681431aba004c0038411028a422208dc0b31b8601b46e5800b1baa13ac0eb80af00fa01643c790730c9609c49898dc88233002c6ea84eb0166370c0eb80af00fa01b46e5864b203d02de0058dd50166370c081801f001e035c07280d51bb213bc6ee8d7b1bad01b6012806d016e54fc6e782f704b502de03681190166370c0eb807d0016375405780b71bc209b41358ddf1aba18fc87440b780da009405b41198016375401284eb1bc202de182825a80db05d4059800b016e09b403640b7823637640ba80b7060604640598dc303ae002c6ea8103003e003c32c84f32932377c06a8dc7063603e43b98d5d0f2e058c095411b82ea02dc18181190c7602cc6e181d700fa002c6ea8059015e137412887911bc220b432c83551bbd046600580b32a7e17446e7826900d902de05b92788193002c6ea80b31b8601f40eb8103015e497c85c40b782ea002c6ea80b31b86007c007867900da0c1405b84d909ba03546ec924d01fe03e46e38dcf1aba058caad40b78166002c0ba867900da0c142e8863b0166370c0eb807d00163754057826b21d23572036d4832bb219b4390811c801702cc6e18059015e3224064863b00da002c6e586690cba37846ef80b71b8a01f40eb81190f1e21ec1328dcf0dea1b7208cc0c90016372c12c801f001e035c07280d509e2376205bc119023602da005c00b0166370c19f814d1ba2074443b414d8166370c005833f1ba258ec0598dc300160cfc6e882131aba01b4064863b015e040c013953f08ca13e41ca8dc702c652ac805814d0ace108c216852da3321e1a232c0af2a7e01b4064863b1ac237340598dc300160cfc6e882bd1bc21b646ef84650192196c3288de1004e006400f802519121bec6ec88ab0a8a3c1cb1e952288cb54fc8338311001a4d9c3f542bd85f20bfc6e78dcd2a7e3582109c00b0166370c23283d7001e032403680b31b86) (q (ReplayFast.packedGroup 6 0x2c007960521521e2c8608567049a0cfcb12405d80420c2402f8d5d00ba0c146f082511bb202cc8828dd4816709b405a805d004209446ec82fd1b9a0b7ca9f805f1aba377c22981b904b2372490980b2816b01741828de1004209446ec86fb09c20bf46e6807f0606374416f80632a7e017c6ae842d0372372410c82691baa03946ef8ddd00be357402b800b03c2597c43f802d109602d2134c30900be591a072c0e51bb906e601982ab037201ba128c05d05fa37341828de1004254fc02f8d5d04da377c37a825f1b9242d4160869f0d421fac6eb90bd2a3646ec6e940b38432008402f8d5d00ba0bf46e683051bc2034c031800b1bae1a8405991bb1ba6014401583ab0762375436084410c7e09645de405d80c6003c02e8dd9212e375c13482511ba909a602e8dd900c6003c88e42519bba017c6ae943309c6020402e8dd900c60084a9f805f1aba09446ef80b71bc20b9c8d890f1006659c2128c02100be357400780d509e6378431f82e72362404a02ec06300420c24007826d1bbe035412882691baa38d402e825a84a3017c6ae8ddf004254fc005800f05ae375433484f5084237846ee8dd704ae055c15e825085af18ec02f8d5d00421c04a9f8e351bc213dc3718dd721f220ac3f7950d0626373415488dc85830b84b0b42bd83be370a010c0211b9d09769a3851e8497119cb3a41dba8661d92096c43b04e50086010812c823759346e340e588ba374c6ed842d00be35748d888be8043103c010800f0c82190c6f08dd505f60b5a056c03320ed0086010839300be35740318dcb00c2046c6e882ef0321008615e8de100be357400780211b96076c88180d51b9a02b47d990810ee60be402f96651ab9008618d82bd1bc2017c6ae800b001e44240108dd504ba372416083548043136417b800b001e22e420e8dd91bba03940168021200d039602f8d5d05ee003c45c8dd908a61bcc072824a86370c6c207435580be357401991c11bae13bc8888dd886370af46f0805f1aba003c17881db220603546e680ad1f6642043b9831b1baa13ac18b431b80be3574997805f1aba0be686f80e924ad076e178805f1aba003c06984d905f20c5c6ea88b909ea37646ee8dd70de6114cafe881703b6078410a8dc51ba237341af92650422372218bc4410ec90be602f8d5d0016003c160c15502350af602f8d5d001e02bc17d8dd901aa039426c84f909ee37546eb8ddd21f2020441590a720e647040198dc904ba372c7108fb31ba23734373926505820d7c1ad8da0816b00ac1d583b31ba6375c222850880bf587c13b82f91bc2017c05a8dd901f2003c15e84f101aa37241eb82831bbe1bd416f953f0702371c3208211049e407486082ab0fd6373446782ff1ba10be602f80b51bb203e400782bd09e20354a9f830900160c1418083071b9637346e882771b9254443ea909d05eb0cfcb2542bd816a376407c83811b8e017c0078dd5057a0bd46f084f301aa0c1418083071b9637346e88fb321821fac705963285eb375405a8dd90506377c37a82770f1a427a15ec0f90506377c02f800f0c8618fc6e58de1060a432a05ac3d70506377c38083811b8e02d46e182bd0fe221446ed844f11a2377215ec3811b8e002c46790c71ba102d6171953f0506377c1c08dc703a202d46ea84dd0872550a05ac2bd1bb602d41c08dc703a20b8c02d82831bbe1c04a9f844f21d6377205ac3811b8e0744171805b2a7e0a0c6ef8081016a00346eb83b309ea376c22781652c32213ca3090c10ace456412742bd8702371c2f28dda84eb37546e5961d1bc2583c71a96351ab901766f084f71bae377447083a70102017407284d90016003c1108dcd05c246c485490a72c8a1022134cdcf0e0254fc27c84f51bc2375c12d8219044237249248dcc84a3114c02b808105ce136478290f124b200b41d59006849701bc3be88512bf50896b248dcc842f54fc005800f217a437c0aa925684270eaca9f96190a16377c37d8e431bc106466e181dd20f5054e21f844b1baa374c278918e8297180431b40b79bbe59a46ef812d1b9e052c6e3953f00b60b8c14182791aba37241088ddb02de43743b99081049e18ecb248ddd1b9a02dc0a6ce091bad052e6ed80fd2a7e13cc0a681911b9a1dcc86181531b960c140a5419187023574279800b0322437c57792568323112c21f8dd31baa195c8c74153801642048878aef1b860cfc9d4414d8702357407e84f3001e0c04aa6912100ca01546e18dd51bb6495c2b690df222e53546eb8e090d6a18eca8d8e168297003c031865929ae098c3778dcd1b921a7c14841438756390a096c27f1bbd046e6ee92571b8654fc6e780e51bb2003c03380ad1172375422080b1025a046c97c80630c86372a096c441105220b4805877d025a001403840ad9aba54fc6e780b10016003c17d82f705ea37846e58dcd0c823ecc3e8882d015a3754220896f0322159c0ab9256815b357405680e98016003c0aa40ad9b86495ca9f8dcf05ee372c17c8dd1067e0bec6f0864105ea37347d990810ee61f3480580e51bb202b4074814b0ace0014038842d089a243c6e9411b801e035c0728dd92a7e373c1258de1117203546ea84ef01920e9c6eb40f7833a3712064c441245d02ce007806329ae37343b9883701aa44241828dcf1bc21bd427386da80a711846ef845b1ba6) (ReplayFast.packedGroup 6 0x599c006c02101ae017c6ae805701d2370c6e881dd001a42a4860879910fe1ef43b980c70232374c05a8dcb067e4cc480f866104c2039431d8069002204b49788dd50ace457205ac0e91b8637440ee805f1aba015c01080d7001a21fc3b981191ba602d401680330237372410c8021018a030402f8d5d0016096c31d802b28c60eac6eb82631baa404c6ef40b581d2370c6e881dd00be357402b802101ae003443f87730232374c005800f211259346e3924d04be02d46e4411980be357401a811a801b37440748dc300420304005807f0102000c0068dcd1bae04646e4821b29ca374c08d87732102098412f8dca8237008406b805f1aba002c00780bf00d6493408d411981d2374401080d700be357408c81911b9504660108dd10232371c926805f1aba000c06b826d1bbe1c0422987768233017c6ae807d1b8a000c0748dc303ba008406b800b001e058c88090dd033e1dcc0ca881101ef0d241be40b580be357401080d7018e01bcb1580b481cb03a46e181dd0042035c02f8d5d00ae002c0078dd9249a03fc6e38dcf214a0dec6e2962f144d02d66ea84530cc502ce074815080bb376c228963e8043017421e80210016234a036c3ab084500860728dd10ace02d46ec80b300da3754010953f00be35746ed8ddd13e211442ed85cf042e375c427850704264962072d60500bb02d46ec80b300da3754032802100ba372c171805f1aba54fc005800f01ee37340728dd3006a111c05f90f10ee6020400690811bae093427a923f05ea3742072c0f71b9a02d46ec80b300da3754032802100ba372c171805f1aba54fc02b800f0756039485480811bae13d491f80d51ba20c046f081190c7622a48cc842d200904660368dd50102375c27a805d1b96463c4be86411bbd039607b8dcd016a37640368dd500ca008400780e50232109491f80d50846374418088a88233039405a8dd9016601b46ea802100ba372ca9f84f909ea37846eb86fb01020464213863b029a419c6e841198ace008402e8dcb05c654fc02f8d5d00ae02cc0368dd509ea375c040879110fa377405a8dd91c26376a07bc0b51bb202cc0368dd5004201746e582e300be3574a9f805700fe358494190a90c7621ec85e80bf1ba60eac0729213260e375c6f086a122e5039602f8d5d004210b410b40bf806a111c13940b5816601b46ea8065004201746e582e300be3574a9f8057001e13c405a80b701aa0c046e6807f017e42a46b090bd0c7646ec7fc8dd2817f02d40368dd500ca13c400780d5060e046205ac06d1baa13c4032805f1aba008402e8dcb2a7e003c0a08119247e373407b863b1ff2374c01a80b5107642f4860806b01ca443a05ac0bf00da375427880f70c7610941d080b51bae378400780650282046491f8dcd0d4202cc24484a90a3d053e0e88dc681ef02d46eb8de100da3754278800f00ca02fc0a08119247e3734350805d1b960854059802105c6002c7d987c9215e20e414983490a3e12a424585b102f603da0a0c0b51bae02040368dd509e202cc032802100ba372c171953f001e05046b0814d029d0506010805d1b960b8ca9f80b51bae020402f8d5d016637840368dd509e20bb40a08ddf0c76054c6ed414d8166008402e8dcb05c654fc005800f05ea407a0a0c0b51bae37840368dd509e202cc010805d1b960b8c02f8d5d2a7e015c00786f50c8245249568119ac0a374205fcde100da3754059802100ba372c171805f1aba10b423082171bbe229c37a86410db902d66f080b300da3754010805d1b960b8c02f8d5d2a7e02d46e880bf242610b42308ddf2c0a55fa05fc05d001e01b46ea8021016a37446e582e300be3574a9f800b0c7602fc20d8157032102fe05a8dd100da375480280b3004254fc02e8dcb05c6159c12980e91b8502d60368dd509e202cc032805f1aba008402e8dcb001e48fc8a48dcd1bbe1184909863b04963ecc6e99081006a1dcca62844b1bb502ce6ee802100ba372c171953f00be357407481911ba201b46ea8065001e137c27684e51bb237846eb8307212d01b6005800f016602ec05a806d0ace055a059c05d1b9602cc6ec80bf00420b8c02f8d5d2a7e076a072c00b001e0504b2540bf8c960392036c0b500c201b427180bf1bad01b60598dd9004201746e582e32a7e01b408c80e58c8602dc6f040bf8166376402f8d5d001e425ca1980b31bb2008402e8dcb05c6017c6ae953f11f6378405b83010c8637347d987d1210220b43b9840d0012531205ac0b31bb2008402e8dcb05c6017c6ae953f016a18ec05f8de1016e588418b40bf80be3574010805d1b960b8ca9f80be816b370c010805d1b960b8c02f8d5d2a7e015c05a8de10c9613ac08c897d20e2407c43f8007028a236a05ac0b31bb2008402e8dcb05c6017c6ae953f016e190c22090131bae38246e68fb321021dcc13340b38806008402e8dcb05c6017c6ae953f001e583c13a843b09ba37843b2863b0166373418080d500c2370c43480b50102053205ac05710fe42a4878878b0ee6430400390df028a0932059c05d1b96017c6ae80212c1e378420182750166374418380b510d246346e140b580ba372c10a807f09ba017c6ae843b00420b8ca9f80570016003c43f90a90f161dcc860856721be09340a29624816701746e5821500fe137402f8d5d08760084171953f00ae)))) (q (q (ReplayFast.packedGroup 6 0x18223e6c4ef242904160b081048f9715a4a6c4275837609d23dec6c323011ebe0f4906a8f5b03ccad547ab86de4e3a3d4c01927391e9e2a393b88f470e249f0479d81c647023cdc1611b29142628494348f330dac84c479387560ed42b1478f8d721afc27c88f48f1703bc8e14787809a415a3c2c133026e013c90c41d783ae54ca3bbc04d0056491c12383e129d91dae6cf8d9b1ace439c6d2409386be030c06294651e2a0434049476583d648fa388c3010d6a47420a8c1511bce10fc21b84311b5505460a887110896110c6d847119f1e11446d4415182a23e42383c131025e244236fc6c90a2a0f9426745e58bea19f42c585e48dbb37ac82191e68db7005436cc6cd25fd1b5e0a28ec28d671cf43aa922d0af60e249ea45e58bca40c233fc7e1057517160ba85c48cd72c4c58a4667864e22da125c69b0495198e08f94088cc31a6c791465b8d360e02329d2192a36479a328c6cd23c9193e1e690510bcb4a3442c415182a23eb22f0c6cb06e20c6487945db9caa147c2f445d7824e156a2e8c2312445173e30e92b3096516be39f85808adf460c72b45258dc21f3c36086c7035114262848595287d142628485990b4a2e4a284c9d70b16276218dc31b144a3792283c145068d13ae0a2827289670c9419b448da46a21221abc30304b5085610a8356891712044cb86a288cb17d4112443d8a7247ec2af804f07f60eac2bd44218d8a4bfa0a5c6c30295107619388b4882300e41e987850119103e11888830fea3aac30e440d877e047c73e4409a8322e741e48bc88807058c0b28d668597058c16543d78bea1cd438843c1864a3e4a05bc60101721b240a592d90436012416280b6876f1cec1d8c6eb0ea10e061f2955286f719f449d435b9ce239bc7258d791cb235cc730401189ce00421aac04f1f0a0ff218dc083144a3a541588ea2862f0edc21142fd804a00a49d683f307f90bee4cc82fb0246049c4df42fb93de048457642f9824e3b8a17bc73b0ea90bd6a7e90d723110bb66b78d71055635b2174c1c7008e071216dd1bd29a90b5e1449324857b0f347a642b382223d72149c6a5251e0d3a140c10d032d09d60778047014509ce090817127fe4aba134c6bf05b613dc982400f801e368c12c868b0d0a315a12ccda304b2317a133c6c52669098e389934684b3184c6d1867e84a700a414f82a506021f02128c6c705360db416d424d8e121d12125d49d25ee42ac96793aa844b0f3430d42198bfe1a549e74217850e0d3a109c375038907b6013801d026507860f08123024a28da0f0ca5d02422bc20c8c3c1032216942d58bea83bb282c5fe40218042387470382ab1c29076e53f8121162d06461e08191184106e628a84d683230f042cf8bf282f705ec50889f50b0e28020bdc17b283e27aa0bdc59d1da1054e394920c82a3379c2238db2829f120425992a2829b0ba46b04141824e4c9c2ad412d856644bc199411b87c6159208cc6cb0c6d03a67a4833f1d8d03962c5905081af1b1c14d86be8173125c8c240b7814203140798525054102d6366945a81671b2c12094ea80d3137c0f0887e80bf0c1c91b405d86e60e7a029c5b3179900860108f51055e3c7a010c2b1055a3c62009c4bf242200748494011874a490a007cbb512d2363c5e3400d897e029a005c6c50f9d001626192868007000c0058dcb000a37441729666800b002c6e582650016372c0748dc300be35740068dc702c6000c05e802101ae373c08082e705c200146f08dcd1baa02dc7e887930cf218ec3338dd7236e4c7cb06400b800600840608e251bb203a46e1805f1aba00346e381630172035c005800f0022372486e87790f8637742f088d48023000c17182711b9d0036001802101f6373c1708dcd05ce37841718dcb017a017c6ae80051baa00343b996432c36376a006c02101f6373c0028dd500060b8c6e5962b2c71001600182e11b9a0b9c6f082e31fba372a001c02100060014b27924c800b000c02f800d004204040098dd71b8e58846ea80e91b8635740088dcb000a1dcc3cb908100a6401490985670c7658c4458401389ca3772002cdc70022372c0748dc300be35740b1800d0042040400196211baa035c03581190c9e00146e98ff9121e18ec2b394ab201622c2008d63901d2370c02f8d5d02c600346e7802101ae4374112877b0fde1dcc41b800d1b9e000cb108dd50042035c7e88fdd0c7619746f08ddf0dea0c3c15488dd0d3e1b5a006c003004203fc1404003816603a46e1805d029e008402e80e91b86075c6e2800d0006372c00980111b9e035c02f8d5d001601a46e696492c7101a6102926a80bb00340018dcb002600446e7802101ae017c6ae8057211200b401a80330236374a009c0210016322403f807d1b9a3714110835f24d648a476e86c7299e024a001c0e900be357492b800d01d2370c01080d70026373c00187790ef60e543e187ef1b8e0c440e888148007008406b805f1aba01ac034800300b901a601080e91b8607446e3924d01ae017c6ae81ed21bd01760098dcf01d2370c01080d7018e017c6ae805710fe42a484487070ee64304003856721be093c21684070c7610a46ea401387260032008c0e91b86008407d8dc703a203fc6ec80d700be357402b887f0ee60172006c0e91b86008406b805f1aba37440ee800d1b9e03ec6e381630026) (q (ReplayFast.packedGroup 6 0x15ac0ef81050f3e21f42ea8e130bb214747cf42279b42089a46bc93516c116ce5aa858b21de2d5a292d56d102a3fec292422792ae089cad843b98e3a460c1dc4227844e003c34e85b30a4e0fdc49783cd0c9319245e38bbf0e5e17d483a86b7864e2c8a324c9631dbe36cc3af875b11122ecc5d5885b02f215644ac8a4f023e24922d9c3f716b62d545ac8b6316ba0f342f28b570b660ee41a6c6e721dd089e4ab82271ff60d3430386e11e9609b4ab6434d844e3fec4a895b10d6e1a7400783f70a5619245b08bc7177e2ee4204872f0bea3b7c7aa834d20e9192629586b70d3a003c1fb892f079a3b7c7ca8f5511ae0d340bc864912c71d6c5e046499a6a17d483a89590c921d343558fa891af0f345b18b5d0bca235c5ab46b78d6a1adc35795b10d3a003c1fb852b12c62f1c5df8bb9081217942fa872f1a6a2e8c83a83212071258e34e800f07ee24bc1e68d351dbe3e547d4896303523cf43258b5d02f225643a64963879a34d480b4227844e255c96383f712c62542113c957044e25444b6896f8e764d8a4b6c3f712c7003c34e892f2b620f342d949598eb60dcc52749358eb62d8a113c2ff044e1d1c363952b0e763ff449a895797221d6c5c74935926a25465d489438eb62eaa49ac00f07ee16cc4788935127f1d6c5ce4935879a24ba2d9cfa71f3216cc76f492f977624ae3ad8bb8844f0bfc1fb892f053e08a411386e11256361a497c3f7202e1c5435c86e11257003c34e8d4919ae356469a85b3174e2e345ca40d785364bf406b491f87ea4bbc2b1491781524b34024814a920f0dbca5f942a920708c474f48fb892e02e4a9485c291e32e7c8eb8bba91db1c8438d85bf0d621d42386c47b22e119c600b91328c9b14ec72a94f90abe479cb3a85e886bf005c5da875086373b945cf42f18dd21d4a09ac99b12dd03369b4871d1db616fa065c73b05ee1d441bb86d1069e1c3435240c1a8da072a032c275037604cc8a3813680c70d7c0cc40618bf2193202ac2f111f5008e0199526803f022415d401780461d6c928895711da16643ae896d00c2007c00b891f00aa082448181330242392c0a2892a80ab008c3ae85eb12d9008ea5a802324a22562011c0231f76033406580c100c2007c00b9443125e17a428a80a300aa1cac2f588f1028a0e749a683950eae1d54a5c871d122e158489d86ef0d5a0c6a02ac907125e2544478858d00c2007c00b8145024604d47254023930e1d7c4b685e91f76261c3af896d0046015449f4023804636fc06685150942250c4c1873b00ca018c03086710ce61b4439085f326922564a2193690b7e241c49a894b12c5374684087732989373e2d8849e9b9b1b2cab9493f8d3224fa6e5d0db06693726369866a9b8f0dd404f86cd05b9371642c867b0bea4a326e1c3e90fa936fe03280630c0e1b847a54db7823e15926d9c5f50cf6186a14ec29d06d1369602793d09b4714ec7eb4da18dc24ba26cdc75d176120de41b8dbd296e3ec26cac6b90d7e0c04a9548d98ebe29fa41bc8d9106e36da6c9c75f1711363e3ad8b769b17051412483469aff1b241f78e689af70f94ae44d798e524d7c7834d738de61c047c04d7197121a245b14bb7976e31747f98c6689eb13d4ab090049adf31547a28c009adb02240014d6995c21d6c56f4d678eb62efa6b0c4332bcd35767d18fb5085e3f0a644c5d7024e213a5fec75d1891014e255805297d74aa444388c9049905ee0c8817a979b1c9c2a4854700552ef636681b88a170dc41cf44e189c21bec2854bb5ab321d525c9cdbf2b5a18da0a3c1470ea52dd606b84f723b92c561e493ee96271a648254afd8b5a16544ff4aed9faa3154619858718250746aaf8d9303a235fa575c1df20d129962c5943694b715ac0eb435d83d60d74af648fb81b223ea51ad0d50e89289e1c38a2586d60d8a505c0031cca0ab47374a0383c2267409389c293e33d8c71d82ad1ef527ae7e286f51ef1276655f8ac50cf62aea035c03101c205a403549c580fe0b84854499b8ace4e0c5d9859313c526661c3805c844b0f34859822492df4e0c5008ba50b523082282c4d30a0a133a4b4c09f0d9a3ffa4a5c52f02f2122a418c589206620c422b41198482046249dc4f72605243e1df8f749217157c2b288fd8a7e04ca307d32d0e4247e214cc2990c1e08aa47ac125117923867a790d0884b1cf41d5924f0849236e01b909b211d23561f2814a91a705946b448cf92e60b4a09dc027003a04ea466c12711791fb6028862d228907ee23088fc81cf039c18587ed03f5231e81795ac917f52545fc48bda64e414a45cc8b92b2e048c0908af2917327d44cf8127138922c65bb868116e922a60ed8a22914f40a4a11487f9cb652cc749487b98aa167c609487996ce29140938ad48afb469c2f485150af921de2a0921f0e7a559a2bec541243e46bc2be486995d616fa427d295066d21362a0921f0e7a1d5481c81eb2bd916162a090ef243e1cf48f391af0b0a4b8437090429097403453948478eba1d6c60f483d8e3e1d4241dc75f17d1149630385248db7108436d426185de098241bc4392bd1124e24995c2905b038c86f482b89c244623d4c0250f5120a61b994868f4f1c843d348278d9247aa412c61314b5207e2299628902f19a49b548158c0e558a3eac6012a911f46ac695a08f9f00bca9e46098e7e) (ReplayFast.packedGroup 6 0xebea32819d062f033c06882c98dde1d5a0e4c4cb20990306060856081bf1cf41d840c186e61cac3a6853b0a7e014c266856480a703040e4402386e60414395874d00461b3c164812f0262014c29c80df075e1cf41b98e210ce2071c81c82050eaa2e9c373883c81bf14e439e813106e61cac3a68275244e017486b857e80a70414a21802306e61cac3a686cf059214740cf854b026a0fec38e87250a7614f41dc855d00a63684007869d084e3f0c7da8fa31f7a38fc25583a301be1042029c105026a04c409783730e561d34367851d036e09d405280c3018e055c18b8da1114e003c34e8fc31d8e3ed47de8eeb00a63f1a1fdd443020a008c1648135026214742af9167136a53cca7e8e0b0e763ff40078fc31d8e3ef479989d5033e06dc13a930d1dd63c346e081cf02c600cc0fb42c986e60b221d7d1a70d5643ba164d2090ac2159429f853d07f637fc02580c08047510c28e8373020a1cac3a6819f075e04c4164871d0e7a1cec7fe94fd026a157c0078fc31d8e459c4da8fbd0046275671f84ad13aa2e2c0a28b1e804709d498682d11e1a37040118f3285930414164853b1c150b2608283af025e510c7128539026a0b2471a8e3baa5a51943aa4e35872a1d52164c1050a7204c41b9872b0e9a067c13a930d05a20b34164895900ba4c6ca7d825704da003c6e08f331d8e008c7864e259c160412710d46523110ebe0828e77075d38768f39464875f041490481050aca0dcc1d781c90396543ca3643af820a1cac04c83ae9c2f0674a964e1384620f02705c72b0ac2157c09883af875e0fea6ffcda507f51d667f4906f0eb137ee3708fe89bd737ac5704ded8ce64d64ae583169bd708c454e4de583d63bc24c7c957131d041608295b09bbb1d6c5914105820a1ebc4734bf5863e2fd2082c105271614240829443070e04dc6ee89571bca3a1c6f3c2f7001d379617b869c9bc3098c9b44ddf841603526eed531149d376e07880a6802f005c9844dd9802e3bba5e6c017179935e600b8d788f0f005c3c3478f802e1e3a383c0170e0d375e00b943c8ecb005c3b2456f802e15ba3bbc0170eed0bf600b82fc8567005c1594911802e24426eac01724a9374e00b90969b7f005ca7240af802e02ba02fc01700bd23a600b88e89b0f005c8554bf5802e446a5dfc0171cad2eee00b94ec976f005caa64bb5802e4e825d3c017291d2e5600b9492971b005ca4c4b5f802e538a125c01704951eae00b87aa96b7005ca314383802e0e0a5acc01728b92d5e00b8bf496ab005ca284b31802e3dba518c01726fd26f600b939087e7005c1f949b5802e40b24a6c0171299266e00b92de930f005c8814983802e48fa103c017040d25b600b904081ab005c06a4963802e3f62015c0170055256600b8fd292af049c09189b492a318349ed44218ca21084a2249358b82511c2e1492b90b65772492d1a7208637aa46bc175243d229e7588f9d1f423e4477f8ba08f3f468c2e14617802e0344a8e8a3084bb149c38789bd0b81041646b8105125e1e7c4538bc72b26005c59283271236185c3248bc10bd217d4288948f1cae09743ab871d153a1b442e091f302ea4a445e248a78eb61e7c49788d7020a366c00b8b23064e246c30b8649177e17a42fa85111cae523c12e871d0eae2a6c2e091f30da205d49488bc28f3f1e7c45388e7ab262f1a453c79f0f5f1d6c6cd479f8bb6041237bd2732819176e1af85db0e3a53e235bc80729820712324c0170e760edc72b4617802e1c4c38b95c11236395a30ac7fd07ad17961bb901885ff0a9ca9d82ff0ea516e630394848b670ddc4b7431b8d8a55d2082d5b1020a17942d98bab16c62f1c59285b9153a2eec00788a70e760c6c3a986d10dc22f148fa828916610c6e5dd8bc70636229a2dcc61716c516ce324892b0d0e2ea429588a70b662a6c1188b230d6e15c48fa85b90c2a3e0a2d9c68717521adc2d985b9119a293235bc6871b3519265ad868716c11796082892f11ae17945d58bc70a562b841928617153a08c437b86b70c911bde396873b178217d49b646498c921d4a35bcb25063708c41bb831b2b26005c1c4838b1d750c6e527831b02f212cc82a95148c9308c4a008e9f178a1b845e0461786e23f84ac9871315c22eac2d98a4f06361d540bc838b033204dc65245e5925e235c3ad8ba915be2c8c29587331b3616e447385d58e8a28d44618617240916e600b858b2b762e8a2d9c263013e005c10492ed0186034472b456baaee2f02113c4810801077e2949288820b255cad881df07ee041439d8227125e0f342d98ba917862f1c29585f70ad61d0c3a086b7257115ae24083cd0ad516ce4a1801703be0fdc082892f079a16cc5db8481076e128c37e86ff0de23e5c7b68f9b2a3a02ba2d9c3cd0b66120497284010dee4b5a2d9c75b178915ae094840088fb1b44974422796be2d6c5ac8b6116c612041e6852b0d0e10049f986d10b650416007869d044e24bc1e6810517522f0c5e38bbf090217942008ba30da243ba082c94312c614ac1e68db3020a05d432441059dbe04143d78eb2844f2d7c5ad8b5916c22d7424083cd0da610020efcda112ae56c4113869d001e1ebc0ba83f7125e0f3475981df079a2ea45df8105266d077e3d783cd1d66258c1e681751b66250c082c88910b62204827852b23920ea42dc855908fa))) (q (ReplayFast.packedGroup 6 0x411c0ba817912aa30d2304c68b175912162428d751b5211146d8425d84ba02cc304893f0c123004a218f86980318243468aa715e22cb4607825d14ba1d746008f6d045a46a43fc87e10e763d2c5e4808905720a249b48b669edb1a345788aa714ba19e49e0934b0d92231c9668bc90112000c09089f29aef1ca483646098e861d6c6bb86090eba510c5d84f63851255f415c8175010654b26bbc60904ba35a439d85ff0eb635da7a7c91b0c9135de3948b23149a049ca7b87fb10b6414caee8ba91e9e2e8a304c68d0c1235dc3ae9443160935de304868d04ba19e43ae8d77045a510c7aec015167e2ad46288b7723520a247aac7f90fe6227c40280ca9aef4f04a2183bf002a2c649b892528c131a3412e875d0c1228dc5428b051aee090c7a58ae301523d460448a031e9b04dc0014f4b876e1cec2ff86792b923b4412f8eee9da3462448d8ba69aef2a1451b867927824d2c3648ae3118e4b340448a030005182633c825d0d1a1cec2ff8f4b045a3d3419191a90ff6216c7a8860905f23b444ce4609845a19e42268445078e2944093884f04be09dc8298bcf026e18246bb8bd32126469a7a8c7292b920efc17c83a92062299c5308f4fa6d221327a6ca4105f20efc1e395c9164d3d2e33c93c126960efc36488c7259a3c7c1918a0324a53c7e5468a411e3e2c9a7a4d04d1ac651d2791c3a915fd3c7e044812700050976011868d0d16301c12e8c250d1a1a2c5a28a15282e2c2a495d49b024e24ac3fd425d80461a34345873f142a301c5858b45024a0c8c19a92990fe614ac8c4880518760ddc9b4825d16f92eb63ae8bac9e330f1c5ee49ed8b5a16844f64f1584120052789cb810d0a2d82783c6850d022a6a434c72110d21d42782c37502a5277e4ef89e087bf0f7cae44effa99644b4373849e9de3012402681ca9ddf17fc99183ab26b13bb61f795c89c870fa47214add9dd61a0456e4eeb95be1a145874e438cf23b926bfc6790d9235fcaa9812f1c853b962af8e970a7a3b7e29f8eaa8cc31b2c3304edd8602498a768c1250b4a3b8a75dd3c9180216ac4f94eb395c619ac2408afe9d57090c11d802a9d4714442f64e978c6a1c842af4e95818a034c2904d6f8b4e35ba73ec01907ea39f4721c67928fe1ca431887210e36390a745d13705b139f633c86390c6638761fa8d8697df0fbc90e932c8b6f17e42db4bed9c3a560c5f649fba59a520423c49ef93f62fbc2cc89ee93f716942c589fa8303041c0c0459d941216744f64e7787b22d62734c0190149396e17d867d11c51af62a08186845308a435e4e59a406545c4aa4e578e5614ec3934e55877e40c25fdceed17f53926aaa85609c871e1c2b14e3d8d0e19f471dc75d189938963ae8a6c983f389460f8599141d38962d5859113fd38762cc858b13d912662df95c1209a126424d90929c171d6c5fe484f8a52049c4278554975b2eb43468c489bff0db4a574deb8e7e10f26eac5431ba9379e18483770dc936268fd811f17412ebe295941d21a12e8690581aa8d6f0c9c0a288b72516200408f86b697170dd404f81c6963f095c5ac46e584120172371c6e30dca03524edc289121d275694282a48b8b11ec2e249b585123bea275c1790a5e13aa4cbc32306f524be3958fec921f120429781791f5e16f23d8c75d175d15ae3d885bc89d7265c94e43d783ea164c2754105921e22d2011c023020a0f5c5e389e1149a1d743848bb114ae2e8c2cc8d6902422c8c957856b0ffa232c6f38744907b14bc5d4456b94ae2e8c1bb838716c2199c40088072a2a05d40bc895517510f5e4978023020a1d7c3ad8bb3149e278c52b8ba51ad2048459283230e7205144da87f90fe61fec3fe88870ffe20143dc88b7068e0ddc12483d716c627541a981ab050e07bc41e874b06e22a746f5957d109215ac5e2483d873e09fc18c8a9d1bd655f4424883c87af03345d5852f0eda0f5c2fb8bc112de2f124eac17502f225545d549b595c24ac459248a78d8a556241ecbc5102a2f02338c53b24123f042e04411a412553c3c240558e7624443934023804604143958421020a008c20884c113320e1c1b9872b0e9a1b3ca218671026209f491393690e3a1c7c39e873b1ffa157c5128135001e3f44a128e3f1f6a1ab46e08f4900aa3f22338c5650396012c9134411882213069b981b326f5104618c899887f70c94a004397872e1d5219ec101174d008e0828023018204bc1fd833d0e3a14ec71d871d1c690cf60828023018204bc0e483730e561d3419e84110e7a1cec7fe94fd026a157c00794251f6a131c76393a317423f1a208c1050e56008c06083fb067a54b41b9812f0e9a157c26083dd9c3a1d5219ec3fb020a008c060812f039204c439584a906e61d340cf91a5201e104439e873b1ffa53f409a855f001e50947638eeb1b823ed471f83dd0982362403e810901b200bc0158fbd011a083c19e4411820a008c0608411226a15fa208c1050e56008c0608131268e455c1fd812f03920dcc3a686c5026a1042255c3950ea510463ac8755072e381454e875b15350fee0828023018204bc0e483730e561d349a3908d012a132c98683fb0e3a14e409a8751177e53f4375800f0d3a3c349d18dc11d8e058c4ed43fb86e61cac3a684cd0abd07261b9872b0e9a1b1410481c92a5a0feca3282f7075d0fee2f684bd23cd) (q (ReplayFast.packedGroup 6 0x359c6b4c75d1609359e5fe867d1c760dc439d93690eba211c5368b3f16ee0c64ab48145024209cc762928a96bb1d6c04c8b5d0a2e143c5fe867d174e0bdc71d4b5d8eb63aec5fe875d1f0e2f5c5368b3f16ba2c125fdc73b06bd2fbe38e835e978746248f190ee9737146c20d918921de44e42c14b6b980e162c6124b5d879a24fe191893e966738ec33e8bfc95bb453c29e855e949719e438e860b12b127ee1918b1a80eb01d4234890a93bf0b8c49c49cf87c6135a4dec6192a0926d6099802b07b2005a487c7330e5e2d0a0c7c36d004e00645da89bd052a063c06a48cd84ca08aa425ce510c86393c6f98dfd1d9520f619392908b3b45fc5fd40c18e5e03020eec1dd0cfa16723d8d0432a3611d23d7d50726a51676552859c8d7b1cfc20d85390af5062e35e854103164d022a1c5430af51ade10185ec8d0b2dac2cc89ce8c7305d48ef46099c1a27ea2ebc3cd0bad0d7619389b481831cc43998b3281330264304802301821b2c12ec72b202d030604c860900460d7431c80c10f5e2b7412e8d670d022f0c5c785f914ae2e8c3428387019a2ea495d95c48d0b030430487af01322b741ae825d1ace1a047838bc314ae2e8c1b989df028a1cac3a682090bf2008c31c83230f620a2435b83770dca212c18f943925ba05d42f192910c823a721aec09904ba0d740608609119a2b743d786850d023c1c5e18b8f0bf2022452b8ba313be4ac482387f302ea47bc4aa883c8d0b18240608d6686bb1824011835d013118260608add0d0a1a3434580990182315c3048dcd0d1a1a14060868b18ae1d746268373041218e43958a570e9a243c1c38999293e4132487c68d01821a145a58a1b185605141b98209157a31843458c570cf23c4c14486b706ee1b949c2831f04fa50e43aa92dd0e36178c31a8d85284a1104752463987de35fa304c0c10d0a1a343458c5701321cac999868d0d0a030453b8b4b157a02643048be1011218e43cc8175208e286a31cc68d0d0a030404c8a77169631843ae8c4d0c122f8452b8c2b157a02241918f130512286c4879047187e05d44aa46098d1a1a143458c5706bb19e43648bee8133030433c86091496008c56e835d0d96090431c83bf16ba233418c83750d9602625aec0c10f5e0c8c3a1893e96433a2c16a4a4b8c12030433c868b0d1a1a1462b8b0f1696302c39486cb04820c8c2d08639077e24fc7f68a76927f049c92940999b8e0b7404c947c8c13030456e893f0c1203041ae944501821ebc01188cd1ace53dc34087f317860dac9c580cd0f3235dc8279407175205d47ef8b8e927f1d0c0608add0c120304a22868d0d0a2d2c1918c0b0d16315c53b812724a60dac1e38d7717c118263a18608919b292c3408a4c8c13030456e860904ba0304466835d01821ec401180c10f5e0c8c33c8d670d023c1c5e1893f024a277a49fc3731aee08249298335117a0efc3fc87f317521f84402886927863d8a434c71b10d1233630480c106ba03043d88d670d022934466892b175221dc5d147b19e261a045ae47af96421a0459146098e8618240608adc8c131a14346868b018218243d7832318ae302c1b98d7717c20f1c929812514351ebe342868d01822d2a304c6850d1a030453b8f13181623344958c3f10ee30aa1aecb9b0d022e7212ec25d01821ec43408d9a84bb0304342868d1c75030606080b30c110306060825d0e5619e41ae875b0eba2ec452b875b0eba2ec41db873b1ad224fc4f08ba304122c8c1b980230bfe2d846f686b706ee212a1aecd8b0cf209740608023125217fc3d7875b1ad22f0c54d8b8f149a0c8c39d83b714ae07241ae8ba316c2276c5d447af81821eba6c5c0c11bb935d614481791df9182601180c18e86030405980c104ba1824346868b168a0dc418c8a1516162eb453982090dca0ddc6ba8c250d6e26645be4d759bd630063669558975b0c8c95887f30ffe295c6128145116e3b141394935890238ca060c1c90181212e104826500b9030612e872b0c1203044258373282a17fc10486790e760edc52b8ded04ae097c9e083f507c225649aa802a9097097434686090182212c2ff872b0cf21d045d689350cd62a1456a89c3064e0a2439d83b714ae37b46008af8926b2eb43958323126a29ec514899d148a0a2439d83b714ae37b45308c01849205141a38801100e226c06549358e5624d44d681210e760edc52b8ded155a09240a290ec926b3004191872b011224d4090904702ea255439d83b714ae37b412490ed028a2db40bc8c16926b287c4e882890e760edc52b89ff121e28141aec9351cae0d743aa4c0186461cac4f292b10e760edc52b87f31bda2f3c3ff8d8a975b2d3c5468acf13922c6c5208325051204847aa8334927f08241db8799133206145fa40c18182072639d9368818319e412e89290c12212c060812f039124a62ff8eec90971a343458c5b168a2ae45be884b16160a2450a8f552561182630480b30cf2182412e85ff1dda1a3449f80150eba2ad459f8bd71252283c5368089208e05d43cc493f8d1a24fc58fc5ad0b4e283a49fc6790c1209742ff8eed0d1a24fc39d875d12523d7411693c107ea0f845d68b1f1ddd2eb66288b77156a0a245eb873b0e5614e406f89d526ca469c61a84811eb524fe33c860904ba17fc776868d0eba2ad459f8bd716ee24a45078a6d0112) (ReplayFast.packedGroup 6 0x395e763815b29fa54240f28e871b8205a47864b038eba2c0a30bc0cf0c2d060e0ac815b022a060a727c089050e0ae2721c73321d9138607584e0884b1094a12440b8e42102a4d8c42d13610fce1ef83f280c707ac03140d786da035a3d4c73d249d180e01387a887bf180c1ef4e258a7a48826fec2e3210909a613486ba9be70ddca9c42fd80360bf2205c3bb081526c622989b09bdb1b1cade49ef93de551a030c73500c1377634b89289b631a5c9e04da98d9218ca6c5c6cd012e3b3a6bfd1e70942034409e89549ae71d6c36e4c49809e0ffa5e6c0d11cb12e6e2d085ad13e527ae0af8ec691cb15842844543812a072a20fc41f0a85169e2d385ad2ad1235e2f8817a90d335cc4f54653841251d4086952c88fb2e0433e8b7c875f2974530929f133901d63ad8074831744ac47241538e762f3204cc3272af501d61d7865303160ebc03a81530e561d7462484eb160a02649a38ab504623d7204cc3af0eba02640a98075031613ac35e88470e560dcc3a68c51189217dc39d8b050cf22f5c367831910d211f490c8c3488fb11f4ae24869864631441df83eb07b23adc1168b5904ae53c430546538eba2cfa1d7c153031601d404c904d0a26146ca16892f0d9e0c645d390ce831702647218153875e3e1c32983af1d76054c03a80990eba31242758c51167e1cec582841b270214ac0c58c348ca721a41d7c65302a6301c33e8c0b075e01d2329c0991736054c36e88d7139228544ff86531385235e03a815311ae2d745678b3524664ca41908b1b076e0e341048bf51331235e0a9807511ae0ebe1d7809891af2c1ca0b8bac82a7362c0a98ebb1afe01d404c875d141e314459f8b05024a0c8c9298335077e1fcc3fd8661100a216c00a8ab520a62ddc61a88d72af935fe6bf8d8b82a63e1a6bfc15310d31d744238a0f167e505c582415380ea02640a983af9ace41320a9c0990cf2054c1b982092282006412183ed05d218d438d88690eaa0e1c1d7415386e6054c394874d041245046c58d7f0272009408692dd018a0c7c03b95e29aff08246bf94749b170dcc0a98209228251ac6bfc0a518af03cc2f64b9b973617a261fc15929fa14fc2b04bad984a19f46154b33a432486c29d94f923ce0f642504a71a8f22852532cb2d0b4a272249ac4f325d122c651b8ae3150a3d44578474191621a0453846b38d6643ba23fd38b10ed0866121821880eb11fc03a85e88dbb29945f885a513fd194ea0b85292702287a296cb45180e2854a0b8c2488ff1d6c04c847f0a5a0fa403a867908f209dc74b452d8a5a35a22b8c97324b514b63a1847f013214b471d872f0eba3e1c6c28b3f18a2049ca7b83230bf21fe43f992530eda227c1df85290cc2211c55a90ef27161b446c5452d88fe1ca42ff875d1f0e361459f812729ee1fec42d95dd20a6211c61a80cd109911fe6b4847f166513ae624867d189911fe04c84eb08fe2ff4395875d167e31449a385f7156a08c42b8852720bd11fe31d8075013210b433c87410eba1d0c6c28b3f18a231245eb873b064617dc50792b102421fcc3fd876d0ee2149c23f884708364f142c08067027e05ca23fd2b10ff61dc43f987ff0ff2227c0908323028a09cc87681f303e222dc0b9837705de1d4c29686d108fd13ae5fe867d1c7635a45fe80991d761d747c38b3f18a21cec9c085270a52485c4234075975a026436e8bfb00ea390c58340758eb602645d68e4300ea02645d686dd17f6194c5cd85150e562d745ed86cf06464bac45884eb18b619f463048b194ee19f453944eb89d619f46128ab91876276c5be44eb957a30ac61f8c5709d62e0236ed3930e861d6c6bf8bad0e5601d404c867916660fa436e85170d920e04ae48e7d045a17cc05084d508f61d749758ab5167e31448d488b10ff20a248fe46dd80ea35fc5d68e3b1c1a1d746c28bd7156a31440448da90dba4f6449a8c349b531d7462885f9167e2ad43978847141e05149588121208e43b43fc81750c82227c3cc8d8b8d4a0a244584d7f813235fc3a1875b1b0a3a5403a8e0d0e761d745eb8ab518a24da404482a316ee0a247084d858eb638925d6c099175a145c28a850f0cf236143ad8b3307ca572438d8bbe9b0b02645d68d7f8a2e143c39d8bbe975b1d6c03a8e0d1afe2eb45428ae31ea228da6bfc0751c1a2f245538a5d011204dc4f981e100052eb604c8075175a2e6c6bf8d8514c2505c4ce4d85a9ee049c3fd87b910b657745568bcf2416577a6bfc0751c1a04dc78f4b9b8a262e6c5e14bad80ea38343ae87431f0e2ad459f8b0517ae29b404494f7024e1fec00187b910b604ec8f090530aaa424c0ba8c350a4e171a5aecb450cfa2d2a56ec1272bb91eb6a4f839e80eb02643d6809916ba144c28d807505bf2e9c8c4407581322d74289851b06e219e416f8ba71ace01d418c8add073e0efc10189630eaa1d5c182871d050a08b43ad8561023e35fc3a18bad0cfa4b9c6304bad94e62d145d68a149aff50bc585430d95f216644e142eb966a16644e442df81322d74289851b06e20aa45d38d6706320e7c09b8e5b0406258c0ad875705be0c1418087431ce2392c7308e65061a1a04175430d9cde39c47258e611cca0c3419f901a9acf146c3244b5d81322d743d6c6610f5a3c825aec7430eb602645ae8d670a722ff433e8e3b0836408c2d74d678eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36560608745119220d446188410fea13f43ad90971bda3944aeb8d949bdb298453b8fcb149936565f08bcf080e2e3a134c36d053609a2128cded0096094224fc7290e4a1c7c30086c31b2a3bfc24f80d32a553fde27985049f4f1b0c0a58601275a40bc84786e91fee0a7c7d35097950a28a454692b113592e6e8ea8353064e2b3a501ca03173616945ce5095a6ee0e4c1b150918cf238c403a508fa9960b0c14f80d32605422e06193dc8f532cc426b44858f52121232cc65929cd42265b2848116e508ae115872685e30bc4152422b845625624d3c9a72615421e503848113cd42162798756a107230c1264fd78eb62f5a629d02b0b063f5a2a1c73b0ea21bac17b8bbf072a150a601c6e90dce03520efcc031896314c6108bef03bd219e39c8866a0ff1d6c75d507b8eba2ad283cd28505fd41de1c494a2a0e7481c39e854121de1d5418386ef0f5213dcab8507186a64724835c287139b11ec8964685939a1a127cdc20b0c9137de34a8f9a882b10546fb5069989e1d7c63250678ebe312a13dc3cd04f541968328c08a0af1d7c6194d939b262de282ac75b1659219e433903e939b16ac2c889cc95572aac59b873516992aae39b8739185928be3ad8c06802f28bc00b49a9955e02245e849a7935216ac2c889a6935326a42cc8aaaa0a702245ea5051892e37d2820c38b03291836237847509de183219ec33d073d40de53f875f14dd20ee41d8bd8a05b19e43de8074983b033c068838b0591283660e8599141940a63d1926297df300c1e68bd880a7014c5f793d2a0471bd415a501f968a28540a28c24a03b150481c4f9187ee008c28e8de31f2125764ae85be9d2f0fa434d8e9691e33f344784e4d9c9a2fa280dc3f700463b4c28e8f90a0271afc35c86e924c5404677f83ad225940365548bcb0112297a765c25b06ae3b2a805c58d14c51f1e8da8ddb0f8e029c0548285018a006c12d50079812167c62542f1853e40ec1784ff7803a006c37486e7053e127c35f4ff3833207ac3aa42b380560acc085857e9ceb39d424f4fa1885611d42d480229ac314bc5bd4bf197e2162c2d08ba296f705e42de4b43968a1a045a1447d96f611f25f7c04b1ac123ee5f7855e8b7304f48d2951d0bd9002e362873b0dc2002c7d095890b7123b61df856291bf23b48f988fb11bd3f7639787330eb62d2a7cfc27904be20522c1c0cf05423e7a209c4130b05233e13e88ce830f061c06a4fb18eb6307a7d0c607247a06a43374f9f86c607ac1b44a998dba2a627ced21322a61ae26bec0d304b522be50b83cb13e921fe43f88af1af93e467d08fcd1f393d2e8ca81349b5f011403c4bcd88ce17c250cd2e5266e28624aed351179a25726b0c053014a030c0ce4409881236ba6aecc111e962da2306c0f90a41125698688a484a71834129849484f714a4adf415182a209ec6ae93111f623e7c21b8f949abb35746b08f9d08723e427d8c44308623ec27e6cfcd1fba30227f0d58b18253f761e383cb17bd3f361e483cb17953e367e68f8c9f8719ec511468d8d0e29c22c7c68d0b1d3e5e0a28c328d1b1a343458a149f2705e441e4f198c42488c1e68be09ceb1b9c3ab4e738cf62afa24ac495230921ee43d8a229c9b0f346094df78832181c7174dd58ebe30da1fec3fd089d36be78c8c069b5b2aec3448ac49b5744d42c043fd9f2e0ff24f5ce8713d63702559c75d156535967de8f931ec921fe43f816902c63932227cdaf1b5a1154224844f1b5516a69f28df71aca16a26ded0ef09e62f0a45dc6071176375401544b1896239d47394daf9b5a36bc22584431b7936be6d784511f3d268e4d18aa90b4626ba6ddc02707f9100e6f784031c0136b66d68dbb088a111c6e04dbb9b7611347e14f8d978e2e442818bb2915f52cc6c848ab915619da074cf8d01d222ba7ecd313049e0b8c7c04f419f464f947a08dc08f5b2e9c3d64fd38d8a13527e3cb411f831d7c5a94fbba00a499c161458f94461a2450b4135826a4e0c2c74faf8d8e3da27d3c14b16b644b27d0cfcd17d2304ca268c549f37401432b82c29e770c0414f4f0d9e1a37040b18ec69b5b3e8c7ce84531b59367e79d8d9e9f331d6c3ae8c509f2f0eac4524f938d423f227a0c44722d63f0a79dcf3b086a3d027c7c0c5019e08327c1c75b164d3dee07182e306161fac85e90c129513de6562875f156d3dbe9ae8a22906f00c40178002890b121441b45a99bee422a2c7cf6f0b52163c5004f6f9422165c6104f6d87de14726fec2111bfa56ca7b1c6c92ab121a64348fc91efe1bec7e14f5da9f61d527aac75f18413d4617b82c89e970a2455444ff89fe2fa27a2c0fd0a4130a66b385e8969328645a4814518513cde28083c72bad3c7e633875f18a520c63418501078e20c2112c67b0bea08926b7cf451ade2e72772c69b07d23b9200bc0171cbd3c4e29f83dc802f0fbc3648f1d1ffe012400b959f0142031c07984a7206d27e62d6859513f13c1e441889b25ca4f5ca104ef794e605e461d4eed8be63cda767c22d05713b2e18287529d4b150495f4e9d8e16156274ad20b29293a2e77b888a9cfb1b2c1254e658e521d320a9c5ff02a52fc65f88595173939862fb861b28361db272dc5f720e928be1f7920294072e6c4f049f3879a089a2a6c54d25c9263e098812f1b0d078650181e113e5255e4ab898f145d) (ReplayFast.packedGroup 6 0x103c84b42eb870e25ba07cc2310112381a048c75b0aa603e406080910b5604fc1758a150b32295c61242eb8e12295c20883430bee151432687f90fe6221c730832305d5193632689c913fe281495783230a5e047c87290748c9b16649588b348a8b26742cc8a608687287c2cc8c2e8533221c730413f9b320c32048c7090aa603e450181e11532299432692af06461fcc3ff873d21de46241bb838b068a0d0c09f8249082e104ca77857f178615147d78c0305320244015464d95e215c62d289c28aa703042a9890f0e8a230c3fa875b142a29cc58592b11689154e06080f90aa616ac3ad8fdd0e8a230c44185710c9a272450c83bf1b6d193652b8fdd0e8a230c43687f50c9a03347d3812125620cd45938b39169e1c3c9db464d94ae1d1446187f512ba3e9c09092b111c22c6a2b8ca5711062c3c33593371b2a0efc0668b1e8aa7030412688c30fea21542a988e30eb622c45854553849a230c3fa88550eb607844588af10aa62b8a1d7c31906e23da42b882d481f3030407c83af0bd60e6c101820b2ab2300c36743af875e17be6cc8d72875f03e4060824d11861fd442a83ae8b7316e48c443af9b3217bc706875b03c2193484b86f701120eba2f7c5ed0d6e0e6c105839518064dbc3aa40f981f21d5c2dcc38907160e544b185ee81f303e41c9875681f3030434e87c721de3ccc84d872b072a04ac367838707160e243a885ed0e3616e436080c701f20a147e8825b005238ba360cdd30d823f44ae3903a8b732f242dc8e58a1371d4c38e909a9e67142479948f991f20e7a799c1371e65426e2b08e492a42157a7f5c6131fd53c7e7cc8f1e8637181c18d4bff8e564e1a205c4f708152bae29e8bfe80b3016457540938e7a4b82032c04700c9018e0498062859b194c1668fec979f072c0869464979344fc3a84b3385361f92528c17915a9265e1188996941b162c294934e93fb1d6c5854499810651d20c3c499030d257629d8b3314a2257458f45ab8e56512a2c8ca0d0b2216ac4fe46f7979257745e74553879a154c37b507ba5664cea7f5c3c900453dfeae5919e9eeb1d6c0f04e8f82be3a3a6e5c1271b95263e390898f0ac53cce7bf8f331d0e38fc158898a9aff479c9049219075a35fa734ce690ca5385e104837325b5377ea2b8b92963f294490146538412194c70b48f98406377a3d5c71d1e250306060909d2b010fb61f683db0f5503060608f05213a030484d90a5163e0dcc00a873321221ca49c9875b0eba3e645eb8b77186a2ad424082890e9a3fac83d8db1189a17e41ae86a911f23dd283dd3510c523d7a7f5c7a305452c7e852909d2136030400a8733212242ac3ad875d1f323e1c83d8bd716ee30d458f8289090214ac34d835d0be617e43198635189a4d449748feb1ebd42ae84e9392a14b0304852909b213a00544aa817527261d6c3ae8f99156a2ddc04c88090fee4adc95750a5a122427484d90ab214a427a855d3930eb62c7e6b78b1f0eba4dc47c350a58a821aca84fc75b0eba3e1c4238d69282e283a84ed4430181426e06090598e521b0c7f6502f81be2efa80ec75b20f53cc6908904c9e5b1d6c55a469587d21a52791cf2315e13bbe3ad8ae29ca3049c9718f310e8935e6093941d29ed1a5634a93c08cff19fc3fc4a838eba2a0a528c1ed1afd22c695783351e5a2cb2060c58501811b764898ee88b0b1b2c24fc729202d030624f909101821d6c6b482199d761612060c0c1093e42443ad8219116229446cc86dc94a329440f0864d163e29040448a8c963f0c8c58f833497a70224326c13703c2000a10cc69b015208643e340c18182127c3ad8a028183127c84880c10eb635a42c2d581049a230c6c287f529ee3e1a060c75b093e030484885851af229442ed864c94a32f245938bd314a135e65918b9d149a2f4ea7b8b1fa0b20932326c64d169e2cb45208a8d16720f1c24083a9276a45c2326c24d11861fd40f092ae8b0b2bc451b8ae315be0f1c2ed8ae315fe16149da83a8893f127c74b875b0c9a1d7458f8bb08c9b127c3ad8e9714ae278224fd091049a127c6c288c30fea394424fc75b1d2e03048488bd30c9a127a5e9ca570eb63a5c06090910d2e1cec6d881c90eb23bbc9668265049a008446187f5212d127e52b87091f4e127c5f28bcf17a62b8c5f08b270a5e17e48f78d789f4f29045338a6114ee28dc53d83230a5e17e49a74d799182093224fcd79077e093452b8709118621b424f8d951b6e2ce459a84810a5e3f7c9de8179163536de3fa8db7255d36564368b0f15fe2be45678eb30bf214bc9de841d15a9127e24f88c29af3420c3fa8841093e161484b917109022ce49588a048b0b2a147599170893f1fd433594912562287a060c7290c02052c8ed80c1093e4eb481785850e7a40749b483308b0b1b0c3948fa6893f03048ed849f019a161224fc0c102960f841fa85390c021ca439e93871af2127a060c0c123b62bf63ad89e195fa2e8c2cc89e08183476c6ca85db018136568ed86c30e5236547d3d2eb1f4d42661c3836b0d8618041a0839e9b2b1ca43618d950e9903067188697212203043a28fcb91861fd47cecd851ca31d743ad9581141e4ac45824d95829638c48ed90910d2e0dac1fa83e120221b0c3008f9d077e245c1c7839b1cea0b0c374829f004a04cc0cd8ded1b2a17b26f6c3591b09)) (q (ReplayFast.packedGroup 6 0x8c0f0822f9b4238f20f0c37105521b1425485d90b5614543a6813703c232e418c8caf01d60c4ca6d850c8433039407c861309d6184c345942d004503e607282190e564d1c11780f906860dee3ad875d2b02500c55a4343845e4e4a119c5c5239508be07282190e564d1c10c80f90d3e03941178a57285a1d6c11981c9019a1e6460e82811b4623941a1908284671d6c10c80f914ae08bc3469401083908be10c80f90d3e03943098a57285a008c3ad8acf045e0724066879915f2307434e8b0f2456065c20389c3004e05142138ebc845f039407c821914ae50b43ad8acf159217dc2548921150a2be4a20891d15aa09345f58289064e230c119822f116a226c29885330a5e1a9424391ca843303e410c837b1f0e56042a68d8486f74e4c10cc21901ca37844448219019a1cc210cc0f904320dec2e88d851f0e153619187330bee53dc72887f90fe6221c2a6876c8ba30864ac0437ba7260866072837b055203e430982190ba2175439993470bde1d6c5b381e1063223843268c29140517be19187330bee394450685a50eb626444ff45d5a0aa39443ad8a648ba30864072837b0c121ccc19193470552184c3ad85d11da20c641db864c86f703e41bd85d5203a50043ae8b188bab4e4c1bdc8890433039407c85f70d3e17bc126872f1186226c48d8649183a1e7c23d848f0d462e9c95d40f981ca03e4366825d01f208646f080e4843303e41bd82191f321d6c6078a7b170a24ac6cc8c2e84330dc429685d50eb608622eac0e5061a1d6c384868d0ba235cc7288b6703c223822e8ca5d148a29842c585d51419156636690170e321c5433a437b86f619aa296c38716650dee9c987c701c90c361a68ed081f303e41868f990eba3684387430da72603e607280f90c260c341bd8a57285a008c296875b158114b6207875b118630bc2ca824c86f7039439586c525d6295c1bd875b083b2a545148aad06a226b21bdc2310eb61a34199837b0ff236844438b8114ee30ac1a8852c861b03e43358a57083a1d6c186441d8e56039436292eb11be295c564824d1186201c436875b0ba22b545678af915fe14bc0bc841d0b7a2e6c2f9855881f321dc4648f990eb61d746c28f871ca235bc38780f91fa9232643b939291630dac898871326d121de43b8889911217bc3ad8aa71ca228a2444c40f11861c242f7874490ef039433587c791be1cc62f7872f8eb615561268af115fe230c295885503c2155233ac29b23b22dd491883828c9b04dc0f08cbf195e09b414182790d3a32ac6358ca9085a00cc4ef40e58c2603922a9c027032d03962a980e50baf1d747eb45538aa61a2c07290211852008a2a9c55301ca175c048822d1f060c8c3ad92cb17c9175e6d0855301ca02441168f8306460dec3ad8be08aa73bbc072c64d0cfa1a1c03a809101ca1d747cf8c4c81cb1934345802301ca19d433e8687012208b46148b4b23521fec42d87430bae154cac546758c9a1a2c3438023285e30a46b4464d81ca024433a864d045a1d6c3ae958106460dec9658c4d1b423e62346c32513f519363468091045a1d6c52b864d17f62d2c35e83230b564b2c63046bd98562af420788c3049a166450d464d94ae1d6c38485f506f6488c19283231116221c58d87fd11920334326824c8d1b0244116875b0d1a1af43978b2d14ca3942397d1a90ff2221c31086f798523faa35ecc0b16963a2c78c468d8eb60dec91183231112222c596885b0ffa0f346e54675a72619d43ad8bfb161d19d63978091045a488c44388c90e8a1d6c09f40e581ca1a2c6c2802318521d02072c5d101ca0244116860906460ccc048822d0ff2221c31083bf0abe159429f913a8c131d6c52040e5812208b407291a90eb61fe44438621079a2972072ca3d079a0f043108a3b11124e2c42d80e5147d17463ad8a368ab311ec14386be875f0f342ac43518242166439888e081f31b842e840918182024407c8e0a854f2c0c3a288c30fea1d7435e40f986a207240608091075e0d442d3802301f23ec434c831920ee1cec780841b0a4a182c15382d3119e03b207cc0c101220ebc1a885a7004603e4343868d1d7503e61d78351018202442d380230d3218249c9875d0eb636145eb80f915690d4604883af0f8e0c6433a837106a21bda33ac371070e19d41cf8f8f202a0b221a8c75d16321d6c6c28f9d183e283c5bb87f30ff621dc09088050f7230d482d817903de4aac1a847c781221d749c9870f8eb6560455a899718990ebe04880c10e1e1f1c33c80750d161b1c7d78023075e25cc788944b0f9a568c23c47c781223f2c126470f8122030438784eb8eba1a1c03a867909d62c1455a8b3f0e76205437082310e660c8c8d482490ea6428c3f9470f8eba1bdc048824d1186103c79646f781224e4a35eca0914d64ac459e468d8d7a307a2e8c607162514b650d85d113590246060809100ea14b42d58a570aa61d6c06080750cf228545858a7317ba2d14612901f157204842cc8e430112092440a87c7000653f46f7455394ae01d42d586790d16008c3048c3f185219f43438bdb0e822eb43468b5d157a16640a280891bdd14b66cc80c10aa627f43ad852c8aa70244060868b00461bdc61485528def01d46d0942e8d831b8487745538d0e2f6c3a0868d16ba3f841e685a5127d02465fd80908a8b199c56a43438fea) (q (ReplayFast.packedGroup 6 0x30321dac2810ac106fea838427076a16fa04dc69b0a2a1b242be8d77104e026c0df85ec8afb3d0c2be45438a8626ba2bec5150dbe1b241f287af09ad15365e08c2d181a4f2c5f145458bf2444a2a1c9e7026e22e40538d6d133d14c6575860f1dbe4cb2282ce1d131d134e5ad84d289ff41140d844eb981a049c53c44cd82ea1792262caa9024e28aa24bc1ed0f2512565158121135d124e0bc8b00892305e480c448f850e020c87f44859ce62b12114c0c709223fdc114442383da389220bc1311b4a158a207c6c5018e1244288850487e32bac5ac83f1026215921fecb170cf62c421fdc58927cd0f9e1b88c0087633e3462a84ff178d0dee371923c867b570406a42ff9cee2eea165d05f11fa046a117c7f5100e14c20cec09f06ea48941bd81c6820b181c34c86e32095026e04d83e68203091c10d915e81f342c43e740938d8a0dbc8b6849680ef03e4a218077045e01d203bc10505961cac9a382cb020a03e41b988a7070601dc8c480770eaa1cec165810501f21cac21080770eaa1c741b988a70202093446188830abe184c1df83e3266e4b9450c8ffd1692395a03bc39500ee0bdc07c82cb0e5604142108373114e01dc18b8373073e24bc5fa819d0eaa1334a14407781f20b2c395810508420dcc453861307120e2c03b841d22ee008c04980df0b4e2e9c4b6824d012a230c0e5889b023e04bc71091a721de11ec36894210cd6105c20787331515024e29c9177125e0e2c1c4837301261a7417f83fd28ca04bc0e542ff86e6071c4b684cd09964c34242407781f20414165872b08420dcc453810105fe1cec08280f906e60b2c453872b0842040417f839300ed04063428591134e0fec4dd407786e60e2c497872b076251bc7f383fd039606740978707174e0154ae58331044601dc2af9359098e0a0c19e407780ee04021fec4cd26410ec61c58389076225b217fc2cb0e5603e40828373049a230c441842107160ddc45382ff266e0ff408f81c528de23b21fec75b11821ffc46187f52a26103c2478acf0a8a2be217fc8c10ffe230c17f89bf159a2bdc3338ad285ff201c3fa840f0a622a420cec373039654b4097946f2b820672165c0f9020a0dcc30982cb0d9a3c0c9b482ff078715f41cbc6cd06e63c0c9b48ff1013e4894a96810d0ba247cca3242ff86e61b3478182ff072e0f0a17fd2d105fe371a1e1c3730d9a027c912952d021a1532165c3c301f20dcc7818e3505950f0e1fe9189078604143628d73049a230c2e28beb0eba184c84f8a88882f19ac20788e11525100e27c875687fb0e54165437b821a513a165c3fd07260ff41c3838b078603e408283730c26107416587470d8a100c04a84cd099613145d38423082e03e41bd81c5023e124a1bdc0f9083a06dca329239004a009c7ed83b7049a230c83786130c221c9c3a7837b26860a0c4348d65274631421bdc48f15060dec4d5448f9136103c33589b313860b5c4df4423812a2e9c1b993fd234e06dc2df871d0a86151c3a89651084611c6238828308dd108e011869d0929100e1c386c520de0dcc20e838b033e072ca96946b1f0a0434a85944f02720674016848f174e0cf408084bd00462e5c8d38f411c0a108c136869d0ed6367c31d8f6b05c63dec71c8402891f123c26885bf0e3a522a165c0f906e604141fe841d07160e241e1874d059602545d384eb082f378c20b817a89d703e408283fd207a13ac1b98f0307160e241e1841d0e9a0b2c04a8ba72916093446187510da23c1c2e2c66b081e2aca165c373033e072ca96810d2a16513c09c87a9005a2e5c6408cd10596339a275c387071613ac04a8219174d13ae1b984eb03950ff61e180f9020a184c1fe4493849a230c3ad87f501f200546b4840f2a250ff61b9839f092609fc13e80150b8a026c2e884cd0bbe11e41fe80228ba33c0c3aa45c586e60e7c13e827f039654b47c2810d289e1714068918905ee3e822e2cbf5033a421424784d08afb08140ff86cd013e0c647b492d1052e035424891ad016a143c5c687c124f51536a3581390036522224bc4972855040604a831f0a2e0402275d52d021a513c96c819c89270dcc0cf9131073e4e1413f827d19d233f46968c8503a600cc86982cb02d2334c65f85e3079f042c9f643c3820a03e410ac215070708241b9904d1236192428887ac842b0dcc8988713209a246c2888bbe821351241c1410581f20414a21849302121d6cac08ebb183e24bc29c91fb0d8e157c08f8f99077e471c9574109892603e4a21875b0eba1c242eb837b2b022ad43878f990646103c11891f50c761cec37088010ff21fcc3a98887100a0ddc1c3862127360d145bb83cf078654548b781090429124e082875b027e4e4a082c0f9049a230c46087f5100e1ffc249840f0eb604142eb8a9f164e0c6495789e5024a1532082c7090eba1d6c12688c3081e23043ff88070fea220c07c927309d60c642a68f872b0224bc19186c718a217dc08292e48a9b0dcc10486e513320ddc346853116ce274458d8a57116e2db2275c0f90c262a9c5468ab5125e295c95786cf09d6047c87293368a67300c6ff4531a1a2198c80c44eb864626b455686bd0b6622da249c0f9090f510c9c9441da1ae1f5c0e243439c2e39a40ce42ff84360bfa10cc6c51806563a0f0c4930af903e607c80750d161a1c07286130432) (ReplayFast.packedGroup 6 0x2dc1b883cd0d7a05d40bc8a790412071c0e28083023e12dc9da83ae842b316463185f7169a0c9c05b837118ca2c446008be3042a31048348a57185a2aacae2852f0da21bc472d83bf28521d4210ac3490ce241a20fac121256207d427f40b7a0d22d3458880b7181a2874a0b8d99185902de2098c63016e316455f8b4d16220c8c10a942d178210346168259188208cc0668b82881b47ec206919484b31ce429782592765085605b8c590826318c2fb9427169a2c441918abf042a29e45f1808909d6310424091e9077e15f46168aab0aca14bc08f915089d708542084413816e3164a138abf169a2c4419182150ad62f8c19784131882295c3534413842a2afc53c8b11169a15ac5f1808909d62e0c0bc84128ad713ac5c180b718b2509c5a68b110646085453c8883188205e433f856b14f1220e5888215157e2d3490386a68cff0cdc3fd87b9174113ae27588b117c513ae588821514f213ac2b5c121143913ae10a8abf14f22c445a68323016e3164a13808906d60cdc3fc87fb0fc21ee44a481af050e05d41c38366865f12a460684eb1b3a0cdc87d87fb0c3e216c74e40b78e520cbc975867f1882085453c8b4d16222afc5c18179016e2222209d047143902de10a841318c6220c61680b71621104e33f8c41169a2c4410a8a79157e15ac5c1817908260262453d2b1143915ae197872925d50cbe33f8c41110630b42978b4d16220c8c55f821514f21d2c36186c918c62f8c2408089183a276c5c1832f0f3207bc0ba856a865f1e641c38197073e00941979094910719fc62087291622085453c8a1d0242220c36492eb1d2a2e0a441c21514f22d345888a1d0cfe310455f8be30112411c0bc938b170519fe588821514f22afc5a6867f1106487c903817511132f8c99e8a1c91072d3455f8215162219fc353cc2d143a29e495887fb10b64b24606853b11be17045f18175267919fe588821514f22afc5a68c63019a2e0c144867f185a220c50e91e7256211ec3fc87f3113e1ffc35386670da20ddc3ab4883819a2e0c6318abf051219fc6168b4d1622303443bd417143919fe5a68b110646085453c921f02ea0d4c209ca1d10121fdc95842e98826424a10acb1120d2085417445058fee47d2174c5050c6a30b462c9427169a0c8c8348209157e28740a291f50fe61ffc45b837705d21b942f1827104fa360c74646359b3241a22bec3bf232a3672282cbe3169a0c8c834820906e62afc82c8c630afa303450e8505101221bc33f8b8310ee047c19a87f30ffe18d452b8c2c8c6b2d3419188b706ee0ba40ba818d0c6921de8fd81c5241230b40ba8635a5263102282cb4d143a1ca419187f7100646a4957822d023e51d48fd8c2d116e0ddc7f686e5244e09fc00c804b0a0a18d22becbe3169a15f43fb8871a81e28722bec54b20d241646318abf101221bc33f8b83271603343cc928126b63102119cabf05122c44191853b0bee509c9628809113a08cc04c414186e208b418c914a816f29e405b83bf07ca0fbc606857d028102de53c814b016e08b462090cd02f214bc3f98efd209e209e14389cd0b7919fe19282892afa0d3c0ba837705d31b941048373038a047c0e380f101060ba418487c7157e02946bb8c59046219fc19c47c786321b920fec0e103f90cf64718077117103ee46f86cd0e2e1d2438985c10ea21d540f58307067a2d5c04b8ed50bda03ec16c47c187fa2c323d7c01b2a6d1dae5a98077168913162628a868e87082437292292a591c363ad826885a30dcc6bb426980461ca41348a4d178e0dcc83680c105a20e1c6cd83730bb708249c242d1978e008c3948269149a0dcc83680c10eba2ec482685db05a25474329426995be09a43b5870d178e295c3a187fd119627841264743978e067c3a18091045a46a4591476b9b362f1a386cbc7033e1d0c048822d164646a43fc8845004619e403a87bd077e1b0c30082690e562e3c80b92eb15361c348094269973a2f1c0cf8743012208b409383390ff6216c56e879b0eba2ec48c485db0e7a0ddc5d4936904d11d0e3e087af178e1f045ce876b177219e4848874300e91f063b58bb9178e0fbc816876b1772067c3648729178e1c243ae87c125d62ec400b8b6114ae047c4f088e08f830fbc0a5822d0d921ca45e387090eba4bac5d88b6114ae278451a47438f7a2c8c11683bf06461d0c64447af978e2e743ae8bb11ca236645f847a99eae4342134d0c916c109463658601121a0a6c0a58269017209423cdcba30eb62e923c9c12103ea52523c2c2891efa43423b5c613004517fe2ff86970e6336a4060472f8a76482433890a123e21e12202c2e308091c3e31d8dfc8a7f072c0e3810d2a15014e90485610aca14fc0294707802a0a8a37cc16502ce365a123c21b048d14b61b6852c8d7b17dc7ef848b10de21c444288450c361bcc9fa468b87d2052a342c6c91df119d680294c7284a133a331c23115a1196e118917c8c9b14544e74611935e0a244e942d180921be4aab82d10e9918269a18a810c121e6c0b58d808c132a044698d6a8c0f00646dd45838b06065c8154497892e109a302c65b018117be72f80c08bcb3dd445c45dfab3626ba2eac0250032091a2e8d22b120255722e2cbd10b122e4211ec23d0b8a157a11ec6cb0c0a08f431b45c58e4209144ac4591850e4c922becbc10b12)))) (q (q (ReplayFast.packedGroup 6 0x4d2029c2450a621cac999892f0d865114331805328860fcca4082f50aba1a6ca4b43f38e564ccc49786c300a6510c09783f30cfe557471081348cff44d42aecf4b026a157495f43f38e564ccc49786c300a604c409783e905fe157c014871d094a1d443aa83dd2a5a08145d3869b07e5198e3959333125e1b0c02981312886147490883e92432157c9ec871d1e2654b4a458f4480a70dcc2b280531e920052122c72b266614c412283e90cc615848fd871d06be04d2331c3f50266043c08682cf07ea04cc08780250aba0fa4395956b0cc6180481c81350e5e4044338cf3b211d198e1f483e10e5635fc25282a50cc60304313903915f9091629885652432157c0f681110e421c9400d8245009a011c97780c102961d2c2528c53054a198e51085710b4a1844707464d87d247fc31ac04d0221188e2fe94fb073d0bee0c782fb080e264a2dbc1691d1d16968438a208b170c8c1fd457da1122e1a2b8c9e72a32267a06bc17901ad15ae1c288f68ab3198c5a343698e921c641b4454ba56a4b220c1d4fd27be060a299c75d1f81094645c8f4c830f2d4c33d8b468247048c0908ac6827f1d441a1871d030d0396986853e813314cc04c86c3027e2bfc39480e515e2094442b8fed146e270c2d28e5284a3094456a853301322b3c193813f15fe0394578848702f2416451b448790de202483840998cd6094456a813f15fe14cc0728af1159e121c51b81790a9620244378099275e2a140a38ae28a9701d40728af1118a15c41264487a72601d4335825115aa04fc29987291fda0b4436580c11d662a14a33862b05123d7c9ec904c84a3152c29984870cd60904128454b8a66121c33586c30e524bfc2a5455591aa03022a5c0e515e2152c2c5938b15f1152e51b8a85090e19ac09f853301ca152c848902d045a0efc79188590fc222c45718e4f2021152e09f80e50aa9121e34f8075027e14cc394836b20da3acc0728af1027e2bfc295938b277a2be4437858b118a093209fc0cd0a661614542854b0cd604fc0608ad528ce0a242438a3715aa152c335813f00ea14cc060822d15c61ca40728af1150a46d404482b91c2a1f7c3ed86230e122134402889901962b3c57c8b0f064e14a489e454b8a661b0c39490170a6604fc06087290d862a1457180e51fda28dc8da8bd28a170efc816413f8a6604fc36487291fda237a09fc5330d921ca4975853305a22b5456783270e662b5433585330e5203945789347150a0a243ae8b05123619245879073183a17e457c879f0a5211ec77d40e5a72604fc072872f15fd03962a58559012228dc52b8af90a5e1cac0728b0b0a1621bc462824d00ea40b46d083e91dd5142e57185b10a1619ac7598fdf277a2942285c6c30e9a4bac28545598a660824497837314ae2be4297854b15c64164782866b00ea0934461886d1fbe05d496e8c57038d1536362892e8a9714c4299c0771615142e6fa8ad508f62dea0dbc047021a06dc09944f994c6101c52744eb960e1f02148c0e3052200cc87e44b78bc64f7c2e04307860e1d52209c3252bc110366338be90b6e31121f9c4f909e611ba1efc6b51fd10dd61ba9452872f24ec847436389e21184804432f8216542a18ac3152b3a285a18ac67d1f850ba689c8754822304dc09981110abd0a5675d887a84cf015c0ea84df138a42f48704259997e1d32119c209013e1b34326819d177908561cb9347040a07fc38a8c0304cd07861ef8eab07e5063e4ab89d71492048456c414786e235da0a0c3751aed035ea4d87f3209e20148e4906b23a902de0c780d5032e0a5488a40b581ae07840a08b83016e0dc413180b51aee19443fc8c590ab21c6444f8c6306c617dc0a340d783c205045c180b717c6035c63180b50fe6413c066938b188230b4240852f277902d605a8a791622229c5a640d79db6035a05ac1e118ca05045c180b706e202d406280d3052a0c541b392d10dca06345f18521189e31042818215036606d450e85e321fe0b4c63184a309023afc13b8e7f02be36e210ac1e1016e02d418a850a816b02d40f08b4d16220c8c0a08b83016e085447480c70a66318c3aa871f0e261cb4a5d873d144e0b3c36c8c41185a0a1c0c48be30a5e120477d85f71cfa316205ac1e102822e0c05b80b5042b03440c29317222a1c7c14d86ef0ea502d605a81e1169a2c441918141170602dc47480c70a66318c3aa871f0e261cb4a5d873d144e1b646208c2d050e14bc77d93bd0bee21bc62c88571b9a153205ac1e102822e0c05b847b01ae241c6318c4109022f8c05a908511d107860a083871705050605b858503c22c440a08c41181a287447a863513dd078605b85ab03c1050605b81e10d8e0dc40a0955918190506588854b016e07843638c59169a050480b89e9255e1fec42d83c31b3a156c834899113dd05062a58b4d028221dc616414198b207845a68327016e481c2a090ef17c60cbc0a08e090b7d078662c8c63042a303458881e108f608cc12c8635155508ce2958233188109662fb8b4d29621fcc43842338a52469c61641e198ca08546068c5920d2318c1a482331882103444282591dc214a45e08c2d234e487ca2185e90bc60784174440d98c6202444e94210da22c445e484cd0ead08ce631852b04662f8c12c886f0b7a05e41c18a7884b317dc5a6832710d6366455542338a56) (q (ReplayFast.packedGroup 6 0x57bc0938cac8213242403e808100f625948e488750f7604220fac8ff124d04b6066890900fa01ec3dc8109a3c2249a066c0cd00fa020409681f5124e08bc4c285ab2896254c38a8109126e23fc4068873239203ec4b2410996ea1b1c14d8108845f249c096822f12f6473c451880f11fe1412117cf0503eb24640fa8985025a0ddc066820906e6249c2cf87f311e624c4a078323255e254c08f91fb12b622dc400822f0a09167e03e88052afa14161c38936842b01ec03f897e83eb246403d807f20b225ec4938931129214143ef412d924e24c406680fb12ca46244ad852f0dca0c241b9807d00f601fc1918319123204b411882b712f61f6c82c8d77209e26147ef8944819b23cc066897512ca249c10a81f512a50856092859f23d907d64ba80ab124e01ec497890903ea24c2066c07d00f625d449380cd126e23fc405880d0fc221143dc8215121247840d780ab12a6047c90188f70e56405c48c48f7877e020403d807f129225ec8b883ef1289085649380cd126e23fc405889f108a1f8403d807f11ee25ec4a491cf1232261410a8945239a262247bc3730e5222fe055874c814f280429488fd02f6142486887fb10b622fc104904d257a146c4f383af142e3c1405348bf82f6142447b89e7257a07bc07d88be91ef23dc47e90d10ff6216c500852911e623bc0bd83af142e03eca18808501ae288247eca5511fa2bca45fc8bf11ee50c4a4a8a5511fb163457d48f7a016267a45fca5f117e2bca47accb9195e1bec66040a7a88622e42a18137014e000c0de858d2019084e1099394887b16ac9c5843c8aa72ed42a98366887b1cac359873d06e2300429c90790bc210f2249c49315ad1ace29c872b06e2514c35948ed823e1582474c0771c15238e19985ba91c30ccc9ca48df975620ec5708b6317661e4c52748d588be53a2444c58f10751be678686f91111234e7c3875f024a284216fc34d05bd233e75285e3243d231639f841e892b125454348a78bfa17aa3c4d3df0f121c9a444cd9102de3a4a433c22f10010b2e02382ca90c7056431180192b71048e4c68123147a0494516444f914a50942274821850e289a263c4c70a3910a62138429005235f23a0c59900ea1a1e12688c30fea0ce42e1468194da30d44b580848b333ec457e868100ee1d6c50a859918491a066b9860f28861932109d0d10a91070e13c87bc82bb057408f831509d6049409088c903861a1c44491fb042631543538680842747ec1b981c52456084a343c88923f602d418a867b06e60714915875f1896084e2b2904d0f1a18220e1c315023e13ac090812502ba22244648315016a13ac0e1821318be17d410491fb18660c8c62a867d0d034824622467d90c619fc2da8866842702d433d820920cd070e46481c315d2082462541c3816a19ec5a9415d862a13ac09288890242047c3a091fb031605743ad807704122ff20c5c1c30d0e062c5ae41c383862d0c0a28c22838719f43408b43031705145d6415d823e003c18a84eb024a22240908741038605740c580671d99062e03b91fb1b02084c0c588210ac9084e4538e0a82bb0c54275812511120484007811f03de05ac0ae8169114e084c3a091fb2412231418a807706e62d0c6238c23187251540e241c3a3f6070a109c00f118a02d20e1c5e302b64f7c0e18213018653242b148c5a3f615842b293df1b1a09ac46248c9ab0e29d2453d1fb114e1592462cd8d1d42117c3218eb8914f30fc4108d8c91133f846029594862b0c5450d8a13110b1a1c05a4883ab022d0243dd2a90462295243bc9d30eb6274241dc70d13c5183e30780c08f5b0c8c481423d87d208f22ebc5d710750036079800c8f1304540ac45bb81322c5a29bc2111fb1101673a84a482a71ca40a942f3954a401a146c42d13450a2e093817926f219520e9c0331ba21012043c3bf274902162408179292a195486881d30ff21fcc3fd889f209e20143dc8fdf0b7647540d7870b0a6a14dc145828d010e021435184ed0f1100ee11885f7064a0a248668efd1d6e1fe43f9803b0fc2227c4028949056a1a94354916f01ba069425782f309ce0764856479fab96254235bd2a5258651a22e1c75b013115266c78b788a8f19ec05a4511951e2a1c5548d79145506f64d48a62832b26bc5438125155104fe0de855681f717a407d85eb04120334101879f172a1d5c10580d50dd21d5438e85c129c2009c2508713097a4d3207dc0fb019a034c06380d1032a17b4277851109e604fc3cf419581a2033410490f50f3d03ee066854728861524a7c80cd0a8e510c2a485bf01f60dc40ca94530e261d543a8856f172a1ad418e85ed01e643fa07dc0cd01f64d1a0cac0cd0a8e15242df83710942009c0ca94e101861adc32487ac8a931c742a490410ea9151e1b885c10b862f2438b85471fc613dca2584a090e336cc05a484da5aa12e23e0cdc9162d1cbe5808a6925622cea384ca87155e1c2454745598ab22a3a384c323028a0cd43f987fb0ffe1dc445b8ec502e11a9e9cb872b0ebe30cc3538be916a619fc81f83d70902218453f8f1f0fea0dcc49791a928a61b0c9fd8c5e8d4f1d7c61993970e564d1c7bc8b53207e0f5c4308a7f0fea0b448fa8c5e8cff3f3c81f4663811207d22aec12114dd0fce8fc80c0848b0fa481640538a62091449786c32886014c492921907d2) (ReplayFast.packedGroup 6 0x4dc18c8f6905aa32bc04189cb050e0c8c19a87f90ff6227c3dc9405035e06c417381cf01cd044604b8a21014e21dc1b58d77142e01f452a89af0bbe0ce43fc888710f650b444440a780fa029c4d7899f012e288452a80fb140e05e48fb957c814f01f436683e7026e03ec1b88349133e281c0bc9017194a066406780d103d60c6447c407d812e288452a88ef023e22e400b8a1700fa21dc01d83e7135d01f604b8a21023e22e400b8a170bee47ec500811b10761cac32885df1446222430e8881111a0184026c1c90169007e0fa801f023e013403e809f28e901f60fa8371009a1b3400f955911710136026888b0ffa08ba00fc22d14aa007c91a804c803f029c43b81f506e2025c510801f142e08b452a8c010ca227d4511807d133e04dc9228339115e1fe44f188870a2a4aa437e8cb880fb0dc4104807d2449029e0fa837114aa08b404b8a21003e285c2fb85cf0cf212cc3fc8887009a3f8c92e83bf064a0c54444855f046614544fa899f1656029c4278a00809b007c50b8097144208b492e83bf13ce36d44fa90e5009a510c08841f5944629544d7801f012e288450b85f7045a085419c87f9110e1f8443d836710ee20940fa4367a0461e120fac01f142e025c510822d14aa26bc10a83390ff2221c43d88890fee50b40fa4215803e26bc50b809714422954477821511721cac01d887725d61b3c4e5942d06462224a00403b80f600ea10ac07b0283511401d8876803f08b43948a230282047c11787f90fe61fdc3f08845100a0d9c43b836b0b0a4bac6bb89af0c5e007c24c8214803f279c4d7811f012e267c2b888b9003e480c38185a509690d9e394933314aa0c941a48097144226bc30882b52afa51a415c830906ee0694372899e845f295411691a9139505061168a551e2e09044378729045a025c51089af028221dc1b58d7713ce07d47f682090c5e0854041955d28d605d40c69195140e4a4c500421584121f7c15d8309265507d64f389af0fbe1ed44cf8571003e06c418481ef2655050652a89af113a20243ef80971442288c1168349064a0ad416b94690512519c18480b506ee0ae437286970ae224a409b86ff1ccd025e52a8097142e07d443b8215028208b420888b909661fcc827822f06ce0ea41e19051140d10460a0822d14aa07d443b83252372025c50b86c31446050410a899f03ea21dc300886f0ebe284411780fb14ae404c5038a0108f635821e1c215133e07d443b81790282025c50b86c30c02288c3af8a1120260c3423d9179140105066d38a11045e26bc04b8a171c6219e40a583bf042a267c51181410d160fbc41d89e70a02575c42188331b42014c52b8457016a101c50041419b4e284404b8a1702960efc10a899f14aa07d443b832513ea22e40a0817928e2215c24343a9842a025c50b857106d3245c1284367812e285c3618e64845f025c50b86c3093d085604b9059142d07d604b8a1702131ca436192ea812f295430981091396025c43b836b070e2ccc2ef92970f6a1f7c45886130bbe26bc1c3836b133e29544f3857122aa007c143830906ce18e499540979b42272c05a87370c260c5452a83230212267c51189031d3e26bc11683710d8e3ebc10a8a01087a0b7c4fa809703ea279a10aca55064655644fa94f70a5218520fac5f514aa0c941e690750ebe14ac508814181f6281a084c9cb14aa042443b83250c26288c0a089af0d8e55cc4fa83c313ce0f340fa80b51b6617d474f888123de08b4294882905be28020fac6c70e763e7c414856e828329540848877064a288c4818da1016904263098a2314aa0e1c4e583230a5a177c74f896f016903a607d88cf02f502ae5728a3901122a1a049c04d012604dc3d789592069024e09b82770c5e189c3d7827900fe0134099810d0e56461c813945701020904138825f0e760fbc1f4851d026a113c13488690e9e0fa409a83ef0a3a113c13488690e560b3c79d874d082240441cd88df00ea03a2040c62717fd01fe31a81370e5618bc9a6407d980204dc04f946a80f70424055809302120204055807b049a01f411686050c1e09a42d0894e80fb0424490872900fa01fc77e893306d622fa03dc92101564244496822d0482245403d807f057244bc8d4408182120204055809380ee25da040c1f51186226c42a87f50fba1ecc055807d00f624844968141122a4abc040811f235226041168605029603042f78269077e253c2d083a923c2257c0498904828302ac03e807b23524abc116811f0182050472f890523c2253a040c0ab010201ec03f86a9057217e411685ff12f907d649988c3100e23fc04c80aa825b04dc395952e82131d6c05540cd897e4842055c0cd121204244c2898903ea24640558953124e01f403d807f23c21edc3f0889f1cf60ada055c0cd121207d448c8109130a04b44bd8729015601f4040807b00fe4bac49389372afa202c3f08845113e23dc15c8eed0d5107d6096897b0e5202ac80b412d815604244c291cf114207d448c812d04ba254a0fac215124d042649380cd1212042448c807d00f601fc05581f506d624dc47f880b101a1f8442287b9129247844bd895311ee3b3c0a541f5821224643a6807b00fe1cac394892712a625ec09687e312910426066890900f601fc1b885ab0d8e254c096880d03ea24dc14d81090e9a0da464889270326))) (q (ReplayFast.packedGroup 6 0x3cc6a380470f29014e15482b1055a3cac8e98f5a8093139427481f900263ddc26c82a90092014c71982b11e56086c0588f09034e3a040858776816307945db40538d5a0c040d68d4701e61e3c89081e91e123b9c4898e8122d2418a024c2a9225a3d6c15682ab1c663cac02495570d8a0402009c4e909ca07e405880bb0552014c69180130d3e1ad468b87d3055a33e41c28c9c80270ecc0fd8d551a460aa481280132a36327415881a50e2233e2029c4e909ca07e402981130cd202e2089d0432a0e484c2bc851705d102e626c83b301721c942f187668173410c1d981fb0cbe199481287270f4e145c89c82f680a71aac35886b509d213940fc83b303f6019c26c80b90226014c08a41138d621ad407e81e502261b8c7fd92710bc6170208ace1b1c0a3bd40d38a0b230e178ca9640b9876607ec15484bf070a3fec2f1921f2caa0a12029c69f0176136405c8e3f00a612ec71391bb0ee6044c70081150bc637e208ace111c0a244c50590d7230e388c0cf817c822703f40f2811506f60d2a029ce111c7e38141548ffb0bc625540298e270f7a46ec0d0877314161e940c081170b8102e605880bb055a3d9405c8ffb0bc606944aa805388b65792006c1f7000a139427682a91f7e355c02981131f02003472082ad03263d9c78786af1cf1003600694430f99064e27684e91f6e136415482ad034e0ac47b38e891e6a042c10f821b1b7d044e02984ed000a355c26c811282af0e741cc943b0bd649fa089d18b0d8a49fc067c39d0bd5014e276800503ee13947df82a90026014c7b38e41055e0ab479a82711f01014e2768d5709b202c427684e909ca3efc0678fb72a360aa400983b3204a410c93895072426170425484bd0af206e428b811303d239044ea8015130e00bc1b08052819f0aa40678d570325033e38e873f24561d9c01480270542033c0ab4193855223741a784a703261c842a088ab0cdd064e15488dd069e4a140c989d4869f0ecc1dd867683270aa49bb951b0026129c2508767032647c42548361005600b47db805386c639047d28f811f920ac48dd8f350eea461c3c0808d15de014a0fbc4ed1d92139476084e91d72001403382a9076607ec0fb9507049e0d3c756424f81fe0b7c8d941f7800a0ecc0fd80b1017a1364154863b0cca19a41d480311d8e3a840fb83c300de1dcc8408fb3049e0c0475443c3885a113427a84bb1d61093e7d9824f2a823aa20fbccd10afe4014216806f0ee642047d981f71d510ea633282a91c9655446f783a91d5a0ab41588ea90e223a6a1d4c0ff177d07de18083a883434584923400589be3b0c27284e909be13b47e28fb91f5a35341d983c30aee15e40028e83034210b4909919b022a178c36e8f0a800b3534154810b0f0e3cbc83e85e3018623ac7b082af1c6e4fac002855e8343137c6a684e51f7213b47e281a11e16045439385e30815068601884df016202ec05e8169271207dc3b9819f0342204477487d7235e0d241be8f8a878713a426f8fad09ca3ee42768fc52a0e199432f8d4d0f110ea635a956e843f0ecc92387772432086c10f8e2f20490d3e1a78ea9055a0aac6f78e9b070b0124066434ba4e22684a8341a782d2069a0c0c5b10bc6431c6fc8e23069606020d2c0831c0a0ab47a9921923761dcc3d281a51416042c92341a58b624c042f18ed68173020c70282ad005e12a425d80b91ea646ec3ba8781011a067c79c91871dae0694505434f8d6a1c4446e828483f30aa47d58f7303f238b415882ad1e521c447ac41f98552033400980490d6a3ca41558f58822b045457741a781b6069c0ea81f900d508ce7cb876a83bb0c5414a81dd0a8e0bca117d5c5154108566218a7d170e528461841f5a72a2c6447041cf8d1a238a0e3c75b1c75050634280c0815f1d5c05785ec82232fb461340f1981230f458693f1168d02a61b980cf070a06142b581c5038e41249369114812f03ec625407d8332065c00c855280a73c3c74481a71c81007e7b78097003e01f4a2180fb0b4a04444d7857100a622e409b854304a2031406380a901e2128c00d8e6b1cba0a841558e6280a7510c03e81110ae2025c07d85a5140e279c4cf8a21003e073c51180530e1617e405a86951076140425a883f209e3f7c0ba81790f3221da029ca23022226bc04b807d01f616945039443133e279c5108053077e45c441f889925364b4c026861080a7073c511944300fa04442b8809701f6169450389e714aa4654500852f00a647fc41d8501096a210ca0589ca80a7073c07d807d012e014ca218141022215c42d2956b1c65073e04b807d288603ec0a081110ae216944f3801f1442285c2ef85f723d2380cab590e48223025c03e80fb0b4a281c4f39443133e28840888585142e17dc51181cf0d6628042978c29016a1b4c4a5848b271a21da0e7c83b11120f2458a92d50c3505062528029004e007429e894c822304442c28a16822303ec50389f50a56510c45c807d13ce267c52a83af10ba1ff4a7b89ca81cf23c465940a78c2e194a03ec07b003e025c5108a5511de01f405389af0222285c0a080e682230b4403e40e794aa025c00f807d014e26bc51085df288a0ce443b86110ff21fcc19287e1100a0ad46f3834e814f0c646e3407d803e176404b8a2114aa267c03e80a710ee0dac6bb8a1702220aa436686511802) (q (ReplayFast.packedGroup 6 0x5642f18019014237b20fcc06b0e7a071c39d8fbb02f61c6c3618341043e07e4126873083c301ac38d81c70d860d041cf821f05261cf438f871d0126030c0cc815b265a57ac0bd811d03f20782149c06b0212071a074c0e90e89093613c88a50e1908fe80990291dfe09e47a3421f8eba01ac16880c1045a071c361892f01263e1c9ca873d0eb6560457691a90ff61ff442d88cb182a142c12641c781261cf439d859900ea1cb43a288c10eba1d6c9c98f1f2b02071c42395d5186901ae03588e8837f0dcc5e7952c81ff0e2c3e3406ba88601aa057c209015e1b92035c06b012606fc47480ff285a01dc3ad80990ed629cc5be8ef7142a2ae499e8bdc81ff024c0df806b00ee23a407f842d002616aca16821f0b722fb210fc33d043e19e42928a2f160e22f423e40ff91d208fc035829301fe36f42f44293a85a06fa11fc1bf185223a207fc075047d01ae0e480ff070e0c5c035836b070e024c07f879900fa065c01287a3054103fe0358093116202442ea827101fe065c9bd42458d324efa035c36b070e2ccc0df8de1012209149b4827704f201ac2018476848b0e1c842836b166601ac9b4423f8b32087a11ec319073d087e04881e5845a08f20dfc1e500ee06fc0118093001e1d6c3b58a731876026410f8b7d047e309439e8a570516301a11fc00f06a2285210fc099271630942ca824d11861fd49588a1483cb06fc0078077121e3fd415341bf8392024c03b92e90dc201d40df873b03ca3fcc6fd875b14e630ec5be8c5b1db22ae20dfd2e903921b8403b807506e223a41db873b00463e6c10f839f174e246c048822d047e08e411e89f9037e107c159423d849a230c3ad87f502a1087e18e8bbe83cb01dc70581e504f202420f2cf4f0d39073e2f683b70e7614645df41bf93da47ec4fc41b99efe129a02ecbf500b9054e1f184d08127024c03b80fb1c1505460e7809881d3230c6c28855108e3e1c56e9392812706e4394821f1fda18bc816809301d218ac07d82d10d8624943018f05002a184c121823b0662054c0f281bf0a3a054438641e581f608f413b81e4847b410c306421f81f6024c10f809301d206e411680fb27263e1c19c8ee325c61ff41df88cb205a1d1210fc75d2726086e4ca8f8682471ccc09141b981f6024c394909101824d1c16886c901d204dc975821b07ca087c71882fd1d0e2704152898b1eca0a240dc421f81821ca483683990e52024c06082d10d9241b4074847f025612dc1cd81f9826e0a0c13681f884371ca406086c90c6e1c6c0fdc12b0ea907e67ba835a8127183c90492190c5e24bc04940f781ee09320c0c87d030107de60880b50bf22f2c608929b17f107d62fc848a83d314f41de41e5885a3ef46e08fa308f24ce49088e3e83731d742a440df95e60aa47c38b2f0646304c06f86c1061a02d44818c0920b240341b440df95e63e1c597832321de1b448c4837701f62fe49c58b69055230446ae94690526202c2fc889f016a3f9406f8ed1179506b63948dde83531c5439494a680f701ec340408580f6021202cc07b00b101a603d8068834f01ec87841a580f646820c9c07b0ec5060603d879082fb01ec854415780f61da20a0cbe715420a245b241178a921d746c94115900a413c0bc882723a902e62d193e88027004c05c8c4481ff55e499540f78eba230c3fa81f481732bfc13480b9070e0dac03b8b39187635dc060822d01ee462460b80bd14ce46a43fd87fd10b6232c56e8bf7048a166412640bd86d60e1c2ed40b980ee30ec3ae8c35017a02e207bc75d186902f605e85b9182d02f65b88aff045a43343fe88cb0ff6216c05e824d048a40b472a8bf6817b159c2cc40b98e5215540a080c10e461c6c36f93f90ea1004e3ad801280d71c7c51387a30e760e1c164401380d6004c5d580bd16e637549c58b3b064602e205ec013175637541928d99017302e405e8bf8817302e4621843d047a306461e8c29288602d433d8735003e1cbc3fc82990fe502e66ea94cd187a16ac5fc8b3b064602e418680bc817316ac5fc8bd5079a2cec00f940f282e1fe460c88870d8221c2035c013128601ac05c838706d61d6c07f8115047603dc9c24115803e2cec74b8bf92716505c60c40ff8eb62ac459d869b14d203fc71883810f322f540ba80890227411c00f40ff94d22ac41b5838704864e14934864d04a235dc82940f787da1f5478a40b980d61d6c5b9832501723a5c5fc875f186e366405ecc192466007a05cc69b017608b45b990cd0ff21f8444f80b8817708ec34d86c30c021f548098d7b072d02e63af8c37045a2ac45b98c4328ce0a2415a82d705720c2437f8703016a020c6b389f080d701ac3ad8c3c80d701dc59d8323156208c48fa8e9f0ff21fcc05a889f100a1cec34c806b18861adc9b48b7280d71cec37088152ada1d4c20a83870351004e3ad8b00801b003415782b11a25003667682ad19dd001627284e909b200140fb800d00260aa41ce8399072609c42f1806b0e32351c67c83650bd60f7c3e68d17055e3272035c0ff177e0e740ab85e31f563c247738579122653f474040538e920e7a024d3ed026d004e27282a90026351c7bb804900a638cc07980b922723a047c4806b1e1202c47ad82ab1e56555c8a1912280d7139405d80bd122601ac70f8ee70ee6067c40880f7235d02e615480531c66) (ReplayFast.packedGroup 6 0x5440608c3082a317e440d889f264a4b4c16b8287144e15f2091c323017a03ec39e92810e7602d43968d77024630c42fc881b113e0b5c1b58b6e828f004c6218683080e1512091c0c1023b02f407d873b0e7a1cb40918147008602d49408bf915e62fcc5978c130646047460885f90da622d4ae2888f1796018404d8b9e823b048c38986c31fda048c0218af3165e02f407d8bf90e7a4a0452f810916d204543f9811c828f010c0918119828e0dc4782873d0e360464ab28f210d364c34431878b003e04dc3044123817a03ec39d873d0e5a010c05a928115e62fcc5978c090bea0c8c45a88b310362004439889f02a2048c6088af306462fe41b88263003e2f2c0fb88b71be63f7a0a8c73b008602d405e80fb17f22cbc39e8bf315e630242fa95d30fe647d455441238e26512a08ed2b1003d02f602180bc81df1b249d340bd9f8e02f439e8c2101de3e1a07bc059265502f67c380bd01df03049cb40e98386052a060d417003d02f639e9056816f1b4cae240a18bea17e462e40999b8a40c202cd36900b2082402180fb00d60e1c9c5820b003e55e41b5871d0e3e289c1678281032e009400c80270146129404c88b904a2028405b8f21210a0ffc2588ae516522f44a0b8bca8143010c8069377015606f42c694170e122ca40448a42813303ec1da405980b2130404c4059a716010c00f9579070e0dac03581910eae4da43f2937b039217f4368871d176e02d47048099002a16fc0d982a906324a042c2901b085a004c02c815d03be415c2e4840d11a64e5a02cce4b1cde39c47418e8505ca016204cc3870eae0dac3f28301039201ac80a86ee80d701ac39d86e1095501ae0358395013207fc050406b81320e5403582030143300c3ab4093966e30cc55787ad184d01ae04c8ae70086007c1cd839d072a07bc10690152af2078c3ab8bbf0e3a4e5c04986c7164238242e3806b017a298c5b78793183101ae2a48a6f00d6525461b409995ce17f4021801f041603f404c8afb0b764e545688ae50b26140c36b409981de08141058ae70086007c05a81ef01263c843638f69045a026405e8a631866309c090848c81333154035848d1895024e00f80990126028205ecfc107ae2362050cb2917b20f5c529409381261d7c81b83d716a502667aa8c32812701ac5a08a6f156e4abc04484fe80d715749ca404380d61614021407f9aee3b448c483911d4501ee27b81b88087010c035807b0e521b240fd407b808601ac3948093018201fc03d86c30c02404c1dc8f7f043a0bc477f407b80fe01ec04c8a570b3201ac03a81e50181026603d8d9900d601fc050838b00f6030411680930486026479886528143010c3aa40998e82048c04c407b80d603a405080c1048608ec05e807f00861ca4049895900f61c9c08e833107d2515c2b1407b8182189c03a822d01ee4e4c2cc92010eba1d6c78f85d7023e01ec6c7411d80d6030403f80e900ea08b407b85a70e1903a6049806b018201fc81480430e5203a2050c07f00d6028406040bd812601ac060807f2052010c39480bd01d31b0c30090131efe3bfa05ec04300fe01ac060823b048602f4050c22d014102f6394892f12b218bc312856328ae5162050c07520fe03da03fd3690087010c03f40998eb602642cc80750d0e28d443c4043808601ac07480c101421cec049837320b202f47788c1d1e624b0203fc04300d603a4060822d0e7a1cb438d8093236a054401381ed023a3c740cd807f049614241ac8159202609e4907415980ea1d6c04c8a3514890546021806b01d2030439d873d012604740a88eff183a06640ad859900ea03041168687023e520c755415180d603a481480c0823b0dac1c3938480ff04dc021806b01d20304116873b0e7a1cb4361862b00ea30742cc815b0e8a230c3fa807f04ee21fa03fca551eea0ce2021c06b01d20304050873b0e7a1cb438f80930412082c0a8874b0d8618ac31780750b321d14461811d008609dc8a740438e3a010c0ac807f0ac5056639e81371e82063c743411d8fea03041168029004e160c08e415181421cf4101815b0416082403580e901821cec38d871f0e3a024c121815900f2054401381ed032e3c7447282cf038e0304116862d084a579480980750d0e27ac17d8fb482a301ac07480c1048608ec050873d0406056c104822d01260784aac836b0722054408f84051bea1d020f0c15900d603a406082430e360fe40e3c2790c61056603580e90182090c11d80a10e7a080c0ad82090e361ca404993a50c9a0f6c09b92eb02a30664a41802a81d301ac6bb839b01d104763ad815081d317ac050c73d0e3601ac3948093038e1b0c10f829301420e241c5874f03320b0ca659263053e030434283f3029600947698b930986533c6f640a1852601ac0e386c30e36024c0ac806b038e1b0c38d80a10f7a034613c863681431c6c0e3806b0e7a1b0c9d3829304a6087c396871f0e3a024c1f78ed30142030c0cc815b01d1028639e806b0e36071c36193a707de3b4c050829304a6087c396871f0e3a03443ab86e91bb24484074c137023a3aac84880e881a3034410c40a18526071c38d806b03c2028414182770e61078603586c30126056611f80c0814301ac38d81c70d864e9c0f080a1210a148a050c06b0e7a071c38e932d02f61c6c3618341073e57ac0f0821f03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x8c394872b0e8e353c642842f1a6a0fdc30382fd008a134a091c59d20c9047654c81198eb6007a024c7290e560e7413e8113009204dc19e8ca718d605bc65d4049873a09f40898049023a31bc08c922b0245046613e811d073a31bc08980492a960464091cc6d02ca320208ec39d0226012408e81230232330c0b38ce682471d2465381c502be48ac661411d873a044c024874902c605a408e81c52456328a08ec39d022605bc0b1804919a204663a4872b24560f3a089c043003d042611895848093012418f8713205d03be2a78ca8809309fc02440dd84623de2024c3090e521cac3a38043016a0124275831902ba276407783390ff2221c3f082bb0106037433d865b077e393426b824f21dd037607787290092010c18c89d9063e0e4c1328271168e037467540ef8e52012427580430632276418f823107260e7413280ef0ab2037466d40ef8e520124275804306322764118815d003e0c7c05a826504fa156439b8323255e1fcc3ff80dd18e6058c1a340dd8e5213ac0ae92af0ff2227c62f80b50e3203bc5bf8a25050e4c9406e40ef816a18f4320872909d61e1406ec2df18b9012602187290e921cac3a38393073a34b4674831901ba099413e85591a1e321400f833f02d2334c12c810b0bc6012206ec27119f903466398c7b0c96321a011c70d15c203745278023173e03440308bab05164da45b140238046034408c860102122d8c1348ae101ba293c5d5817901de47e411690cd0fe61fec3af81150f722ecc2978d890f3503be06e8a4f01de2a745c8808902122d8c5d5817915c2044c592411995c204245b1832501de2a7406e8a4f04d224f45e28119172203445d5808513b6047c8fd879a8233005c6ee811f016a17e4369878482130dac07782690ebe008c1c38bb31ec6462407d955917221e6c5d586c30a5e2f140e48799016a05d436981f481df161401140dd84d2510cac940b3816617842c880b481a303ec47340c181ba0ac418540bd84ee0a0c31940bb865a0a7204dd39522de152204cc5a11f0d018604d80bb0132047439d873d016a01842758ae515f62c342fa864f0b1a007a030c119013202ec030905901560da205dc09900c2047405e80fb0e7a026c940873b016a02ec58685f50e7a2bec56887130e5a1b147f688b114722b5c00f83270a9502ee07d8b010e7a2bec5689059116228e456b8493064e121c42b92c9003d026e2e180998086018405e80fb0132026c05d814b23b640449d68109023219c205dc0bd01f6018404c82410182042405d40c184f202f404c809b048208b407d80610d861cf4940873b016a047438d87130f7a483c1df901325fe231c48b80c1024e000c28882f901121712060ca6314fe294c27c8831149d026e04c871b01de02f404c80610e7a03ec940811d003e1424092809b02960efc2ab885d0ffa503c86888b11639026e116813f077e070a04cc0990e7602d408e873d01a2008c7fe800f080e030447883f720663e5442c92670852221c7d48f3d266e191404d40c181321cec05a80d10046003c7fe8061023a1cf436286750181034605e80fb085a004c04c873d25021cec05a8061023a1cb4389801f024a3a642c6885301a203c45a38b53044a2ca2078c85f0ffe0c8cae98145068e191c2b940d1a6521b1497594171639026639e80bd01f64a0439d80b5023a1cb459b8c27064617d43b687f3281e007a030c11d017a03ec39d873d0e3e010c05a928100c2028404c80d1024630cc33d8c2681a3047405e80fb0086018404c873b016a028439e92810e5a007c092814704c6034474c858d10b2214c078888723de15649114147824a02840a38e9910a647bca488b47057a2ca20a3cc31184e0af45e841238086007c74c932910b2214c44f91ef29222d4c58e88212649034659b8c31184e4ecc55740c18b124f8a04dcb470b16309a04cc5bb00860474030873d15f61cec05a80bd01f62c0456880a125021cb460e801f0b1a026445a876d1002214c45b8e5306ee02bc51c409980860184586811d017a03ec580873d15f61cec05a866b0da619ec04d801f0b1a02641e883c515a2051460e815b04c6248c38f832b064e0ca40ab8ad7102651141c38a2714720cf409b8fd11282391c72285cd05de0df204dc9f7044e2b92030c0bd023a03ec39d873d0e5a1c6c05a928100c2319c2dd8b53186631142fc832323de1fcc429809b17d212049e582690d36559456291a9279a4eea04dc0bd0e7a30cc2dd811d0e7602d45a983230e361b242c2809b04d20fec1df80d12b9101860608123028e01841318a8680c302f439e80fb25021cec05a80610b0a2a3a030c5f90e5a0c8c45a881b111e227c969847b0dbe161455780611539051e2c28ac28247048c06081191585048e05e80fb01821cf4940873b016a1cb40918119150d048e36985f901f6048c191881b113e4c949698287282217841178146824703ec59d81231651030605e80fb0e7a4a0439d80b50e5a1c7c0608ad116021f0433585f902a22b94240848b06ba05d41678ad682a317e407d8d7705a20dac51c8493107a2b5a060c0bd01f61cf4940873b016a1cb4060949116761b4c0918b291aee1cec05a85f905a20dac52184131639048e36985f9254e120444e88a110d621cc19293bd1639030605e80fb0e7a4a0439d80b5023a1cb438f83230246) (q (ReplayFast.packedGroup 6 0x346638861918f10036024800d192632341558c90819b0c1427980110072012439487150e921d1c377869f00863f4412d82d50d7e006c4ec80cd001a324c06c8c8c814709540dc406d802219e401c8049050900460088713291500460368011085a071c01c80a31aaa33e423384611a66066c01980491a4653143b988231a7a0e8c85e80e300ae1c4c38b82e303a6064c0818d530af613a4b2b817d22ea052466840a380da004421681c70072028c06880ef08ce00f40c1813b01fa059c02488232102061c6758fb319d904ee216816f0ee6208c840813b085a01240c3c1871a3a340468d83a30389061eada81d51a0a1f2c6864183807200440e3806d0146034413680ee82df01240f394c519b903f607e899a82cf1dcc21694c500e104ee6798cf10f9633ea077c42d0092349c67e84751a82038c019806f0ee61dd4411879721021e04a8f95b51a92343ca8d80ef02750346051806d002210b40e380390092118422d8d2719fa00f4071806f0ee61dd43cb90810f0256d468780ef1a320a4434f881701a2356c3508d4881df0c0c67e80491a4e1d243a3822101de03f40798ce905ba327c91491290346335a077d18d13361d946ac8cd30df2296c66b40d18092118469387b114b212a401b8c9e814701b4008842d038e00e402487490e8e18ec068846108b656a4693803d01c601bc3ba881d01de541c2158d49003a0e840b382590aa20f4c25484af193e03cc05192111bca260c16a41678e563e12077c011085a00e4068845b007a01b423080491a4e038c03787750f8a1dcc3cb90c30c76071c2b387490e8e153c12c8cfd0092349c1bb82851fa20d5c86b8d19041e334c15582e1051e059c0eb86550469034638987170af60d7c395817a80db00440e387130e2e3214640846118f601b40218c830af615a46eb835f18de1774610406d990a0044230806d04da034204ccc7b19021c5438987470e2e13bc279850f18fa1ae4641857b0b7e16642b4941080db00446428699009f010c05a4011838e00e40248729004605bc34e863b009e31dc6408c7100da31e42188c7b09e2195c32e8c8718e656d404c8dfd0f9231a441c80f31372147c63e84a9002231d44cd85ea80db31c4640804918ee008c39487490e561d1c1fb84c905ba065c634404f8e5200e40b7869d0c76008c0c784f1030633e42258cf100da06f42b3804f01dd060e394803902de012434e863b031e197432b84f1038e06640c3806d037a28cc2b3804f0a9e060c65741878046071c394803902de1a7431d818f0cae19740cc844b09e2026439581871a0a56d484087732cee010c4c885a30b2e2fca0ccc4f100ae01246918d571a16038c17385371bfa1f248608c9d107203cc4dc8a330a3e351c69984a90022139c68b817d039a260a0c7c16f00460124394872b031e06640d9416f990a33f46aa816f033107560248d1d2b6a341a038c42d009201bc0f3807100c633740b68065195d0716108930e8367348c69e84351a660fdc2648c9d1bfa066e1368d0a8333008c02487290e921cac3a3844b087e34bc68e83f709920b7464b819785620a320c7cc7119e610fc67c4187809231dc2258d1a830732ac6fe8002813301243a485230a3a362c07980991a46342c6fe8c9c8133008c39580990b3505be27887490e8e008c0cb806d037a159c027854f04b104ee68c869f0521047602480e300c6347413a85690a9e32ba07cc0f9006d036663482911921018e02480e301b2324a01ec18f18f200f463840398e261d5401c827904be1c4c38a8051037a19cc02180b502d61ca40b781c30e8e040435f829b052e018c64282c5193e00bc68780491a4e0b8c0718d411a92138c6eb8d5919d207540d981a680c70b1427980b500a2070c0de83bf0e521c4c395871709d61f440e38dd706be16fc2bd928100c607ac08e908a80c71ca400780b500a206f43a4872b13062cc496080632be204ec42588c8823b2e2c08e8d79119105be01c825f0e2609e438a8051037a19cc02180b502d613cc18386ee82d7350cafa411d8e52061a01cc11d0072066433c847482c3190c05a415f996a190c6554039807204740cc80490e521cac6408d231a66038c8dd877b0fde057c65d825f0342342c15482e30615057e394872b02ba0cf420d816119a2057c08941618e92060a01cc11d0cf2066423a81c502de31e401c8c6b0a9e05840b5856718da17f46374039809231dc394872b04be491c0d0813718e6042c154819f05c631b40b28c6f037631a401c8e3882df071421680490e521cac0b3816f04be491c0d0810b0552332466382e3033505be0e2816f02da1c4c71a8ca6838f1c4c3aa41c58e521cac18a801f083601dc5f6419b83361fac85e882d2376059c665419b81c60c2a08ec199085a012439487490e561d1c0cd84612b523214693803501c6047412c825f1a1e0b8ca62877b0fde0b1c0d0411d8332066c2308d550a9e159c642816d0e5604720cdc19904f211d20ccc2790046066c0cc8c8483370714011844d0335071613c802318f2065c69941c38e521cac1d684bb07fd06f6394872b08b6441a0dcc7131d9506ce21f8d548337112464041998322065e22a844b1a690646699844d1aa9063e01a803319e105660ac82bf18f50566219844118f1055e69d843f1a990546226844518fd051e2218c80827f) (ReplayFast.packedGroup 6 0x348463b865d1a3a10ec34c80228013097c01c8049001231dc0088d2108a618ec677881f0ef6225403b40398092002400886fd1a41007635a88dc801318ec008801d00121bd43808d510cd2004433c8d3b0882008c239804913ba1ca43a4874704be00f4019919d23821dd46a2878109ee0eb4ad18c9b05ba00dc89484a9033e4bcc04893608013007431d8011007210b402582e704be01dc02489dd0c76224444b88230efa01bc8ce8009007a33fc456866919e5012e31d801d002200e4216804913ba01dc44990f6807b097c67b40398e521cac01181510882114c69d8d31220e19a41fb8a3300a235442548c9b007233da00ec0110e521cac63f8701003a008c0a8843918f231ec1fb8a33220e19a42548c6900a2321c638803985ce236a00ec01118fe1c04640867900221cac9e28a9880230124394872b0072004433c80d9009611d400e8c7719020344142803d0cb2106c64386f516d6317a01ec0390092004433c80d90096007463b80d1050a10b4394804318be1bd40668c86803b004433c80d9009611d401c803d00921ca439580631a4633bc68d861900e21dec44a8285013200744c881dc803b0124677861909e210b439487490e561d1ca83842b0246347c00e85150a364ce46498fd105aa029204cc67908ea10b4394872b0c76106c0584063802219e401c8049050a018c06c842d0072012c01e80e3002201bc3bd88950cf211d4394872b013218ec32c841b01461bd467f8d370c3202c65f68690814718ec21680778d2601dc347409981b210b401c804b007a038c008806f0ef61fbcb2e8011008619e406c804b08ea00e404c8fd10e52317c02487150e921cac3a382d5158a4fec0068cf119fe393440b84bf0d7d026637f801080db19ec442406381b210b401c804b007a038c008806f0ef622543f7867908ea33e4699861900c6351c036809901461bd46ab88171c121a7c1488d1681470b047e88d16813310b431d86590d1e1bd46ab4063807233e4008804b1a66186406c842d007a038c0378775103a19e423a84f126720e9464e83d501e612a4290871306bd012e06c842d002200e422d806d0146012c640809900c6351a04cc0491a4633e439487490e561d1c1d695a30976546c0738c4905ba3274048c0910275018e06c842d009632040248d23007233e401994c50ee6208c22d8d3d00da00441d3879d019218ec0668d568097036422d80490132012c06a90c500c603bc0708cdd023a3492031c0490e921d1c01c80631ac60b54008867901b2116c076819f01e61ca439580d5224e4314025809900da028c21687150e2603f401994c501f21de43e181031a7e3334a698ce1224202c4289866d03b9040e395944e81fb116c051872b19e603e4018944f1951018e06a90c50096026401c801101b2116c03680a300c603bc07e8cf3191a00bc07c40fd8e8e01243a482dd0e521cac89390c5014610b401994c50eea1e0407c8c97056244a40cf95ad0122131465a40f981fa1e72077c039002201b405180491a3a33bc01980fd2381035602580990072004406c845b00da028c21680490e521cac25485150a1e132403180d51a3a33bc01982db2382159c576867b0245035603180d519e6323401782db0ad233ea06ac033298a1dcc3ba88190f0200dc64b879d09c60e9c31d863f091242fc650404b8132036421680390092012c25484bb099233d468f80f91931012e04c80390022036422d806d014610b433c80490e521cac07780f301da568c025819f1a7233d468f83ff006653141d087730ef2208c3e180c91a9613cc29080d50bb2081c0e68e1919c503be394872b224e026401c801101b2116c03680a3085a01243a4874705ba03bcad680910206546c0a48cef192632bc80680ab021213120a4c837007202443a380490e920b743958251002200e4048806d01b210b4395900d015604ecaf98ca9224a153c0b6812719b2161c0fe413b8d3e19e439487130e560a4415884c513b24c7c65641038e8e01243a482dd0e5633d468f8c99196e0ac426240ef80c601240cf80e719ea347c64c919d216244a2073c7290e921cac1d681c31892039a04cc0390022036422d806d01461ca43a4872b013231f41d695a30976070c62480ef01cf36945af81ca814719e438a8713060a19b4051409981ce004406c845b013219e408180f301da148410385ea8207039c86280d908b631ec01c8c71009231dc036842d18d203bc0cf91290f06429ca8f80fd8c76096a077cc71009231dc63482b10e8e1d2416e87290e56449cad68091098a31aa073c0d908b631ec1d384e3013200e4638804918ee01b421680110952132463480370f061dfc8538819245e547c2448c870c761a7c18286ee81b30044394800f0072012433c828504ae008c39580d90a3a0fdc2d484f10cd2147c0778091067a04dc07340d98072012400886790e520a1400780230b1e1c4c3a4872b0e8e1c5c07e84f30cd205641aa84c90af6036416e85090c460cf47488f491e4d03f60088729001e008c33c803900921c5438987490e8e19b40818b9901fa168c16e8c8114660642081c6790e2a1d1c2d6807519021ae425d819081fb008c0088679007201243948b991b5a168c67c8c811a460ac40c884c9193903be02487290e2a1d1c07988290e861aec00680751b59036665a844118d5))) (q (ReplayFast.packedGroup 6 0x1243a482dd0e5209646548caf1966000c30c82b11575002600082831aa9001e6ac8d551a8215a42a7400580021ca439595a48003001c008800100420014004870319ca05a408c4009800a001c02480110002277401b8021001209e400e86ff1a9d007639487490e561d1c3808ce904b204dc92381a128d6042c1628cd31a32058c1338d58801300140038011000200dc010870300921d243958ce5197233dc09b8033033e014c20e9527199d0016000803700420024008872b005a34240028cb9026e00d40cf81bb19ee439c64d4005805e00840088009005a342417180490002277401b87290e5600c40ae806f1a9e1dcc3bd82790f4a42043f78cf7003a074c39b833d072a07fc0cf830b018234ac64d87bf067606d46678cd502b6041c0ec8567034a069c0bf854f0bf6120c0028535232500be0088009005a000401b80230e2a1cac31d8245003a00d465c802f02f6353201ac04913ba1ca439581370342067c0dd82a90096326a017c7290e56082419e402d80421c0c003c0470b760124008800113ba00dc01080090e521d24395802d05c60e7c188876b06ee1fac19190bd218246740378007006200d4ad9914d0e6e1fcc3ff834521c633646538cdf1f0a04dc0d0819d2be100b602489dd1a12336c016806f0efa21444688d0c805b1ca4395802d006200d40178033195634146478ceb027204dc0db81a11716449a023c049002200044ee80370042002439483950ed6015c15480511a060b9418887eb217a1f3c0378031008d014639482e306221fac85e90c1233a1f3c0378007006201446548cb10baa0cfc5778ca280af01244ee805706261fac3f390bd21821f3c03780070062011c1718051197232c40348cbc80a31cac09b91350376322c1308c94808f1cac64780471955012e017808b0f9d0006008805b000231ac39581371902413414a400180b6000463c872b1902154401ec043182500060088c7f004200f400087012b5d0006010803d00a2012c6348063001231cc171801118fe03ac01b87290e560c3c3f8885100e208e400084a9095a449c6df8c7c80031d240248747009600dc0088c7f004203ac01e8c6900a2018c0048c7305c60c3c3f487810fe2214403882d929ba023c41584db0002321c63e863b1c1101c6394872b29ea2b14254875d0a19018e39482a9055a091c63a404b807a56bc025801118fe568c63e84db007a00840048c7305c603ac01b87290e561c04a6e830f09521facaf890a7075631ec321951e80b70044010870318fd012ead1803d00a21ca43a382a9020217540088c7f00421cac9238c6b04f232143808075138d00f60088021001231cc171805b18fe03ac01b802300921cac142845d190231ec26e803d0096159c2b688d70bfa31b2025d5a318fa3204011872b0a9e535463590a7289e06dc032817d0216074201ecc81009231c401080110e261d2439587470e2e0b7463482b1134a2a8c2f885671b562b2a01bc021001200440248729085a00dc63f8c73007a31e4031828518e21a7431d8dfd18d228cc0254063885a1ca43958037007a31e40088c7f24f60eac025cc7b086e320201ec011006e051c63f4037802200dc01e95b71a99011e0dd8136807b004401b842d02ae1ca439583f70022002468480210e8e0eac519927b2b9a326c3878cf6806f10b401080090e521cac223843b08a600dc6878d051a0e0fdc51987ed028612a46478ceb1a220b9c37d88da806f00dc13c89b0806f0084228842d0012012439482850d3a33e431d843b08a2111c21695b50f921e0469987290e560fdc25480371a7a28cc64e4021802201246908c7713ba008408940398e5604da010c0210eea1e040248039195e05b4691403980921ca43958f85026e067c01c8c93005e259c0468d1b0952312201cc72b026e01249f581bb021633740b18cc880430124394872b017e346c010919d0f9e01bc6778c93006232bc0d08f85026e027c624402180921144691401d801200440248c7f1a12348467b89dd015a56d2004c009002201240108d21007a00741558fd11a2900760248011001200841368d4f04be1d243a3801d00710086010800904be012c7e882a904da003403180710e521cac18a815d19524234023813919b2042c0b18cc480e30124021872909d608c462f87010de634a4182825b004a0124394872b02ba4fac65740638092349c67e82ab1a31012e136825f0092004401089dd00121d243a38fd105aa00e46938cfd1a3200cc17089b70fd642f403780bf085a2c242128d3480731ca402189d88043097c004826d190a010c394804918ee004463f870118be1d243a38c7127f600767e882d480130024038826d0092004400e8039001218ec3a487471a9e00846ad86691a822c24031825f0095008638a87130da20084336401d807200240088077003a19743348d4f1ab60086010825f19f9008637d82e70e521cac010842d088e34d41fb8a330952236c64f402180661bec2dd82e70e5224e4a6282310efa317c428875d09c10076024801100ee277412b8039001218ec394826d1a9e35049308b0900c6137436883bf29e646fc67e8033298a1dcc3ba88230f8a547c6a495a3003a34640108291080208da03bc00900e309b46424063961211cc011404b85ba33f4ad18033298a352488b90f88073002400880491a4e) (q (ReplayFast.packedGroup 6 0x12c1cf8ba7249e11c2025c271119900d6000871d0052011490d83e31ffe00d40a9807b0ea100d63a5871d008a145c28780350eaa017c3a8404980021d32023c0010db501161f193748083047c16580b50c26486c00383e322ee3f4c01b803908f619fc55b8c550f5a4e5201fcb0d168e312c61383d714e900e62ac8b53168e1234568403781262bea01ac0010e9a50ec26587ab2ab900ce08f821280632bec0908a62805f108c1f18fff013a242a016c5f721a21fe43f0832504620d9ca0040219bee3eea00ec0d30451006e00095da80271a0c01140078086004c000801d187a008400d8bd5000e0f2462286890a020c643af8c370412512c3728999188606fc9728083109900869e38b010042007461e8ab10462004c00d8bd5003a30f41e48b731602311434483c08043001c1b78b01003a30f4558823100362f5400983c9188a1a242809241128e047c0419472803b000400e86cb1fde001a00ec013085a007400d8007278e029c010951d01e60d0a010d04d000d007600d8007002610b41c38059003a17b484c8014803b1474a8e80ae8037006c6228dd5000e0b440008b73000e007462295db1562295c5808325002630f43448903280202d40058c42803b311400080070036576c5588b0117f22dcc009801d05a230f200ec3cb0d12384a00dc0010842001a006c5010045001e009800d003630f40038b3b16020074558868906461eb48fa9401016a1fe43f98c430e76221c40286e126761d4c1e48377070e2f545b9821706350076006801b187a001c344801d06e230045ea83c9003a003400d8c3d0b56007c62191c70e5d0076006801b187a2c0459d832317f2004c1e580b9003d006e003800d0b0a006c5ea801f0e5e1fe444f801d1bba000405a83ef0d922ac49758b7305ae03a4621401d801a007c39787fb10b62c04534812100362f540038bf9253e30643af807f186d006e00680071baa00342c28ab10bb200345348089000e2c0459d832312c2004c280801b17f2295c60c8739003e1cbc0908597028a1fe43f987fb04e621143ff885f0ee207c40f984b9096a22dc1a3817305de10d42ba84e50302174a00dc013001a29a45808b3b0646001c0938f3700233bcc421400d8eb6001a004d2d52bad001e0218c44800706b4001400598aa164c61940018e2e1d1c39587490e2600040038011000a006c236846324c200340028001003611b400384630011006e002801d0022001c38a872b005a04dc00d846f0042412c20c86ed11ae081c0bd40218002006c0038049003a004439480211a5234dc6a88d5b0e02564413b8c5f0c3233fa010c72b00360124008872900420a540ee802e80432644008872b004100b63958011005a159c010402f9a4e1bec6a7402d8002001400e842d0022001c02487490e8e153c6608cb311ea09dc1358283195232ac4de8258803b0004002846b000e117c93080110e261d2439587470e2e0074006c5670b02153c1978cc1196a0964ac8800c803b0004002846b000e117c004d26100221cac4f7826b02d5001600080050f1a001c00087290e2a1c4c00d802d00020014a5280230022001c38a87130e921d1c69a82590862153c6a08567003a531a002c00700021c543898009003600740024009800e008c0088729001249840078d41086e353a008c01b0022001c00087290e2a1c4c3958d55065e32ec135866f02b9004600380010e521c54389801100363554016c00f003b09ac3374011803633440248d23000e355c39487130e2e355437a80111a7a1604930863f016a062c53840118002355422f846304ee010c00e400d8c7e02d2004c00700021c4c0044005800a008c00380490e8e1ca4395800f2426356c6938d4f1a6a133c37d8408801309bc0d44007800209dc006801100021cac004854f0ace001c23180218bd205ea003c00d00420004141800680130024010c00d004219e439487150e2600b4339815c805b09ac0004021801a0044021800108c6117c00e802d00921cac2a88021182633bc3808cf6805b01240218d1b1a621c044e340218e521cac2a886191811007602487291a46008467c400d8022010c00080490e52003400d826b1a4633e46aa801d08c6117c010cd4d1a661c0430c8c5e803b342c6aa87150e2634f4339816080370a0c000400d80020a0c00080490e921cac3a3801d05ba006c09b853f004205ec5518201001a2edc2f4402180021caca8580251f0a010438982b280371d1c0248749003a0b74008804300021ca438a872b04b2006c551826b048a276200ec043003e1ca4395801d004200b40178ca90c323024179858d1b320442017c001007e0044389872b1f0a0194a858025056617ac0bd402d800200443a4872b0e8e0964032832f19d20594669401d8002004438987490e561d1c3c6801d04b20194a85832f11aa235a010c00100221cac6598065065e337c0b28cca803b0004135801100861ca438a87130e561e3422f867303ba02d42f8806502bd006e0248ca9195e0ac400140118022008c021800100921ca43a4872b0e8e09dc98680e505ba22e401c8251195232bc15882831b5a0962008c0230086000403380490e521c543a4872b0e8e03d413b900f00f24c3400d804505060b740088195117200343b7830105421ad40f1878f09aa1b8c5c68fcd001e04fc69740118e8e) (ReplayFast.packedGroup 6 0x17dc9fa8481107e226437886a2801324d4002c01101ce010c03680b1001e00bc845804f0bea0fac23484eb09fa19e41df800905fe027c089815d004a0c8c07c815502561acc18c807101da00140a180ff2a3619f472581b7011e0592004c06d016200bc810804f01a6002409586b301da027c08cc3d702250026004865a81ff08e41428fd105a5039e1f48f6c806b023c2b04011877e004423483e901ce010c093832300da013c33c811302ba03e409585ab0d66510c18c801f01da034c95887f325ce1ffc1168adb006903e603d92b30cb5039e00883e9008601b404f40119ff2013c007801307de037408985d909fa0efc008862f0d861b2c00f951b1ac602e42fc807709024fd441f8899254e4a6c07c863f0daa0a243ec8e2906fe3c92008c0dd0b7613f402080a7064a097402d80b901fe034c00895d680b3033405580e301ce046402c80d081cf044c0668099012e12a4044811901a24dec1c3938b2656178c0738ddb028a37a208cc11300ee025c0bc95151012203440187b90cce06bc0738a570bc9021608c80772731000639d8751010a1bac000417d8dce058c6af411980ae025c9cc8049809203440bc80e30b76012c2c2866b008617dc08c843d01ce252c29786d30d7a1bdc027411981c6032408c852b0d7905ee0ac80068047115c011417388b2008a0b7c5a3004505b62cb802282d7101c01141698d12008a0b3c5b10949001e2e0800682cb171c00341638936001a0b0c49d000d057e0c6800682b31504003401d8d8a0072054c1ff015103ee1f081e880930db403493990092010c071852d003e16ec07d80070902072402784eb0da627cc20080c9077e23ea024c6cb06da01220abc6610085054e11890cd0ff21fcc44f880502a30c9435b414d864a0c8c05240698d9a0122021c04300d1014602180508073010c01c40058086001201bc043006d00c602180308127010c04940df8086037a059c0430165052602190368283010c0a040ab808602aa0a3c0430929050e0218232827f010c353413b8086094209cc04309f104ae0218484824f010c1fe412380863de208ec04327f5046e0218f908233010c4fb411180862fba084c0430761041e0218e4c8207010c6b84101808622a207fc04303b503f60218c1a81f3010c3b040f380864002077c04312e103b60218c3281d7010c5b740e980863082073c04315f503960218b2881c7010c57240e180862f4206ec04317d1036e0218bd881b3010c52940d5808629ba069c04314fd03460218ad6819b010c56840c980862bca060c043165d02fe0218aa88173010c56240b580862ada058c04318a902be0218b64815b010c54b40a780862e22052c0431639028e0218b688143010c547409f80862d4a04ec043148d02660218a86812f010c51c40958086298a048c043148502360218a5e809b4ac409094bc803f007c78f40018002128200fc0430cd6024453e80fb000e007c090804d1d2a2e1a026c043009a1614561801f012229f4335836b0f3235dc5a88175267a2f9a026c043012229f43358069011a08c4561837106323c7c07d804d003e001c5c3812102f252547628654811b010c78f80fb000e024453e804d170e05e43358b51064601a400f81212562411c04690b71dfa52543f980db14ae0de482787ff1862085401a852f0b96569c0a6404d80862d4407d800700d2024453e866b271630c4297801f25621fccad3804c811b010c07d80070cd6024453e808d18210246a218f1e811f14ec003406586e60192042c5bf000d01fe4aa800680fb0f1c0114069810a01a453a837300ca0e0c57a406995d2312c0348d99184d01a60348b7f15d2025c003808f010a00bc0118ae9012e001c297806916fe05e45868325003e04842cb8655066a0ddc3f9875505ee1cb405a80f1168d01a6034807d010901a65748c4b00ae01a403f8a74811f2c34604808d80c20a2a042c07f011a29d203fcbdf003e2c340428abb01122d1c3319047012e001c03f817916fd02161b8801f161a04845ef8c5f12f22d1c19192b10fe6201418c807f16fe1d7c04b800702f202148238353091e317203fcbdf161a0e1c1b58059073e0c2418c8abb011601fc53a408ba56202243fc90470fc205d415b82870115023657494431895022e1c3911480d3022c5a38b0d064608241b985d916fe025c04680ff087a01a46138a170dca1ce40a2837710ce0d12046d04d06e60184024948b291a03fc5aa408b870e0db46f08059047901f65868c5f20ce317c5a3838706d6019407d918918ba1e640038c270a5e072405a8c1d0142502c057889d0b2201f203fcc5f070e4da438f838d015e419a03dc231067101de07d8006800300047bf407580021e7a038c00106e901be000945280d30004166405580020152033c00104550196000913080c7000445d405f800204aa02dc0011fd9015e000934680a7000436c404580024bfa020c00125d500fe000905c806b1ce4283402f808600bc364803507c6157c08d890b0e424bba017d177285a007c01a803f005e01146d080410235011601786c504b900be8bb921b000e011401a942d272e014c366802e80a7007c01f903701ba3de46c98d751e3d0146521873914c5012e000944a806b0f8c2b2854d243601141f8802907c625a42af871d006a07040dd80950eb21c94390892f0996)))) (q (q (ReplayFast.packedGroup 6 0x212402940178026011c00b8049077e4652024c013002e14e401c8043009a0dbc00c8055082e4ec408f80f90092013a00cc0132731005e0098039002a010c1b780170032014407185bb0192018c08f93b1031201ac02c4063844a014e175804e8033004c01c801700a60054021804d06de015405d93b1023e3e1407c8a3100c6013a00bc113002600e400a8043009a046c00c81ff040a0414027801700a64e6409280f88033006402cc05506de4fb202ac013007200540c280f7069a2fd2029c013008604443af810680a34e5475780c8809b510c01c8122809300541b780bb276204bc462802a807f14ac07e80df017d00e60298031863203da012c0e900471d7c0764013809a00fc01c801f2886008c00e80cf0226004c03b80f7009205343fc87f30ff6211444f87ff100a1ee442d805506ee41bc2488051116e009405780ad01d6411c0d8848114ae00c406f8177096a04dca4091b51ca601cc1764055803e1d5c17b86d1009e17e495381410d49013601c803f2886008c00e805900aa0ddc06280c71ea100e648d803f003e510c011801d0026015402680a1013e192402785f900721b4c3c286c900820292026c01d2886008c01f891b00aa01dc00f80cf0226004c95787f90fe61fec44f87b900ce192402785f923de17ac0f7804d20b616d496980a680cf4cac9bd81ef02ea013202ac077003e026406685bb0c92013c60e85f90da63e4c068836b070e4dec3f287572a4a0c04937403f803a510c01f840f12362e9c3ab9061180500fe03585ea80470074067811300aa008c00f9535012e024406980d900264abc3fc87f3113e201403b80f70902027496982890196013a011d53501b2025c009809101a64abc3f987fb10b601dc6d0804f0f5a010c30080230d86025452b80df007e021ca384055803a54d40898055003e025c0098091255e1fcc48d80d300ee1924186804f012a1eb4011804280ab246c04b801d2a6a033c0098067013a0dac6bb80910086034c19180552801019e00990d10ff2227c32480d305ae013a00ed443003a019c02b80d880cf0074089944300e2004c03487f90ff6227c42d807d003e01dc2d58067011901f6a2180d30166010c03b85f709021a8c96986d125d2013a034d2af0121007603880cf002601a4254801d01ee012200ec069095201f40388371019e044c009807f01ee007203fc7fb0f721fcc402808500fe05d432a8ec503550076038801314ae161405280eb003a010a034c07106e2033c00980a30fe61fec40287b900ee01a407b8085015d028e038801321a24abc05580a280fb033c03e81128157378407240a380ae02ba042c4911d8a416a03ec07106e2004c03b806901ee018402487550fe61fec1bb880510b6124405780a30a5651c401f83af077e055a038d4430109019e295803f075e5334021401d80ee14bc19192af0e721fcc3ff95a70eda22dc02785f7003901560b486fd0dfe00bc28a81371cd9014604884910149009601280ac8093434495780a4807f05bc03e855a8063295c9c5813b004b022405740238e6e025c297941701e20234772816c8027510c00985e4803b16cc00f4017819200f43d680c0802717ac104811f00ee040400b8097019a004c00f8023028e00740278c1d0da617e401880252bc20342012c097004600943cc403186420c9c06882cf004b368c2b0401d812e008c00980cd03920344193801c804701dc02b8048803b01dc04b81c901a23e6c00f811f23f6044c018814713b6073c07140139b42012c08f91fb022600c406681450e72025c03b852f009e004c01788b1003a05b40b580d10ae60c9c0bc8861100e21b41a985bd12360a1c23d8bbf0e364612009c04f0096051c08f91fb022600c406681450e72025c03b852f0202038c055806b002615948ff8bcd259a229c0ae8df08027047c8fd816d092e004c0b5800d0ae621844328841106a575c0b983bf0b6e4f7c2b14017823e47ec089803100ee14bc0808121012201440a2802500863b942c2816d028e005c3008da1009e004c07881390fe620bc8d4822d029647e41df80d9001a008a00bc5851e3a3b948fd8077003e005c06c8167090200fc39d81c90eb23d7404e82891d4d00fe0278c1d092e04e40ad8eb4804b044c090811f23f602441918051020201dc0188025100222dc1bb803f028e1eb48fa804f0ff21fcc39d81c912de227c402809d02a2007a01fc07706e20c6402b85ab073e036400f8f9b0bee02dc02740258646047c8fd8113006214bc3fa88b523ea17dc0a385ab003d0046ab283e91b5e03d406380c507ea4c341358277017a38c43a593650546019c008955d26320f72008c3e904ee0fd413595651b5e031471882a300ce1c9409685608013023c4764005800a2fec00484c7000a55641c782f68013001427e8679077e00bc1f583d908b600fc00880b101ba03b400485c9029e0092004c02f000a002422d908b00223d1433c808f0ac2047c038817500aa057c05385bb0caa0ddc02e4055811e158433c8005005e116c1f583d9211601c4086813d14620152038c08f01fe059201fc6790a721cfc2d791fb02162444015803f277d004622d83eb000a292c1df800501ce0fac1ec845b0022158433c807101ff55b4a8d40718cf20594086873b0c1600aa008c0430cf213f40088025aada007a008c02f0bae) (q (ReplayFast.packedGroup 5 0x227445187f7101e434486691d50136047c116817502f20ddc06a8373110600b4018804f0bf2011cae2803f007300440744031a7a636c2016c6d10da601143a94027803e1204010828906920b5c7f2804f0da21cec79f86970eb2410c3788f5e802f0084001801f0086004c9ca80ef016a00ec016400d80e24e52001c04b0042009c1928013016a000c02189030462013c866873b0dc21fcc3a988830ffe0ddc87780e90cce044a001c027002602d406d86c31b42013c006817d00b6245c06a80890006004400b80e90856370c28e810902d638aa001c0b501b60354044821b000500363618601004e004c05a806b00420d2400680e900220b7c1a680df0186035c06a805d00ea0ddc0898dcf024a1afc14387a8801b009c00986c301b60084192852f001a03544978f872466044a006c0b50692022406b81151f0e20fc6e1800c804f004c9ca40218052008400980150291000e03086010d86245c00140218052008407b80130612044c01380db016a4e540458882804f00a408980210026009c9cc85330cc6048a014c013022d003600695d7096a0efc7f5847b0902010c00f912d02963b741614027a7160384071811901c9008600e8031022d005e0478601123e0044014802728fe058407d89b50041005600b8039002901360a9801e805716ec021811d00920132008c43d00a60044015853900aa157c1df91fb023e010c0b485bb023a4b9c00f86c500be462202ac053002200ac6f5800e805747ec08f8011232a0efc52b843d008601549cc907b024500468fd919500b204bc015801080b300448138081232900ae1f08eaa80230bd480180110a72392402c813280230044361892e8023014c52b812f0262018c21e8d8705ea14e42af83e10056004403480670c5224ba034c22317fd019e142943929de4df2008c079050609ac06280110e0e1c7c9be4063887a295c00a4059821e2ffa029c0130a7248b49fb853900a6157a02ac04302464e641188055066e1d7c191888280ab010c08e85bb229a027a029d1fb077e013c021811f0d66048c07c939880a308c49cc404d9d6e007a024c04d0162037406980490171013602690590085013600b80a7064a02e411883330ff21fcc44387ff013e0134310865b0c3e19e402785f30e0a1cec370866f0ea609247b8404d822602c41df8107232a157c09f808e8093027c3318112808b1cec0274017802e1b0c02240478bf23c6c96940178026011c02485330086013400c8231002e004c01c801523521fcc175838701ee02a40278bf50bea024cae986e7210a100c0b184fa8093004c01c88830086013400c8231002a02c48d487f9110e) (ReplayFast.packedGroup 4 0x1d7c0478007006a157c3fc83bf108a001428e81090972020c2e88ec3028a027a002c021000217640898011027e001c3fc8887011e157c1df9399001200d43af832506e60fa4021802b00de050ca7e801f02e24b942f380051d85000e00085d900421fd40018007a732002486840038226004400085d9027d00060008013016100060038585000e007400b8027000203a40088159245a046a000c007001a007444180011f0e505c08940018006008401380170692023c0004027802e000c00f8007001a0084021801d1106036c192804f00da1cdc013827b1f0e023c97a83250e6e09ec7c3834925ca222c3fe80330069009e001801f009e1b4c021806d002e001c0068021003a036c07480f3002205647c381110eaa11942008377110211ec40294c102c9005e001801f000e0034021801d1106036c2fb8017009e01b436982272b8a00e408840178006007c003800d0042010c00e888301b617dc39d8113002e03a40088f87022204945d7401782525712003c003003e00840099395016a0c941448007009e220c17b83770f5251a440488030226049445b80391f0d001e00b80030026007c01080b5272a0c9436985f905ae4a4444e8175272a05ec44180e92816149c00340178006005c009801f004202d49ca8289064a036c1a48481004e))) (q (ReplayFast.packedGroup 3 0x140308117024a43443f98805004a000c09290d10ff6216c950828b01a9000e001817a800b00147c38001000e1b2400281132652010408b400782260014003812500863a6442e87fd00f6002600080570245001e7c380058bd6018471a4003899a1d52000c021000e16ec1928003007a001400085d90b0a044c14a8043024a041c92940078ebe0002002c0010bb24e64000875f000e001400f40078002176402440058002176409180031f0e00840308289022604949bc87a8800700040088023000217649cc8003022600042ec81490ebe0f5c04f4003800217642eb892f0002044c2c980110bb2008400187a1027e) (q (ReplayFast.packedGroup 2 0x2c00981228017001c00f8043255222040148899100a001c00f80050e76054400c40078002000c02b800500220bac00540058026013c0018011000200bc02b813515d614c4213800f0d3a3ed40b580368007006400980610002000c00a811700360b440328123009a010a001c00300c24da2001c1131f0e) (ReplayFast.packedGroup 1 0x600140008ddd039200040018057000e007c01780050e76010c004810302d200640a980b88013010c005801300a20022005c00100ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39145 : (runProg 6 (evenMask 217) (s39145,get4 s39145 0) p39145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h110 h111 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,(R (R Z4874 u76 76) u124 124),Z788,Z788⟩,⟨Z1764,(R Z5771 u120 120),Z1764,Z1764⟩,⟨(R u121 Z2538 121),(R Z6942 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5198 u90 90),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1879,(R Z6014 u108 108),Z1879,Z1879⟩,⟨Z2671,(R Z7159 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,⟨(R u71 Z1171 71),(R (R Z5395 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z6406,Z2042,Z2042⟩,⟨Z2897,Z7468,Z2897,Z2897⟩⟩,⟨⟨Z625,(R Z4711 u120 120),Z625,Z625⟩,⟨(R Z1579 u63 63),(R Z5578 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2239 u108 108),Z6749,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3373,(R Z7729 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4899 u76 76) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5800 u124 124),Z1808,Z1808⟩,⟨(R (R Z2586 u54 54) u58 58),Z7003,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),Z3808,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),(R Z5266 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1920 u69 69),Z6098,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,(R Z7223 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z452,(R (R Z4303 u90 90) u120 120),Z452,Z452⟩,⟨Z1235,(R Z5449 u91 91),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6514,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2961 121),Z7532,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R (R Z4768 u76 76) u90 90),Z653,Z653⟩,⟨Z1659,Z5673,Z1659,Z1659⟩,⟨Z2256,Z6831,Z2256,Z2256⟩,⟨Z3433,(R (R Z7812 u108 108) u111 111),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R (R Z4963 u91 91) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,(R Z5830 u124 124),Z1828,Z1828⟩,⟨Z2620,(R Z7033 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z3858,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5307 u120 120),Z1106,Z1106⟩,⟨Z1956,Z6166,Z1956,Z1956⟩,⟨(R Z2771 u125 125),(R Z7279 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z499,(R Z4543 u120 120),Z499,Z499⟩,⟨Z1361,(R (R Z5492 u91 91) u124 124),Z1361,Z1361⟩,⟨(R u121 Z2121 121),Z6646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3076 64),(R Z7614 u108 108),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z695,(R (R Z4795 u76 76) u90 90),Z695,Z695⟩,⟨Z1714,(R Z5700 u124 124),Z1714,Z1714⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6879 u108 108),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3471,(R (R Z7843 u108 108) u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R Z5026 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1850,(R Z5863 u120 120),Z1850,Z1850⟩,⟨Z2652,(R Z7103 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z3982 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5361 u90 90) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6322,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),Z7377,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z550,(R Z4641 u124 124),Z550,Z550⟩,⟨Z1490,(R Z5529 u120 120),Z1490,Z1490⟩,⟨(R (R Z2185 u108 108) u110 110),Z6719,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),(R Z7678 u108 108),(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4846 u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5744 u120 120),Z1746,Z1746⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z800 96),(R Z4883 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1787,(R Z5777 u124 124),Z1787,Z1787⟩,⟨(R u121 Z2547 121),Z6964,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z3782,Z267,Z267⟩,⟨Z1032,(R Z5215 u91 91),Z1032,Z1032⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨Z2678,(R Z7169 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),(R Z4115 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5403 u90 90),Z1182,Z1182⟩,⟨Z2053,Z6430,Z2053,Z2053⟩,⟨(R u57 Z2941 57),(R Z7475 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,(R (R Z4723 u120 120) u124 124),Z631,Z631⟩,⟨(R u127 (R u96 Z1588 96) 127),(R (R Z5584 u120 120) u124 124),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,⟨Z3384,(R Z7783 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4934 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z5807,Z1816,Z1816⟩,⟨Z2598,Z7016,Z2598,Z2598⟩⟩,⟨⟨(R Z298 u69 69),Z3822,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,(R Z5275 u124 124),Z1076,Z1076⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7234 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z461,(R Z4342 u91 91),Z461,Z461⟩,⟨(R u57 Z1250 57),(R (R Z5462 u91 91) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z6530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7548 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4777 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1680,(R Z5684 u120 120),Z1680,Z1680⟩,⟨Z2260,Z6856,Z2260,Z2260⟩,⟨Z3445,Z7817,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z4992,Z917,Z917⟩,⟨Z1832,(R Z5840 u120 120),Z1832,Z1832⟩,⟨Z2630,Z7046,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z327 71),Z3862,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R (R Z5318 u90 90) u91 91),Z1112,Z1112⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z7289 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z512,Z4563,Z512,Z512⟩,⟨Z1447,(R Z5499 u91 91),Z1447,Z1447⟩,⟨(R u121 Z2128 121),Z6666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7628 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4810 u76 76) u91 91) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1724,(R Z5714 u120 120),Z1724,Z1724⟩,⟨Z2402,Z6887,Z2402,Z2402⟩,⟨Z3500,(R Z7851 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z156,Z3732,Z156,Z156⟩,⟨(R u84 Z1003 84),(R Z5034 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨Z2658,Z7121,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R Z4014 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5375 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6342,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2866 127),(R Z7388 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z557,Z4659,Z557,Z557⟩,⟨(R Z1498 u125 125),(R Z5549 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2194,Z6731,Z2194,Z2194⟩,⟨Z3321,Z7698,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R Z4859 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R Z5750 u120 120) u124 124),Z1752,Z1752⟩,⟨(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128),Z6908,(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2501 u108 108) u110 110) u111 111) u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4887 u76 76) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5784 u124 124),Z1791,Z1791⟩,⟨Z2556,(R Z6978 u108 108),Z2556,Z2556⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨Z1046,Z5230,Z1046,Z1046⟩,⟨Z1900,Z6054,Z1900,Z1900⟩,⟨(R Z2690 u20 20),(R Z7198 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5410 u90 90) u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2058,Z6446,Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7494,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z641,(R Z4741 u76 76),Z641,Z641⟩,⟨(R u96 Z1635 96),(R Z5661 u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2248,Z6762,Z2248,Z2248⟩,⟨Z3390,(R Z7799 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z4946 u90 90),Z882,Z882⟩,⟨Z1820,(R Z5812 u124 124),Z1820,Z1820⟩,⟨Z2607,Z7020,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5290 u124 124),Z1088,Z1088⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨Z2757,(R Z7268 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z484,(R (R Z4363 u91 91) u124 124),Z484,Z484⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5474 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2097 57),Z6610,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R (R Z7561 u108 108) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4784 u76 76) u90 90) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5690 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2295,Z6864,Z2295,Z2295⟩,⟨Z3451,Z7825,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z5009 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R Z5847 u120 120),Z1836,Z1836⟩,⟨Z2642,Z7061,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R (R (R Z5325 u90 90) u91 91) u124 124),Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R Z6218 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2825,Z7313,Z2825,Z2825⟩⟩,⟨⟨Z518,(R Z4582 u124 124),Z518,Z518⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5504 u91 91) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2151,Z6686,Z2151,Z2151⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7641,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4823 u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5723 u124 124),Z1732,Z1732⟩,⟨Z2423,Z6892,Z2423,Z2423⟩,Z3506⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3738,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5042,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1866 u108 108),Z5974,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,(R Z7141 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4042 u76 76) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z5379 u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z6370,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2883 64),Z7427,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4665 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5563 u120 120),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2212,Z6737,Z2212,Z2212⟩,⟨Z3337,Z7713,Z3337,Z3337⟩⟩,⟨⟨Z759,(R Z4864 u76 76),Z759,Z759⟩,⟨Z1756,(R Z5758 u120 120),Z1756,Z1756⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6915,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4894 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5794 u124 124),Z1797,Z1797⟩,⟨Z2576,Z6986,Z2576,Z2576⟩⟩,⟨⟨Z290,Z3801,Z290,Z290⟩,⟨Z1056,Z5248,Z1056,Z1056⟩,⟨Z1908,Z6078,Z1908,Z1908⟩,⟨(R u84 Z2702 84),Z7208,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4247 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5424 u91 91),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2071,Z6486,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z7510,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4746 u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5666,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2252,Z6794,Z2252,Z2252⟩,⟨Z3425,Z7806,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R (R Z4950 u90 90) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1824,Z5823,Z1824,Z1824⟩,⟨Z2612,(R Z7028 u111 111),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z314 7),Z3839,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5300 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6150,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R Z7274 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4478,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5485 u91 91) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6630,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z7605,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z686,(R (R Z4790 u76 76) u90 90),Z686,Z686⟩,⟨(R u65 Z1703 65),(R Z5695 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6869,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,(R Z7833 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5016,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1843,(R Z5855 u124 124),Z1843,Z1843⟩,⟨Z2646,(R Z7078 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z335 7),Z3939,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5353 u90 90),Z1126,Z1126⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨Z2848,Z7341,Z2848,Z2848⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4614 u124 124),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1481,Z5524,Z1481,Z1481⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6702 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7669 u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4840 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z5736 u124 124),Z1740,Z1740⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,Z3522⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3754,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5049 u124 124),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1870 u108 108),Z5998,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2666,Z7153,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z367 71),Z4082,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z5387 u90 90) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z6386 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2887 64),Z7461,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z609,(R Z4685 u124 124),Z609,Z609⟩,⟨Z1565,(R Z5570 u124 124),Z1565,Z1565⟩,⟨Z2235,(R Z6744 u108 108),Z2235,Z2235⟩,⟨Z3355,(R Z7723 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z780,(R Z4870 u76 76),Z780,Z780⟩,⟨Z1760,(R Z5766 u124 124),Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R Z6928 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z794 96),(R Z4878 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1765,(R Z5772 u124 124),Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6953,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3776,Z247,Z247⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5201 u90 90),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1882,(R Z6018 u111 111),Z1882,Z1882⟩,⟨Z2672,(R Z7163 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z387,(R Z4110 u120 120),Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5397 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z6414,Z2044,Z2044⟩,⟨(R u64 Z2898 64),Z7469,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z626,(R Z4714 u124 124),Z626,Z626⟩,⟨(R u96 Z1581 96),(R Z5579 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6750,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5802,Z1813,Z1813⟩,⟨Z2590,(R Z7005 u108 108),Z2590,Z2590⟩⟩,⟨⟨(R Z295 u69 69),Z3809,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),Z5268,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1921 u69 69),Z6102,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7227,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z453,(R (R Z4305 u90 90) u124 124),Z453,Z453⟩,⟨(R u57 Z1239 57),(R (R Z5451 u91 91) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),(R Z6518 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2962 121),(R Z7542 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4772 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5677 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2257,Z6832,Z2257,Z2257⟩,⟨Z3437,(R Z7813 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R (R Z4964 u91 91) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1829,(R Z5833 u124 124),Z1829,Z1829⟩,⟨Z2623,Z7038,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z3859,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R Z5308 u124 124),Z1107,Z1107⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R u126 Z2803 126),(R Z7283 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z500,(R Z4546 u124 124),Z500,Z500⟩,⟨(R Z1363 u28 28),(R Z5494 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),Z6650,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3088 64),Z7616,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4796 u76 76) u90 90) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1718,(R Z5702 u120 120),Z1718,Z1718⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6884,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3472,(R Z7844 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5027 u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1851,(R Z5864 u124 124),Z1851,Z1851⟩,⟨Z2655,Z7112,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3986 u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5370 u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6326,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z7378,Z2863,Z2863⟩⟩,⟨⟨Z551,(R Z4642 u124 124),Z551,Z551⟩,⟨(R Z1495 u125 125),(R Z5530 u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2187 u110 110),Z6723,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3317,Z7680,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4847 u76 76) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,(R Z5745 u124 124),Z1749,Z1749⟩,⟨(R u64 Z2464 64),Z6903,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z804 96),(R Z4884 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1788,(R Z5780 u120 120),Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3783,Z268,Z268⟩,⟨Z1038,(R Z5218 u91 91),Z1038,Z1038⟩,⟨Z1895,Z6034,Z1895,Z1895⟩,⟨Z2680,Z7181,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5405 u90 90) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2055,(R Z6434 u108 108),Z2055,Z2055⟩,⟨(R u57 Z2945 57),(R Z7479 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z4734 u76 76),Z632,Z632⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5654,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,⟨Z3385,(R Z7787 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3649,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,(R Z4935 u124 124),Z859,Z859⟩,⟨Z1817,(R Z5808 u120 120),Z1817,Z1817⟩,⟨Z2599,Z7017,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z302 7),Z3823,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨Z2748,Z7241,Z2748,Z2748⟩⟩,⟨⟨Z462,(R (R Z4358 u91 91) u120 120),Z462,Z462⟩,⟨(R u57 Z1251 57),(R Z5466 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z6582,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7553 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4780 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5685 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2261,Z6858,Z2261,Z2261⟩,⟨Z3446,(R Z7819 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z4997,Z935,Z935⟩,⟨Z1833,(R Z5841 u124 124),Z1833,Z1833⟩,⟨Z2632,(R Z7049 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5320 u90 90) u91 91),Z1114,Z1114⟩,⟨Z1966,Z6202,Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z7294,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z514,Z4567,Z514,Z514⟩,⟨Z1461,(R (R Z5500 u91 91) u120 120),Z1461,Z1461⟩,⟨Z2136,Z6670,Z2136,Z2136⟩,⟨(R u126 Z3208 126),Z7636,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4811 u76 76) u91 91) u124 124),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1726,(R Z5715 u124 124),Z1726,Z1726⟩,⟨Z2412,Z6888,Z2412,Z2412⟩,Z3501⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3733,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5036,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨Z2659,Z7122,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),(R Z4022 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5376 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6350,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2868 127),(R Z7393 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z559,(R Z4661 u120 120),Z559,Z559⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5552,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2196,Z6733,Z2196,Z2196⟩,⟨Z3322,Z7705,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R Z4861 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,Z5754,Z1753,Z1753⟩,⟨(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128),Z6910,(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128),(R (R (R (R Z2503 u108 108) u110 110) u111 111) u128 128)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4889 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,(R (R Z5786 u120 120) u124 124),Z1793,Z1793⟩,⟨Z2560,(R Z6979 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z287,Z3795,Z287,Z287⟩,⟨Z1049,Z5231,Z1049,Z1049⟩,⟨Z1902,Z6058,Z1902,Z1902⟩,⟨(R Z2691 u20 20),Z7200,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5412 u90 90) u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2061,Z6450,Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z7505,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,(R Z4742 u76 76),Z644,Z644⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5663,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2249,Z6764,Z2249,Z2249⟩,⟨Z3413,(R Z7800 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z4947 u90 90),Z883,Z883⟩,⟨Z1821,(R (R Z5814 u120 120) u124 124),Z1821,Z1821⟩,⟨Z2608,(R Z7023 u108 108),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),Z5294,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2758,Z7270,Z2758,Z2758⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4411 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5476 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),(R Z6614 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R Z7562 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,(R (R Z4785 u76 76) u90 90),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5691 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2310,(R Z6865 u108 108),Z2310,Z2310⟩,⟨Z3452,(R (R Z7827 u108 108) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨Z943,(R Z5010 u124 124),Z943,Z943⟩,⟨Z1837,(R Z5848 u124 124),Z1837,Z1837⟩,⟨Z2643,(R Z7064 u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,(R Z5335 u90 90),Z1123,Z1123⟩,⟨(R Z1974 u110 110),Z6226,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2826,Z7325,Z2826,Z2826⟩⟩,⟨⟨Z519,(R Z4583 u124 124),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5506 u91 91) u120 120) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6690 u108 108) u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7663 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4824 u76 76) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5729 u120 120),Z1734,Z1734⟩,⟨(R Z2425 u63 63),Z6893,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3739,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5044 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨Z2663,Z7146,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4043 u76 76) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5380 u90 90) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6374,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7437,Z2884,Z2884⟩⟩,⟨⟨(R Z570 u28 28),(R Z4666 u124 124),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5564 u124 124),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2213,Z6740,Z2213,Z2213⟩,⟨Z3351,(R Z7714 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z769,(R (R Z4865 u76 76) u120 120),Z769,Z769⟩,⟨Z1757,(R Z5759 u124 124),Z1757,Z1757⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3627,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4895 u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5796,Z1799,Z1799⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6988 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3803,Z291,Z291⟩,⟨Z1058,(R Z5255 u120 120),Z1058,Z1058⟩,⟨Z1911,Z6082,Z1911,Z1911⟩,⟨(R u84 Z2708 84),(R Z7211 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4274 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R Z5428 u91 91) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2074,Z6502,Z2074,Z2074⟩,⟨(R u121 Z2955 121),Z7515,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4747 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5667,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2253,(R Z6802 u108 108),Z2253,Z2253⟩,⟨Z3427,Z7807,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z4952 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z5825 u120 120),Z1825,Z1825⟩,⟨Z2613,Z7029,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3840,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5301 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,(R Z6154 u108 108),Z1951,Z1951⟩,⟨(R Z2767 u125 125),(R Z7275 u111 111),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),Z4486,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1352,(R (R Z5486 u91 91) u124 124),Z1352,Z1352⟩,⟨(R u121 Z2115 121),Z6634,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7608 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z689,(R (R Z4792 u76 76) u90 90),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5696 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6874 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R (R Z7837 u108 108) u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u91 91),Z5017,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1845,(R Z5857 u120 120),Z1845,Z1845⟩,⟨Z2647,Z7080,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z336 7),Z3947,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R Z5356 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z6298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u63 63),Z7346,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4615 u124 124),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1484,Z5526,Z1484,Z1484⟩,⟨(R (R Z2162 u46 46) u58 58),Z6710,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7674 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4842 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z5738,Z1741,Z1741⟩,⟨Z2459,(R Z6897 u108 108),Z2459,Z2459⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5051 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨Z2667,(R Z7154 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z368 71),Z4083,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z5388 u90 90) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u111 111),(R Z6390 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2888,Z7463,Z2888,Z2888⟩⟩,⟨⟨Z615,(R Z4687 u124 124),Z615,Z615⟩,⟨(R Z1574 u32 32),Z5572,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6745 u111 111),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3357,Z7725,Z3357,Z3357⟩⟩,⟨⟨(R Z783 u32 32),(R Z4871 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1761,Z5768,Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z6931,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z798 96),(R (R Z4880 u76 76) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1771,Z5774,Z1771,Z1771⟩,⟨(R u121 Z2542 121),(R Z6955 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z262,Z3778,Z262,Z262⟩,⟨(R u84 Z1019 84),(R (R Z5205 u90 90) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1883,Z6022,Z1883,Z1883⟩,⟨Z2674,(R (R Z7167 u108 108) u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),(R Z4111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5400 u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z6418,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z7470 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,(R Z4715 u124 124),Z628,Z628⟩,⟨(R u96 Z1582 96),(R Z5581 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2241 u111 111),Z6752,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3380,(R Z7778 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4921 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5804 u120 120),Z1814,Z1814⟩,⟨Z2593,Z7009,Z2593,Z2593⟩⟩,⟨⟨(R Z296 u69 69),Z3818,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z5270,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1922 u69 69),Z6106,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7231,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z456,(R (R Z4306 u90 90) u124 124),Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R Z5452 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),(R Z6522 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2963 121),Z7546,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4774 u76 76),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5678 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2258,(R Z6835 u108 108),Z2258,Z2258⟩,⟨Z3441,(R Z7814 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z4976 u120 120),Z909,Z909⟩,⟨Z1830,(R (R Z5835 u120 120) u124 124),Z1830,Z1830⟩,⟨Z2626,Z7040,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z3860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5310 u120 120) u124 124),Z1108,Z1108⟩,⟨Z1960,Z6178,Z1960,Z1960⟩,⟨(R u126 Z2806 126),(R Z7284 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z503,(R Z4547 u124 124),Z503,Z503⟩,⟨(R Z1364 u28 28),(R (R Z5496 u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7623 u108 108),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1720,(R Z5703 u124 124),Z1720,Z1720⟩,⟨(R (R Z2346 u110 110) u125 125),Z6885,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3489,(R Z7845 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3721,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5031,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1854,(R (R Z5866 u120 120) u124 124),Z1854,Z1854⟩,⟨Z2656,(R Z7114 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),(R Z4002 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5371 u90 90) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6330,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z7381,Z2864,Z2864⟩⟩,⟨⟨Z553,(R Z4643 u124 124),Z553,Z553⟩,⟨(R Z1496 u125 125),(R Z5540 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6724,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3318,(R Z7683 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4856 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,(R Z5747 u120 120),Z1750,Z1750⟩,⟨Z2472,Z6905,Z2472,Z2472⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u76 76),(R Z4885 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1789,(R Z5781 u124 124),Z1789,Z1789⟩,⟨(R u121 Z2550 121),Z6975,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z269,Z3784,Z269,Z269⟩,⟨Z1041,(R (R Z5219 u91 91) u120 120),Z1041,Z1041⟩,⟨Z1897,Z6046,Z1897,Z1897⟩,⟨Z2683,Z7188,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z4215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5406 u90 90) u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2056,(R Z6438 u111 111),Z2056,Z2056⟩,⟨(R u57 Z2946 57),(R Z7484 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R (R Z4736 u76 76) u91 91),Z635,Z635⟩,⟨(R u127 Z1595 127),Z5655,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2246,(R Z6760 u108 108),Z2246,Z2246⟩,⟨Z3386,(R Z7792 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z864,(R (R Z4937 u90 90) u91 91),Z864,Z864⟩,⟨Z1818,(R Z5809 u124 124),Z1818,Z1818⟩,⟨Z2602,(R Z7018 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z5282 u120 120),Z1079,Z1079⟩,⟨Z1928,Z6122,Z1928,Z1928⟩,⟨Z2749,(R Z7244 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z464,(R (R Z4359 u91 91) u120 120),Z464,Z464⟩,⟨(R u121 Z1279 121),(R (R Z5470 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z6594,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z7554 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4781 u76 76) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2262,(R Z6859 u108 108),Z2262,Z2262⟩,⟨Z3447,(R Z7823 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4999 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R Z5844 u120 120),Z1834,Z1834⟩,⟨Z2634,Z7051,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5322 u90 90) u91 91),Z1118,Z1118⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z7300,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z515,Z4575,Z515,Z515⟩,⟨Z1464,(R (R Z5501 u91 91) u124 124),Z1464,Z1464⟩,⟨Z2138,(R Z6674 u108 108),Z2138,Z2138⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7637,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z705,(R Z4817 u76 76),Z705,Z705⟩,⟨Z1729,Z5717,Z1729,Z1729⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,Z3503⟩⟩,⟨⟨⟨Z163,Z3735,Z163,Z163⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5039 u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1863,Z5962,Z1863,Z1863⟩,⟨Z2660,Z7123,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4038 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5377 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6354,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2869 127),Z7404,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z561,(R Z4662 u120 120),Z561,Z561⟩,⟨(R u126 Z1535 126),(R Z5556 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2198,Z6734,Z2198,Z2198⟩,⟨Z3323,Z7706,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),(R Z4862 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z5755,Z1754,Z1754⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6911,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4891 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5789,Z1794,Z1794⟩,⟨Z2563,Z6980,Z2563,Z2563⟩⟩,⟨⟨Z288,Z3799,Z288,Z288⟩,⟨Z1051,(R Z5232 u120 120),Z1051,Z1051⟩,⟨Z1903,Z6066,Z1903,Z1903⟩,⟨Z2695,Z7203,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),(R Z4243 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),(R (R Z5413 u90 90) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2067,Z6474,Z2067,Z2067⟩,⟨(R u121 Z2951 121),(R Z7508 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4744 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5664,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2250,(R Z6789 u108 108),Z2250,Z2250⟩,⟨Z3417,Z7801,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z4948 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z5820 u120 120),Z1822,Z1822⟩,⟨Z2610,(R Z7024 u111 111),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z310 7),Z3835,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5295 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6142,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2761,Z7272,Z2761,Z2761⟩⟩,⟨⟨(R Z488 u76 76),(R Z4414 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5478 u91 91) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z6622,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),(R Z7563 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,(R (R Z4787 u76 76) u90 90),Z680,Z680⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2313,(R Z6866 u111 111),Z2313,Z2313⟩,⟨Z3454,(R Z7828 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u84 Z944 84),Z5012,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1838,(R (R Z5850 u120 120) u124 124),Z1838,Z1838⟩,⟨Z2644,Z7069,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3890,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1124,(R (R Z5337 u90 90) u120 120),Z1124,Z1124⟩,⟨(R Z1975 u110 110),Z6274,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2838,Z7336,Z2838,Z2838⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4594,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1475,Z5522,Z1475,Z1475⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6694 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7665,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4838 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R Z5730 u124 124),Z1735,Z1735⟩,⟨(R Z2426 u63 63),Z6894,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3519⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3741,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1009 84),(R Z5045 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1868 u108 108),Z5982,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2664,Z7147,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z365 71),Z4055,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5383 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6378,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,(R Z7440 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z599,(R Z4667 u124 124),Z599,Z599⟩,⟨(R u126 Z1546 126),Z5567,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2214,Z6741,Z2214,Z2214⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨Z771,(R (R Z4866 u76 76) u124 124),Z771,Z771⟩,⟨Z1758,Z5761,Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4896 u76 76) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5798,Z1803,Z1803⟩,⟨(R (R Z2582 u54 54) u58 58),Z6990,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3805,Z292,Z292⟩,⟨Z1067,(R Z5256 u124 124),Z1067,Z1067⟩,⟨Z1914,(R Z6086 u108 108),Z1914,Z1914⟩,⟨(R (R Z2713 u120 120) u124 124),Z7215,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z436,(R (R Z4301 u90 90) u120 120),Z436,Z436⟩,⟨(R u96 Z1222 96),(R (R Z5429 u91 91) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2077 u120 120),Z6506,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2956 121),(R Z7518 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4748 u76 76) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5669 u120 120),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2254,Z6811,Z2254,Z2254⟩,⟨Z3428,(R Z7808 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z4956 u91 91),Z897,Z897⟩,⟨Z1826,(R Z5826 u124 124),Z1826,Z1826⟩,⟨Z2617,(R (R Z7031 u108 108) u111 111),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z316 7),Z3841,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5304 u120 120),Z1103,Z1103⟩,⟨Z1953,(R Z6158 u111 111),Z1953,Z1953⟩,⟨(R Z2769 u125 125),Z7276,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4505 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1355,(R Z5488 u91 91),Z1355,Z1355⟩,⟨(R u121 Z2117 121),(R Z6638 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7610,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z690,(R (R Z4793 u76 76) u90 90),Z690,Z690⟩,⟨Z1706,Z5698,Z1706,Z1706⟩,⟨(R (R Z2320 u46 46) u61 61),Z6876,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7838 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z5018 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1847,(R Z5858 u124 124),Z1847,Z1847⟩,⟨Z2649,Z7089,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z337 7),(R Z3974 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R Z5358 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z6306,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u63 63),Z7370,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z547,Z4623,Z547,Z547⟩,⟨Z1485,Z5527,Z1485,Z1485⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7675 u111 111),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4843 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5740 u120 120),Z1743,Z1743⟩,⟨Z2461,(R Z6898 u111 111),Z2461,Z2461⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3757,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5052 u124 124),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨Z2668,(R Z7155 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z369 71),Z4094,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5393 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨(R u64 Z2895 64),(R Z7464 u108 108),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z620,(R Z4699 u120 120),Z620,Z620⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5574 u120 120),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6746,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3359,(R (R Z7727 u108 108) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R Z784 u32 32),(R Z4872 u76 76),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨(R u57 Z2524 57),Z6933,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z4881 u76 76) u124 124),Z799,Z799⟩,⟨Z1773,(R Z5776 u120 120),Z1773,Z1773⟩,⟨(R u121 Z2544 121),Z6957,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z265,Z3780,Z265,Z265⟩,⟨Z1023,(R (R Z5206 u90 90) u124 124),Z1023,Z1023⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨Z2677,(R Z7168 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),(R Z4114 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5401 u90 90) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6422,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z7472,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,(R (R Z4722 u120 120) u124 124),Z629,Z629⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5582 u124 124),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5805 u124 124),Z1815,Z1815⟩,⟨Z2596,(R Z7012 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R Z297 u69 69),Z3821,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),(R Z5274 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1923 u69 69),Z6110,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7232,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4307 u90 90) u124 124),Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R Z5461 u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7547,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,(R Z4775 u76 76),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5681,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2259,(R Z6852 u108 108),Z2259,Z2259⟩,⟨Z3443,(R Z7815 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R Z4977 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,Z5838,Z1831,Z1831⟩,⟨Z2629,Z7044,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),Z3861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R (R Z5317 u90 90) u91 91),Z1110,Z1110⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R u126 Z2807 126),(R Z7288 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z509,Z4554,Z509,Z509⟩,⟨(R Z1365 u28 28),(R (R Z5497 u91 91) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6658 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7627 u108 108) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4803 u76 76) u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1723,(R (R Z5705 u120 120) u124 124),Z1723,Z1723⟩,⟨(R (R Z2347 u111 111) u125 125),Z6886,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3498,(R (R Z7849 u108 108) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5033 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1856,(R (R Z5869 u120 120) u124 124),Z1856,Z1856⟩,⟨Z2657,Z7116,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),(R Z4010 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5373 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6334 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2865 127),(R Z7384 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨(R Z1497 u125 125),(R Z5548 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2189,(R Z6727 u108 108),Z2189,Z2189⟩,⟨Z3319,(R Z7684 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4857 u76 76) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,(R Z5748 u124 124),Z1751,Z1751⟩,⟨(R u64 Z2474 64),Z6906,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4886 u76 76) u120 120),Z811,Z811⟩,⟨Z1790,(R Z5783 u120 120),Z1790,Z1790⟩,⟨(R u121 Z2551 121),Z6976,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨Z1044,(R (R Z5220 u91 91) u124 124),Z1044,Z1044⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨(R Z2689 u20 20),Z7195,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4218,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R Z5409 u90 90) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2057,Z6442,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z7485 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,(R Z4739 u76 76),Z637,Z637⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z5660 u120 120),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2247,(R Z6761 u111 111),Z2247,Z2247⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,(R Z4940 u90 90),Z871,Z871⟩,⟨Z1819,(R Z5811 u120 120),Z1819,Z1819⟩,⟨Z2605,(R Z7019 u111 111),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z305 7),Z3825,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5283 u124 124),Z1082,Z1082⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨Z2755,Z7265,Z2755,Z2755⟩⟩,⟨⟨Z473,(R (R Z4362 u91 91) u124 124),Z473,Z473⟩,⟨(R u121 Z1280 121),(R (R Z5471 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7557 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4782 u76 76) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5688,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2267,Z6861,Z2267,Z2267⟩,⟨Z3449,(R Z7824 u111 111),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z5000 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,(R Z5845 u124 124),Z1835,Z1835⟩,⟨Z2640,Z7055,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R (R Z5324 u90 90) u91 91) u120 120),Z1119,Z1119⟩,⟨(R Z1971 u110 110),Z6214,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2821 u120 120),(R Z7303 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z517,(R Z4579 u120 120),Z517,Z517⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5503 u91 91) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2140,Z6682,Z2140,Z2140⟩,⟨(R u127 Z3255 127),(R Z7639 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4819 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1731,(R Z5722 u120 120),Z1731,Z1731⟩,⟨(R Z2422 u63 63),Z6890,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3505⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3737,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5040 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1865 u108 108),Z5970,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2661,(R Z7124 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4041 u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5378 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6358,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u120 120),Z7416,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z564,(R Z4663 u120 120),Z564,Z564⟩,⟨(R u126 Z1536 126),(R Z5557 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2207,Z6736,Z2207,Z2207⟩,⟨Z3326,(R Z7708 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z758,(R Z4863 u76 76),Z758,Z758⟩,⟨Z1755,Z5756,Z1755,Z1755⟩,⟨(R (R (R Z2505 u108 108) u111 111) u128 128),(R Z6913 u108 108),(R (R (R Z2505 u108 108) u111 111) u128 128),(R (R (R Z2505 u108 108) u111 111) u128 128)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4892 u76 76) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1796,(R Z5793 u120 120),Z1796,Z1796⟩,⟨Z2570,Z6985,Z2570,Z2570⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨Z1053,(R Z5233 u124 124),Z1053,Z1053⟩,⟨Z1905,Z6074,Z1905,Z1905⟩,⟨(R u84 Z2696 84),Z7204,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4246 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2069,(R Z6478 u108 108),Z2069,Z2069⟩,⟨(R u121 Z2952 121),(R Z7509 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4745 u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1640 96),Z5665,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2251,Z6791,Z2251,Z2251⟩,⟨Z3422,Z7803,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z4949 u90 90) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,(R Z5821 u124 124),Z1823,Z1823⟩,⟨Z2611,(R Z7027 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z312 7),Z3837,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5296 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6146,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2764,Z7273,Z2764,Z2764⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4415 u124 124),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5479 u91 91) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z6626,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),Z7581,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z683,(R (R Z4789 u76 76) u90 90),Z683,Z683⟩,⟨(R u65 Z1701 65),Z5694,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6867,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,(R Z7829 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z5015,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1839,(R Z5854 u120 120),Z1839,Z1839⟩,⟨Z2645,Z7075,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,⟨Z1125,(R (R Z5338 u90 90) u124 124),Z1125,Z1125⟩,⟨(R Z1976 u110 110),Z6286,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2847 u63 63),(R Z7339 u108 108),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4610 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1476,Z5523,Z1476,Z1476⟩,⟨(R Z2160 u58 58),(R Z6698 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7668,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4839 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,(R Z5735 u120 120),Z1738,Z1738⟩,⟨(R Z2427 u63 63),Z6895,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3750,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5048 u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1869 u108 108),Z5986,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2665,(R Z7148 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),(R Z4058 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5385 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6382,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2886 64),Z7454,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z603,(R Z4683 u120 120),Z603,Z603⟩,⟨Z1553,(R Z5569 u120 120),Z1553,Z1553⟩,⟨Z2230,Z6743,Z2230,Z2230⟩,⟨Z3353,(R Z7719 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z779 u32 32),(R Z4869 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1759,(R Z5765 u120 120),Z1759,Z1759⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4898 u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R Z5799 u120 120),Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),Z7002,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3806,Z293,Z293⟩,⟨(R Z1070 u69 69),(R Z5265 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1919 u69 69),Z6094,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2719,Z7220,Z2719,Z2719⟩⟩,⟨⟨Z440,(R (R Z4302 u90 90) u120 120),Z440,Z440⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5443 u91 91),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R Z2079 u120 120),Z6510,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2957 121),Z7520,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R (R Z4749 u76 76) u124 124),Z652,Z652⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5670 u124 124),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2255,(R Z6814 u108 108),Z2255,Z2255⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R Z4957 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z5829 u120 120),Z1827,Z1827⟩,⟨Z2619,(R Z7032 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5305 u124 124),Z1105,Z1105⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R Z2770 u125 125),Z7278,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R Z4506 u124 124),Z493,Z493⟩,⟨Z1358,(R (R Z5491 u91 91) u120 120),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z6642 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7613,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z692,(R (R Z4794 u76 76) u90 90),Z692,Z692⟩,⟨Z1712,(R Z5699 u120 120),Z1712,Z1712⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z6878 u108 108) u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3470,(R Z7839 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5019 u124 124),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1848,(R (R Z5860 u120 120) u124 124),Z1848,Z1848⟩,⟨Z2651,Z7100,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R Z3975 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R Z5360 u90 90) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6318,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u63 63),Z7375,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z548,(R Z4639 u120 120),Z548,Z548⟩,⟨Z1487,Z5528,Z1487,Z1487⟩,⟨(R (R Z2183 u108 108) u110 110),Z6717,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7676,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4844 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5741 u124 124),Z1744,Z1744⟩,⟨(R u64 Z2462 64),Z6899,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5054 u120 120) u124 124),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1874,Z6010,Z1874,Z1874⟩,⟨Z2669,Z7158,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5394 u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6398,Z2041,Z2041⟩,⟨(R u64 Z2896 64),(R Z7465 u111 111),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z621,(R Z4703 u124 124),Z621,Z621⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5575 u124 124),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6748,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3372,(R Z7728 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4873 u76 76) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1763,Z5770,Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z6939,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39145 ok39145)

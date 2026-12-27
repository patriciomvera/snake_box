import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 4832198696) (lf 14966579351) (lf 14966579351)) (node (lf 8634058123378647646346) (lf 9371954912317672259668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288167125515646877738) (lf 8191093040436098662420) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 84122371432581) (lf 131950724382748) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782921) (lf 1144037459110920232) (lf 2751782921) (lf 2751782921)) (node (lf 1008921229322190992) (lf 6051198663690790535176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 6272631660065350516762) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 981901276328181844) (lf 11879456905) (lf 11879456905)) (node (lf 3691307031) (lf 125356540198966) (lf 3691307031) (lf 3691307031)) (node (lf 12691900407449987383320) (lf 7453277314084833198088) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 1044926384021225508) (lf 3293455) (lf 3293455))) (node (node (lf 5972893717) (lf 954846689523990552) (lf 5972893717) (lf 5972893717)) (node (lf 46734412128323) (lf 139654083887216) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709958062240) (lf 6051252709085342334988) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162439) (lf 7453376411968333201450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 14630469672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 936861435992506508) (lf 9372063008604333998182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 8191237155624174780436) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 139647305891880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128654337392778) (lf 15301640236) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569923) (lf 7674521149379438624776) (lf 14698569923) (lf 14698569923)) (node (lf 136905708339416) (lf 7453340374375221149722) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013723795) (lf 1117024658312331376) (lf 12013723795) (lf 12013723795)) (node (lf 3691323417) (lf 14630469704) (lf 3691323417) (lf 3691323417)) (node (lf 12765696389844702937114) (lf 7453376393276635529224) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293467) (lf 7453367401470543560740) (lf 3293467) (lf 3293467))) (node (node (lf 720660063086346376) (lf 9150593950447406153752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954875284410613892) (lf 9371981917422762115126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 7969759128750899150860) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 8191246178216592326704) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 83564762955787) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 139646432919592) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364644900102929465414) (lf 936833392740794394) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662171728) (lf 6272613643467817746454) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 81605370723245044590002182) (lf 15033524320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 116553870278700) (lf 4228259887) (lf 4228259887)) (node (lf 14564352151) (lf 7305631303900850290696) (lf 14564352151) (lf 14564352151)) (node (lf 140204310257855) (lf 7453223284083444187168) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 116558232961156) (lf 981868287690604568) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070832476190) (lf 123159530176596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451407) (lf 1044957168468213768) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 7453340380972290916390) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 360476) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 1080980466318344264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 6272568606372032331796) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 8191264200311683235902) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 1026904286984699928) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1026937269984591912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 909831586588475454) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7453340372176197894166) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1053942377691824182) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1117012562409111596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568621060246) (lf 7010510420318724866056) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3514795) (lf 7453367399271520305184) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 10201022488) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 128657893703776) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1044916486805815308) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309881) (lf 7969903258232626429990) (lf 3309881) (lf 3309881))) (node (node (lf 4228128799) (lf 100060390408220) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 1144050653250650184) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185733798) (lf 6272613642368306118676) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457381) (lf 1044953873959813188) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 123151745122344) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921869) (lf 9371999948313946046548) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772237994) (lf 1044926382947483668) (lf 15772237994) (lf 15772237994))) (node (node (lf 83572078723204) (lf 1138728) (lf 83572078723204) (lf 83572078723204)) (node (lf 3288670217) (lf 1117021358502264872) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898653840) (lf 7305577260705321746440) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130791) (lf 7969732114849716273178) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 1044931879700398088) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 7969759141945038684196) (lf 3227925) (lf 3227925))) (node (node (lf 5972893705) (lf 1080947480969412632) (lf 5972893705) (lf 5972893705)) (node (lf 55531042054213) (lf 981884780365283382) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 7305631306099873546252) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 1044946175633473578) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 15704342568) (lf 2886000675) (lf 2886000675)) (node (lf 114362968211596) (lf 9372063014101892137072) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856897103) (lf 8191264177221939052564) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 79174300680324) (lf 128652189450284) (lf 79174300680324) (lf 79174300680324)) (node (lf 24741897609229) (lf 16643981356) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 6051225685288554807304) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712007896) (lf 7969876230037792391194) (lf 16712007896) (lf 16712007896))) (node (node (lf 7748434236364146507923) (lf 918817891967795224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171527438139416) (lf 15704342600) (lf 171527438139416) (lf 171527438139416)) (node (lf 122610245001371) (lf 1044943974328483848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7969903257133114802212) (lf 3522845) (lf 3522845))) (node (node (lf 972865490711117960) (lf 2953117724) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276964839556) (lf 1117009263874179130) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13134604257418382426180) (lf 1044931879968833548) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211601) (lf 7969903263730184568880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 10201653272) (lf 10000343173) (lf 10000343173)) (node (lf 11074289796) (lf 123151745351720) (lf 11074289796) (lf 11074289796)) (node (lf 13893198023) (lf 936839989810561062) (lf 13893198023) (lf 13893198023)) (node (lf 132506789224625) (lf 6493992586751244533782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 131948912115756) (lf 7449468971) (lf 7449468971)) (node (lf 16577667271) (lf 6272631650169745866760) (lf 16577667271) (lf 16577667271)) (node (lf 17114579134) (lf 1044926383752790048) (lf 17114579134) (lf 17114579134))) (node (node (lf 84022336846697872777953286) (lf 1080947480969150488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292319) (lf 131955623329876) (lf 12819292319) (lf 12819292319)) (node (lf 12913288357382577569822) (lf 5903624713299868942348) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 125351036813340) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 1080983764853276744) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 7969669061156398088212) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277151) (lf 8191291221909447508030) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 1143997877296545816) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1144030862041055272) (lf 127005338427555) (lf 127005338427555)) (node (lf 101553310987325458780586000) (lf 5903588682303826657288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7453376400973216923670) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 139647305891898) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 1117018059967332396) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 7674593206973476683784) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7674755349754201849888) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 128658162139236) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 6272568601973985820684) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 7969930279830390702118) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 136347495497756) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 8634058123372137234508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 7453205263087864905748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424615) (lf 909835983762571334) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (node (lf 10625756950164884619280) (lf 131948911886376) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12249124497688531386380) (lf 9371999951612480929882) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742821) (lf 7969759133148945661972) (lf 7315742821) (lf 7315742821))) (node (node (lf 352267) (lf 123154631229480) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1144050653250650152) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 8191020976244990836744) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 7305676349792728727578) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 15033172026) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493337) (lf 7969849198544423469064) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277079) (lf 7453277329477995986980) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507029) (lf 8855355973274968883224) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289283) (lf 1116992771199664182) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 7453223273088327909388) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 1044939578966261808) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 100059450884136) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 6125012669280108625942) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139275) (lf 12214951990) (lf 139275) (lf 139275)) (node (lf 59926672416781) (lf 981884780365135916) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 7010456377123196321800) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007675) (lf 7969903251635556663322) (lf 1007675) (lf 1007675))) (node (node (lf 83418980732527781374738436) (lf 1116976278524887064) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 8191264170624869285896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 7453250308979743342630) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 4832165916) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151028807) (lf 981896874993221704) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425509) (lf 7674755338759085572108) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391829) (lf 1044953872617635888) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 83571943997464) (lf 11074117765) (lf 11074117765)) (node (lf 125355399856260) (lf 136347495497768) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 909820591472197674) (lf 1712209) (lf 1712209)) (node (lf 16174940336) (lf 7453232285785140805654) (lf 16174940336) (lf 16174940336))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1026932871938015276) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 7453223270889304653832) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 7305703374689027883040) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 83567715909656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833775) (lf 125358956118106) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 6493920523659648335884) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 1044942876830105638) (lf 3457325) (lf 3457325))) (node (node (lf 10477894764999764770828) (lf 14630469660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120437257) (lf 1144037459110920264) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 6272586620770541846548) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 100064886702108) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 1080983764853276712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 7010393326728413020168) (lf 123709085573325) (lf 123709085573325)) (node (lf 135255098540210) (lf 6051252716781923729434) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 123151745351691) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1117024657037197356) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 747672312316477448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 909815093041643552) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 128653061865496) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 128658296356966) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 6125012663782550487052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211583) (lf 7231916403891613597738) (lf 3211583) (lf 3211583))) (node (node (lf 10805829787) (lf 1117012562409111580) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 8855464088253328293964) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 6125057704176870785044) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 999907976310145094) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 475176) (lf 15100813471) (lf 15100813471)) (node (lf 114912724082829) (lf 9372063005305799114848) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 7453340371076686266388) (lf 7584194637) (lf 7584194637))) (node (node (lf 1400971) (lf 131948911853579) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 13690830892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 7453277323980437848090) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 16643981370) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7453340379872779288612) (lf 3162395) (lf 3162395))) (node (node (lf 88520954912905) (lf 8486457120597125791768) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 8634085132875273601078) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7010510422517748121612) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7969876242132420296752) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1053942375476805672) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 909804098797781004) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 7453178242589612261398) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385035) (lf 14228217940) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 1080963973643681836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112082825364) (lf 8191047997842755108872) (lf 117112082825364) (lf 117112082825364)) (node (lf 69826438225983) (lf 1044953871141240858) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83572884127876) (lf 819738698689347608) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 131955086458956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034767) (lf 8191291192222633558024) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 7453277330577507614758) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 128649974317084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736542807803314182) (lf 1117004865827602504) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127558718603428) (lf 909804097925365772) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227993) (lf 8191246185913173721150) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221798021) (lf 1008889885857349639) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1080976068271767592) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412361) (lf 909823889604427824) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 7453250300183650320406) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 954863185889493046) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1008922871206674476) (lf 12819226795) (lf 12819226795)) (node (lf 16577716375) (lf 1044925282630533128) (lf 16577716375) (lf 16577716375)) (node (lf 3293443) (lf 7674701306558673305632) (lf 3293443) (lf 3293443))) (node (node (lf 10671562903) (lf 1080947480969183256) (lf 10671562903) (lf 10671562903)) (node (lf 12819243169) (lf 136354072559706) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 8191246172719034187814) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305586188) (lf 15704342556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12101460469257547055112) (lf 1080992560946430024) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1108013067185963206) (lf 7674539170375017906196) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3514795) (lf 891820485741428804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 119856096296988) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 1035951066443415592) (lf 2751782949) (lf 2751782949)) (node (lf 123709085556881) (lf 1044912088490803208) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 954875280517398604) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 7969759126551875895304) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 819738698957897752) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 131957099724906) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 7305604284502109274124) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7969786166841337839658) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1144050653250650140) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 9150666036628746534988) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7305649324896429572116) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 8191327257303536304202) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 112155286667304) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 1044925283435839508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 684626317392527492) (lf 139647305891868) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670245) (lf 1144039658134208552) (lf 3288670245) (lf 3288670245)) (node (lf 1080978823360118928) (lf 6124985639985762959368) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800631) (lf 6493992588950267789338) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1026937272601968724) (lf 14026940553) (lf 14026940553)) (node (lf 7986405415) (lf 126456051843126) (lf 7986405415) (lf 7986405415)) (node (lf 15101272277) (lf 7674638242969750470664) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 7231889378995314442276) (lf 3326223) (lf 3326223))) (node (node (lf 2214797321) (lf 981868287690866712) (lf 2214797321) (lf 2214797321)) (node (lf 55531042021443) (lf 139654620758136) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709957996704) (lf 6125039685380314759180) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211591) (lf 7674755355251759988778) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (node (lf 936861435992506508) (lf 9150666053121420951658) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929895) (lf 7453376399873705295892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 1138732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 15435874348) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (node (lf 16712122600) (lf 7969849208440028119066) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 15033172040) (lf 8120623145) (lf 8120623145)) (node (lf 12765696388194831515674) (lf 7674737322161552801800) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391773) (lf 7674728330355460833316) (lf 3391773) (lf 3391773))) (node (node (lf 972865490711134356) (lf 8855464059666025971736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026932878448541828) (lf 119852807815226) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442787) (lf 1044928581433901068) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 1044943977012838448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 83571943735320) (lf 4630618117) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 112155286896680) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448523) (lf 909815093511405600) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171696) (lf 7305631311597431685142) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 123151745351724) (lf 7449485359) (lf 7449485359)) (node (lf 14967054535) (lf 7453205256490795139080) (lf 14967054535) (lf 14967054535)) (node (lf 17114775774) (lf 7305658338692754096160) (lf 17114775774) (lf 17114775774))) (node (node (lf 116558434312324) (lf 1008889885857480728) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732696719070564040734) (lf 125358553464916) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451359) (lf 127552476528648) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 7674701309857208188966) (lf 3326247) (lf 3326247))) (node (node (lf 119857371897994) (lf 100059182366748) (lf 119857371897994) (lf 119857371897994)) (node (lf 44535120453701) (lf 1117009263874179144) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7231799298206673846292) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 1044946176975650878) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1035944469373550632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 972891876573773904) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 7969849206241004863510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 1117015860944044076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004269683425430) (lf 7231871349203642138632) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178761) (lf 7453376406470775062560) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 10201137176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033730115) (lf 131956428636256) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 666609718046916620) (lf 17114587343) (lf 17114587343)) (node (lf 3359035) (lf 8191264187117543702566) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 112155286896668) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 6493974571253223391252) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506533) (lf 7674755370644922777670) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 125351036813352) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 42336231399437) (lf 9372062998708729348180) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 6494019607249497178132) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83572548509830) (lf 9328607272) (lf 83572548509830) (lf 83572548509830)) (node (lf 10920688686960707141640) (lf 1144042956669141032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 1044925283838492698) (lf 2040055) (lf 2040055))) (node (node (lf 7674638256168252833928) (lf 1026940571136852058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 792708308590264328) (lf 15101272217) (lf 15101272217)) (node (lf 3162391) (lf 1044928583044513828) (lf 3162391) (lf 3162391))) (node (node (lf 84628054144109948558278664) (lf 1116976278525247512) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 46734143692805) (lf 1008906378532159542) (lf 46734143692805) (lf 46734143692805)) (node (lf 6913040483) (lf 7453205258689818394636) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 909820590599782442) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 16107044904) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 630578722474393608) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 1044953870738587668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918813498284261508) (lf 131950724382764) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403964965) (lf 17046683692) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308434414017740820) (lf 6125012661583527231496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 7453376403172240179226) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 1008889885857382424) (lf 1220629) (lf 1220629)) (node (lf 171531867439128) (lf 16107044936) (lf 171531867439128) (lf 171531867439128)) (node (lf 120410684874907) (lf 891787500392595464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 7969930278730879074340) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 327708) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1117012562409111610) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426148) (lf 7453340366678639755276) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244369) (lf 8191264192615101841456) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 10201686040) (lf 11074084997) (lf 11074084997)) (node (lf 15302172834) (lf 125351037042728) (lf 15302172834) (lf 15302172834)) (node (lf 14966972619) (lf 127554489901094) (lf 14966972619) (lf 14966972619)) (node (lf 16175136976) (lf 7453223278585886048278) (lf 16175136976) (lf 16175136976))) (node (node (lf 1695889) (lf 15704342539) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 136347495497772) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 6493992579054663139336) (lf 14564253847) (lf 14564253847)) (node (lf 140204243140798) (lf 7305676353091263610912) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256524826167014998022) (lf 1116976278524985368) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325175) (lf 136353669906516) (lf 17114325175) (lf 17114325175)) (node (lf 15101321435) (lf 6051198665889813790732) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 7453367402570055188518) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 12214255644) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 1117012562409111624) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 5903651739295679725588) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 8191327250706466537534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 1143997877564981272) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 1008926169741606952) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 6051162634893771505672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7674755344256643710998) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 112155286896647) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 1117019159478976556) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 7969741112153366380552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 7969903254934091546656) (lf 3293449) (lf 3293449))) (node (node (lf 1677910037) (lf 123155503644696) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 6493929530858903093260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 1044949473899970598) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1008918473160097820) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 8855419052257054507084) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803301) (lf 7674566191972782178324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457383) (lf 7969930297422576746566) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 10625756950164750401552) (lf 136347495268392) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124496039062568972) (lf 9372063002007264231514) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 765693307895758868) (lf 7315742797) (lf 7315742797))) (node (node (lf 614411) (lf 125353654517800) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 12214255660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 1044916486537379848) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 7453250302382673575962) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812127763) (lf 1144037459983581280) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 15301640250) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026649) (lf 8191210127429340741640) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929289) (lf 9150503878454858579992) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 8633995060882726027318) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 7674584201973245181964) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 7305793455477668479024) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 100060390408232) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 666609718919331852) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 6272586621870053474326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 1138746) (lf 253969) (lf 253969)) (node (lf 11068532859376786292772) (lf 1008906378532012076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118761551708356) (lf 7305604282303086018568) (lf 118761551708356) (lf 118761551708356)) (node (lf 208915397509228) (lf 8191264180520473935898) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10182981044251920580612) (lf 1143997876691763224) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 123158993305676) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410617757850) (lf 1044946173351772168) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293473) (lf 1044928583178731558) (lf 3293473) (lf 3293473))) (node (node (lf 32437673615379) (lf 112155286634524) (lf 32437673615379) (lf 32437673615379)) (node (lf 56630151012419) (lf 1026932871938015304) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909316706469) (lf 7969903243938975268876) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 127555160883248) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 83572212432920) (lf 13221601413) (lf 13221601413)) (node (lf 15302172804) (lf 954875276826345512) (lf 15302172804) (lf 15302172804)) (node (lf 44535523156041) (lf 936842188833816618) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506722107568) (lf 7969741119849947774998) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1053954470104891436) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 7674584199774221926408) (lf 14161600663) (lf 14161600663)) (node (lf 3227907) (lf 7453277327278972731424) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 1008889885857513496) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019320927797406) (lf 126458467762266) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114603743) (lf 7010429357724455305228) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 7453376409769309945894) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635348) (lf 15033171996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166948361) (lf 1053968763756265544) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608413863) (lf 7231817312605183361044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 9328721948) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 1117012562409111592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178595533) (lf 7305541231908302716936) (lf 132505178595533) (lf 132505178595533)) (node (lf 991349) (lf 6125039693076896153626) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 123154631229512) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 1144050653250650156) (lf 12282388643) (lf 12282388643)) (node (lf 48933972287513) (lf 6494019600652427411464) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 8191291205416773091360) (lf 3244301) (lf 3244301))) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 6272586616372495335436) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 7305703380186586021930) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 1117019159478976540) (lf 10805829783) (lf 10805829783)) (node (lf 129207314784459) (lf 8855473095452583051340) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549880550) (lf 6272631656766815633428) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457387) (lf 7969930299621600002122) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 589864) (lf 10805780625) (lf 10805780625)) (node (lf 112713566560397) (lf 9150666049822886068324) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7305793440084505690132) (lf 7584194605) (lf 7584194605))) (node (node (lf 1663115) (lf 131950724382760) (lf 1663115) (lf 1663115)) (node (lf 95668988559498) (lf 14227767340) (lf 95668988559498) (lf 95668988559498)) (node (lf 1794259) (lf 6124994647185017716744) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 7969786158045244817434) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1080992562758418538) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 17046683706) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7674701308757696561188) (lf 3195163) (lf 3195163))) (node (node (lf 119307817394325) (lf 9150539907251877609496) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311429) (lf 8855446061760190873654) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7453232280287582666764) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 7453376415266868084784) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1144014369366392872) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 765696606900404250) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 7969687076654419230742) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1116992771199516716) (lf 1433647) (lf 1433647)) (node (lf 118761551593620) (lf 1044919785072312328) (lf 118761551593620) (lf 118761551593620)) (node (lf 14093884496544902529118) (lf 6125057710773940551712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954846693886673028) (lf 83566776352792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1044949471886704648) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 7969786164642314584102) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 131948911853596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736546106405347334) (lf 1008922871206674504) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1044961022799544484) (lf 8191291194421656813580) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277145) (lf 1044943977952362558) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7231862348606289805445) (lf 1008889888475185176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434569) (lf 909823890007081008) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007715) (lf 7969759134248457289750) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 981884783653765174) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1053958868151468076) (lf 12819226791) (lf 12819226791)) (node (lf 16577519767) (lf 738665113061720072) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 1116976278525018136) (lf 12282175639) (lf 12282175639)) (node (lf 1450145) (lf 139652607492186) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7674512144379207122956) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 1044943976341749798) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 16107044892) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095304) (lf 1117021358502264904) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1108013067185963174) (lf 693635713857699860) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375461) (lf 7674755369545411149892) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229468) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1053965465221333032) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178579089) (lf 5534689829625983565832) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 7453205266386399789082) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 11879456909) (lf 11879456909)) (node (lf 3691405351) (lf 116560447045686) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769369) (lf 8191120055436793167880) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 2214797333) (lf 819738699897421848) (lf 2214797333) (lf 2214797333)) (node (lf 8338874188302428700867) (lf 136355146301546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 7453178237092054122508) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 1044931881982099498) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 360488) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 7453223277486374420500) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309935) (lf 1044953874765119568) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 116553870049320) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 9371981933915436531796) (lf 1679437) (lf 1679437)) (node (lf 15772434634) (lf 6494001592850987663380) (lf 15772434634) (lf 15772434634))) (node (node (lf 684626317392527492) (lf 9328492584) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 1144040757645852712) (lf 26940786647049) (lf 26940786647049)) (node (lf 8855446076609906966672) (lf 6493920521460625080328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798647) (lf 7305649328194964455450) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 1053958870366240852) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 7969786148149640167432) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 7453250307880231714852) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233353) (lf 1008889885857742872) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412161093) (lf 981884780365168694) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 6272613637970259607564) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227975) (lf 7969903260431649685546) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260748) (lf 9372026982006338224234) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574827) (lf 7674755343157132083220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 119856096297004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 15704342572) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1044917586049024008) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122584) (lf 1044939577489866778) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 10200776728) (lf 12013756563) (lf 12013756563)) (node (lf 8120623129) (lf 15301640264) (lf 8120623129) (lf 8120623129)) (node (lf 122610245066955) (lf 7969885227341442498568) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 7453376408669798318116) (lf 3440925) (lf 3440925))) (node (node (lf 972861642219094152) (lf 9371972893730832941080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276495052932) (lf 136347495497786) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7453277316283856453644) (lf 1876069) (lf 1876069)) (node (lf 3408207) (lf 891809490625151024) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 83572212170776) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 116553870278696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448519) (lf 909815093914058784) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792661942320) (lf 7453205264187376533526) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 125351037042732) (lf 3154468903) (lf 3154468903)) (node (lf 16577716441) (lf 1044923083607244808) (lf 16577716441) (lf 16577716441)) (node (lf 17114775742) (lf 7453232291282698944544) (lf 17114775742) (lf 17114775742))) (node (node (lf 1237015) (lf 1035911484024356888) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 126458065109076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 7969849215037097885734) (lf 3522857) (lf 3522857))) (node (node (lf 119857170497674) (lf 112155286667292) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933166964805) (lf 1144030862041055304) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 7453160227091591118868) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 909831585716060222) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 1053925885017407512) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 1080980466318344232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192777) (lf 5460866824533992112136) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1044939577221431318) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1116992772475125814) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 1053967664244621356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568620961942) (lf 7305658325498614562824) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211529) (lf 8191246169420499304480) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 5682272791614206427148) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391803) (lf 1044946175365038118) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 116553870278684) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 8855392030659290234956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404901) (lf 7231844334202947633172) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539301) (lf 7969903275824812474438) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 126450682658856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 9150621008329054142554) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 7453250299084138692628) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 106507) (lf 4832165899) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7674512142180183867400) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1053962168901124186) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 589882) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 7453340364479616499720) (lf 16711884953) (lf 16711884953)) (node (lf 3211543) (lf 7231916400593078714404) (lf 3211543) (lf 3211543))) (node (node (lf 88520954929301) (lf 7822338305145354944536) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042086981) (lf 1035927976699035702) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7674566187574735667212) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 936842188364054570) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 909801899371872264) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 5903651740395191353366) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112159850864778) (lf 139647305891884) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926403964941) (lf 100060390408236) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486509076) (lf 6272586614173472079880) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007723) (lf 1044943975536443418) (lf 1007723) (lf 1007723))) (node (node (lf 46731190542357) (lf 1035911484024258584) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405189058061467672) (lf 16643981384) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122060489244874) (lf 7674755336560062316552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553))) (node (node (lf 32437673631771) (lf 100059182333980) (lf 32437673631771) (lf 32437673631771)) (node (lf 43435608825923) (lf 1144039658134208570) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134604257418382180388) (lf 7453367388276404027404) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342673) (lf 909823889134665776) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 819738704125280280) (lf 13221568645) (lf 13221568645)) (node (lf 125355399856260) (lf 128649974579240) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 792727000757698602) (lf 14966972615) (lf 14966972615)) (node (lf 16175136944) (lf 6494001593950499291158) (lf 16175136944) (lf 16175136944))) (node (node (lf 1302667) (lf 15704612970) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 954875276826345516) (lf 7449468967) (lf 7449468967)) (node (lf 16577667223) (lf 7231862342004387381256) (lf 16577667223) (lf 16577667223)) (node (lf 3162371) (lf 7453250305681208459296) (lf 3162371) (lf 3162371))) (node (node (lf 10256632912558071889926) (lf 1143997876691861528) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17114325167) (lf 139652204838996) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 6124985642184786214924) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 7674728331454972461094) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 589852) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 1053965465221333064) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643239) (lf 6051225691885624573972) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342687) (lf 1044953873557159998) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 9328492572) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 1026940568519524392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461298487312) (lf 6272523563778688778248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 7969903249436533407766) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 116557561364552) (lf 3288473609) (lf 3288473609)) (node (lf 131953275027600) (lf 1080992560946429996) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526963769429) (lf 8191102041038283653128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 8191264183819008819232) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 7453160222693544607756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 1044957170481479718) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1117004865827602460) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 7969714097152671875092) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359083) (lf 1044949476047454278) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 139646432804904) (lf 10805829785) (lf 10805829785)) (node (lf 12249124497688531337228) (lf 9150639026026098540640) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742765) (lf 7453277320681902964756) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 475180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 7969759136447480545306) (lf 2023655) (lf 2023655))) (node (node (lf 5570256915) (lf 1053967666459263076) (lf 5570256915) (lf 5570256915)) (node (lf 855784546461073558) (lf 15704342586) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 1044939576281907208) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394327) (lf 8265096191712208519192) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377182403) (lf 8265096208204882935862) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 7969732107153134878732) (lf 15772459235) (lf 15772459235)) (node (lf 3162443) (lf 7453367408067613327408) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 918834384642424872) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 738667312554737676) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 6493947550754970746902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 1105992) (lf 385041) (lf 385041)) (node (lf 11068532859376786292748) (lf 1026920777309929516) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 118761551708308) (lf 7453178234893030866952) (lf 118761551708308) (lf 118761551708308)) (node (lf 2089087) (lf 1044946174559731738) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 83565836828696) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 125358016593996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 909801898902110216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 7010555472807673069606) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 116553870016540) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 1053954470104891464) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108474179749) (lf 8191264172823892541452) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 7453367415764194721854) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 954846692946640920) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1026932871938015272) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 93466340999210) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007735) (lf 1044926383081701398) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 17046790270) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1080976068271767596) (lf 12819243183) (lf 12819243183)) (node (lf 16577716423) (lf 7969732104954111623176) (lf 16577716423) (lf 16577716423)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619))) (node (node (lf 10268893331) (lf 1026904284635430936) (lf 10268893331) (lf 10268893331)) (node (lf 1564849) (lf 128657491050586) (lf 1564849) (lf 1564849)) (node (lf 15101321375) (lf 7231790286609372577804) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 7674737338654227218470) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635340) (lf 15301640220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852041) (lf 1080990361923141704) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 7305604288900155785236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473761) (lf 8191246189211708604484) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40134926082057) (lf 112159514787868) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 1144034160575987752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 7453115184498247565320) (lf 132506252353743) (lf 132506252353743)) (node (lf 958565) (lf 6272613645666841002010) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 128652189450312) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 12214288438) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 7305676339897124077576) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 136349643374616) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 6493947545257412608012) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 7453277332776530870314) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 1117021358502264860) (lf 12819112095) (lf 12819112095)) (node (lf 129206509461699) (lf 8855491109851092566092) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355549880548) (lf 6493992585651732906004) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506539) (lf 1044949476315889738) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 15100813465) (lf 13690830888) (lf 15100813465) (lf 15100813465)) (node (lf 114912724033677) (lf 9150639029324633423974) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 7674728321559367811092) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 136347495235595) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 14630469676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728707) (lf 6493929528659879837704) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 1044931880908357658) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 1117021359777448042) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 13690830920) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844703002698) (lf 1044942874816839688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 1044939578160955428) (lf 3244315) (lf 3244315))) (node (node (lf 119307280490633) (lf 8412697165899917639704) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182341) (lf 9150593966940080570422) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1044926382410612748) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 7674737344151785357360) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 128649974464552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 909811794976522266) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 8191048005539336503318) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 136347495383084) (lf 3288719403) (lf 3288719403)) (node (lf 14967054547) (lf 6051252706886319079432) (lf 14967054547) (lf 14967054547)) (node (lf 14093884496544902529086) (lf 6493992592248802672672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558434312338) (lf 83567715876888) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034719) (lf 1044953869933281288) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 1044931881713664038) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 136347495235612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106338197510) (lf 1026937269984591944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909249589412) (lf 5682272796012252938260) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359067) (lf 7674755366246876266558) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1008889885857349643) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 981901273039798312) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 96764875882544) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 7453277321781414592534) (lf 1007699) (lf 1007699))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 1695919) (lf 1695919)) (node (lf 855780697969082534) (lf 1117009263874179116) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1108007568621060294) (lf 6272640657369000624136) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1143997876691894296) (lf 100615985488019) (lf 100615985488019)) (node (lf 12752126112) (lf 125359358771296) (lf 12752126112) (lf 12752126112)) (node (lf 17114587355) (lf 7969660049559096819724) (lf 17114587355) (lf 17114587355)) (node (lf 3178809) (lf 891803993067012134) (lf 3178809) (lf 3178809))) (node (node (lf 2214846491) (lf 16643981340) (lf 2214846491) (lf 2214846491)) (node (lf 12101460473106039078920) (lf 1144042956669141064) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1044962122311188646) (lf 6051252713483388846100) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391845) (lf 7969930296323065118788) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869319544422404) (lf 125353654517788) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670247) (lf 1080987063388209192) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353681) (lf 5682263782215928414216) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7674566195271317061658) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1053954472319729740) (lf 14026940557) (lf 14026940557)) (node (lf 4228309031) (lf 119858981978166) (lf 4228309031) (lf 4228309031)) (node (lf 66526426767385) (lf 7231916385199915925512) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 1116976278525132824) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 139653681234026) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7674539165976971395084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457347) (lf 7453340383171314171946) (lf 3457347) (lf 3457347))) (node (node (lf 14966579355) (lf 100059182366760) (lf 14966579355) (lf 14966579355)) (node (lf 8634004080183119200394) (lf 8634085149367948017748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609002) (lf 7674584206371291693076) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342703) (lf 1044957173836922968) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 119852807585832) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921925) (lf 9150639019429028773972) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772434602) (lf 7453232284685629177876) (lf 15772434602) (lf 15772434602))) (node (node (lf 79174032212100) (lf 1105960) (lf 79174032212100) (lf 79174032212100)) (node (lf 2751766537) (lf 1080992560946429992) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670224) (lf 7231790284410349322248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114800375) (lf 7453223280784909303834) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 1144030862913814612) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 131953610063926) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 8191147077034557440008) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 7674611236765148987428) (lf 3195157) (lf 3195157))) (node (node (lf 5972959257) (lf 1026904284635660312) (lf 5972959257) (lf 5972959257)) (node (lf 55530505183301) (lf 954863182198407222) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709555343520) (lf 7231844329804901122060) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260743) (lf 8191264189316566958122) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 112713499443340) (lf 9372063010803357253738) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574823) (lf 7969903248337021779988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 125353654517804) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 16107044908) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308436063486623812) (lf 5903651732698609958920) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708339416) (lf 7453367395972985421850) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 83567715778584) (lf 14161240211) (lf 14161240211)) (node (lf 8120508441) (lf 15435874376) (lf 8120508441) (lf 8120508441)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7674755351953225105444) (lf 3490077) (lf 3490077))) (node (node (lf 972865490711134344) (lf 8855491081263790243864) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8412670172895966150788) (lf 139646433034298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520133) (lf 7969786150348663422988) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178833) (lf 7674755358550294872112) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 83572212203544) (lf 9463472261) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 119852807815208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966989007) (lf 127554355683364) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792527724592) (lf 6272631657866327261206) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1302673) (lf 15704342535) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 128649974579244) (lf 4228243499) (lf 4228243499)) (node (lf 14967054487) (lf 6125057697579801018376) (lf 14967054487) (lf 14967054487)) (node (lf 140204243140798) (lf 8191102054232423186464) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 30238650343447) (lf 1053925882802274328) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 128657088397396) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357932668928030) (lf 5682263784414951669772) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 1044939578295173158) (lf 3162411) (lf 3162411))) (node (node (lf 981871590588432522) (lf 116553870049308) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 40136939708425) (lf 1053962166686400584) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 7674521155976508391444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162463) (lf 7969930293024530235454) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 1080947482513244184) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1117009263874179112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750363153) (lf 5682227753418909384712) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 128652189450298) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 1080989262411497516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568218308758) (lf 7453232278088559411208) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 891800694532128800) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 97322144410151951708749891) (lf 139653010145376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 909818391576526886) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 125351037042716) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 9150539935839179931724) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 7305631310497920057364) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 8191264204709729747014) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 128649974349864) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12249124497688531386436) (lf 9150639022727563657306) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194667) (lf 7674611227969055965204) (lf 7584194667) (lf 7584194667))) (node (node (lf 221195) (lf 9328721960) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1144046255204073512) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 7969660047360073564168) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 1044926383350136858) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1144034161448697946) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 14630469690) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 7674701293364533772296) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927))) (node (node (lf 84122774184073) (lf 8265060162915189489688) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 1080963973643829302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7231862344203410636812) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 7453340386469849055280) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 17046683688) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 909801899774525448) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 6051225692985136201750) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112159649513604) (lf 12214919222) (lf 112159649513604) (lf 112159649513604)) (node (lf 26941055082509) (lf 954863182198259756) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 6493947543058389352456) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 7674755346455666966554) (lf 1007707) (lf 1007707))) (node (node (lf 10182728842672787832836) (lf 1080947480969052184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 171531867324440) (lf 17046683720) (lf 171531867324440) (lf 171531867324440)) (node (lf 122060489244826) (lf 7969903241739952013320) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 6494019617145101828134) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 3892641820) (lf 32437539397651) (lf 32437539397651)) (node (lf 56629748359235) (lf 1144050653250650170) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474425541) (lf 7453376395475658784780) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 1044949474571059248) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 819738704393715736) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 131948912115752) (lf 125355399856260) (lf 125355399856260)) (node (lf 999913480378728646) (lf 909820591069544490) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132506722107568) (lf 7231871356900223533078) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1433739) (lf 16644104312) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 981896874993221676) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 7305649318299359805448) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 8191120068630932701216) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 10200907800) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325151) (lf 123159932829786) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195679) (lf 6272559594774731063308) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 14227767324) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 1117015860944044104) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 6125012668180596998164) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375457) (lf 7453376426261984362564) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666230281) (lf 1138716) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1035947767908483112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298454544) (lf 6493884492663606050824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 1044946174291296278) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 119856096297032) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1117021358502264876) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1044926382142177288) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 1044946174962384928) (lf 3178765) (lf 3178765))) (node (node (lf 2214797335) (lf 126454038577176) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 6051225687487578062860) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162431) (lf 127554489794598) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1117009263874179100) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 8634103159368411021388) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957033582820) (lf 8191075026037589147668) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391851) (lf 1044953874094030918) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 12214255656) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 9371999954911015813216) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7969786154746709934100) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269899) (lf 128652189450280) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 589868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7305703371390492999706) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1117018061242564708) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 16107044922) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454554264) (lf 7305793433487435923464) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3408153) (lf 1044931881579446308) (lf 3408153) (lf 3408153))) (node (node (lf 119307280507017) (lf 8412670144302153367576) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1044925282898968588) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7674728336952530599984) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1035927976698888232) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 909804098395127820) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567638062) (lf 7305604289999667413014) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (node (lf 11068532857727317475340) (lf 1053942375476805676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 972894631594852500) (lf 7969687068957837836296) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826975227999) (lf 909811794506760218) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108257235077) (lf 10200875032) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 128656551526476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7305703377987562766374) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 119852807553052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 1080976068271767624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718603460) (lf 1044946173620207628) (lf 127558718603460) (lf 127558718603460)) (node (lf 3490133) (lf 7453376422963449479230) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 981868290979348504) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 1053954470104891432) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434573) (lf 855780694075883568) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 100064886849590) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1117004865827602476) (lf 11745452199) (lf 11745452199)) (node (lf 14966907031) (lf 8191093033839028895752) (lf 14966907031) (lf 14966907031)) (node (lf 3260675) (lf 7453340377673756033056) (lf 3260675) (lf 3260675))) (node (node (lf 100615985504407) (lf 1053925882802307096) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564833) (lf 131956025983066) (lf 1564833) (lf 1564833)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 7969885243834116915238) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 15435874332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12101460473106039095364) (lf 1144040757645852744) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 135805189808295) (lf 7453178241490100633620) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 1044943978355015748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 1026943867054456872) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353741) (lf 7674476113383164837896) (lf 132506252353741) (lf 132506252353741)) (node (lf 958549) (lf 7231844337501482516506) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 136348770959432) (lf 9731940489) (lf 9731940489)) (node (lf 100067571941522) (lf 12214403126) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 7453250292487068925960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 5972893719) (lf 139648178307096) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 7231817308207136849932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 7674638261661448142890) (lf 3309887) (lf 3309887))) (node (node (lf 14966595743) (lf 1117024657037197340) (lf 14966595743) (lf 14966595743)) (node (lf 129207314800843) (lf 9150639015030982262860) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7231862348601457147924) (lf 1925227) (lf 1925227)) (node (lf 3260783) (lf 936859780550099018) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 14227767336) (lf 15100813457) (lf 15100813457)) (node (lf 114362968260804) (lf 9150666050922397696102) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315693613) (lf 7969876226739257507860) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 139646432772107) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654538793098) (lf 15033172012) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728659) (lf 7453160220494521352200) (lf 1728659) (lf 1728659)) (node (lf 136905775456473) (lf 7305766421785276301338) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 1144042957541720170) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 14227767368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 882780301137838088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394313) (lf 8855446045267516456984) (lf 119307817394313) (lf 119307817394313)) (node (lf 1026937276964839618) (lf 8634103147273783115830) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 7969885249331675054128) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 83564762955783) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 136347495383080) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 909811795379175450) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 1044919786011836438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 112155286896684) (lf 3288719399) (lf 3288719399)) (node (lf 14564352199) (lf 6125039683181291503624) (lf 14564352199) (lf 14564352199)) (node (lf 14093884496544902398014) (lf 7305649331493499338784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954846693886673028) (lf 918817891967893528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732412989545260630046) (lf 119860995244116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701903) (lf 972852293685411848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 792724801264680998) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 139646432772124) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503777987) (lf 1053958868151468104) (lf 15503777987) (lf 15503777987)) (node (lf 127558718357668) (lf 5903633724897170210836) (lf 127558718357668) (lf 127558718357668)) (node (lf 3391835) (lf 7969903271426765963326) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 1008889888743620632) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 909831586185822270) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 1044931880639922198) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1053962166686400556) (lf 1450033) (lf 1450033)) (node (lf 999917878626533526) (lf 6494001586253917896712) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3482023) (lf 7305793446681575456800) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 100065759117336) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 8191020978444014092300) (lf 14967070879) (lf 14967070879)) (node (lf 3277113) (lf 7674755353052736733222) (lf 3277113) (lf 3277113))) (node (node (lf 2214846487) (lf 17046683676) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 1144046255204073544) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 6125039689778361270292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 1044949475913236548) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014209030) (lf 128652189450268) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 1117015860944044072) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670284) (lf 5903624711100845686792) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 8191075029336124031002) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 1144026464867303500) (lf 10805715081) (lf 10805715081)) (node (lf 4228309015) (lf 123157516910646) (lf 4228309015) (lf 4228309015)) (node (lf 12691792317210304249880) (lf 7305703361494888349704) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260687) (lf 8191102056431446442020) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 918817891968155672) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715075) (lf 136355548954736) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709958062288) (lf 7969687071156861091852) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227973) (lf 7453367404769078444074) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 3892674600) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478226456714) (lf 9150593983432754987092) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261412394) (lf 7969732111551181389844) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375473) (lf 127557845237848) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p33735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1486851a182260c14899519f8532003c0db519d8c462f728cdc0370149466689a874aa32b10b402e83652329465e02e919587960eda37ec6fd0181464e3d3846a8dfb1bf489a807a8db3017401d82270db20a62381c7030181464602e816d0295463e2fc83e8a31b44d43d546d580ba1b528c5c6f9018143068608260a31305cc868480d90522034331518780ba09ec01d8076a30b0cc419f5183a26a1d628c0c16d01d609fc15f90d0a2ff076c8bf50d180ba442c3e5874104be003c00290d0a21701743758713221543ee87d8264a2ff1ae41a147758ff21dd28bec64905d945ee2b691798182435e86b8210a2ef044c0f2809106620c140db916b21fe1c728bac7cb0e9d1dfe409877e8f171de43c55173845a092237dc6fb018145c689b820aa2df01548b6c22b049145ae089814885270cc414950b180d242c23b2c8290ec945a687f872ea2cf1fe43a6516589d21602816c065009240b28b1c29522c302848afc74f0f961bda8aec09501f644828adc21d0b0d1b6e36d87aca2b325c45a3812d13b11b663a780150f961b628abc2d304d9455635988171052209a370c6e10f6d42c616990b0a2a712242b947bf90521efa8a8d0ff0e95206640d88188e031c0406047b190521ec282dc74720b60b8a8a7c1fb06a5453602380f700ca02128a5c2f1067a0cda8a4c0f9216d20ce41a88332125451e0c98088a28b0124044514381ee43da8a0c0610dfe1cfc060863304cd438e06090e30e9144fe4108746a27b012c044513b8452170c133513990261cf289bc72f226b204c373512d80c209fc896513380be030487e81508ec720d43b1513181b60d4a897c749220a0b92896c03900ed44ae41186f0a25342ec17250138cc61acc809880a8d7f449435f51278ce6424c892c6b3202620ca891c0fd22430144054511f812201841149113052a1cec88ec8230e9143ee87d873ca237018488950f7812a011c05446dd8f161b6e06086dd0e051b3e39c87410d9e1b6c371878921ed1e1637e80c08dab030437c86fd0d9e1b54371878521ef43dc03d511986c203041db86fd222f204c3c251158e821f2c3c4511384520982042c165010944461b283bca21f05cc878505580924152886c05f01da0a240b980c10df21bf436786d50dc61c3c885c07700060522884c04b2055441e05082e30de244164118756a207026c22180dea20343f406050f9a1f2030287fc8130e1d43f638790fb90261bf287cc6ff20a205223adc6db0eb543de00383b6a1eb18b455150b7812a42da385c8210e1543ce02f803b01d605b4878c0772173030485c86e2a1df1fe438f50eda0ba0b8a866d0cd0e7143ae0f28148a1d3208439c50e780ca020a872c8230e351e064108780a1c7208c37d50e181220af486fc0f121b54376030827d04be082c39c88210e55436e10590d98182435e85c872a8387025c0e150d5822e058a869c7110ff21cfa868c14900ee433e38590cd90421b8a865c20b025e1cb4383c8230e0d094e04c8252a193011c863c1930109411604d9044a18b1b6c3a050c385b60c6a3f7c83710521fba860c74101821b6c380425385b20a7a125c24b003a094a0e3c097038d42fe114825e838f047c0e350bd85c642ee06087552173208437c50b7809e02a285ac0c701920d4a859c06905b642c6115826ca15f01a416d822b04dd201632186df8dbe2012856c67b0d7a401e803869ca157007c0188248a153013480e50a782020bb2852c097038d428e34c815b05e60c62838c4f708ca41c2850c5050d49427e11a82370ce1427623285708dc31b8440f509b841215ca84cc15b0635425e33e869ca12b06c40e950938cf64222848c68d0d49423e1188032a11b1a0c35f508b8ae21ec441487d0a1131aac35f508788f61942392c7250f67206c3d950858d0e1b12841c1250ce142062f4907f8d121a8a3dec8350f7941f62f486a0901f147c33187c11036203a83dc2eb05d2037a83cc2d9053541de16b829ca0eb0e5c20f50738d561aec3208833106a1ffa838c69d20df15c4244c81910361f4a23fc47f01961222836c01b005e0e82835c22d053541a626b84cf0251419e0328101010502260328088a0cb046c09c502786e2409a831c09b08920dc42015061831a417e08b8138a0bb1ce482dc8210ea91dbe410876ea0b3032c06d8220a0af01ac34a83c0a0ab019407f81990109414e3c390518ff21c42827c3c10b96173c338504d81a2035c019504b8c2e412633a85ad208f1acc3ef881b105508c611782310ce1137e34a84df00d611241e050458896100a821c68b0d414106332866b09c140fe34486a6a07b10b4236503b81fe07cc0c98220a07303fc032819f01091f1e41087c6a06f063408b813aa06b1a1c3525033888e121a818c6890d4940be032902d8202021a815c065010d40a63c088210f4d409e04d844907f51396272866709bd409627084df0d2a408a80ac09b06d64052811c445204301ac1b483c0a03f1114243501d80ca040c043501b83ee15ec2238564a033019422283c0a02f01940818084a02b105c22183faa02720d4412501184660a6a2ffc6af0c260f842ff500f902e1f7641487dca01b1abc310900b856640263598751100e20b2803c815200b20d441941c1824e070224cc497093200ca801caa70c2a2de2800c23305ae09d234ec6730d39) (ReplayFast.packedGroup 6 0x404a378c1b9222642fc14a859109220ccc34282a720251b9e07c80672191030604291f9240a485416080c10dce3a3465a8d7b1d2639ec13f808d054a08a414a874123491b9e0f386e700c21bc467b8d9f1d9a03b413f80370396060c388d17100ed1bc604782c1066208a414c86f104fe467a37ccdb3099636ba378c2c1198647d463a46e7811e0b047988ce71d8a366c19880ed039600dc15287108183482c7498d9f19ee4354706817d039a3cc467b827f01da01840f3808f00720b0489686e30dca1b9c410882310261be437887590182028c1738405085618f422b91e51f05482e160809124163a3465a8d7b045203b413f82a520b5482e04890d50582079c198921704520a643a588132415486664581cd18e9485e0488d9b1c0e0a9408881cd052e1c7c0db50d583e6019c0c690d4a40b47e490292159d323ce439ecf75011e0cc416582290e7948460478111039206da902d1f9010a481467b921106b9469e2b783d5234d484e2d08032a4233cc413f80ed00c20b0404a80f9240605940c68e0d05fa44b437188210e72097c11291211e091d464038750a40b48141ae520f89ee0cb239ec2990e96204c39e512383c209fc076822900c20244160809502f244b437186e71042204c37c87470e5e1d64060829504220b9c151845d1d0e448c757520d82f20724904c71b0415481604882c123f202149028229240605940c6920b10261d2c14c8331196a375c90390cd2411482e160873d8e7a482603082fd23d242fa903c0ed2259481607c82c123f202146738e8d00ba03b4198920302ca06347038289007201dc37188210e8e1c72901c1f323ff019c0b180f923fd480607c80a8a3ff006c054c095015147f603381f30326058a8c2c2cb0e93023c114833105321d24411877103ce0bf48c251f9810a1c841ae51f581ce0a940e5874ea3e3043408b9105239f473c0e581c91ab1473e6c581cd1bd11d3e048833105321d3c3e586f7220a000c05051a5858245aa8cfc74b10261cf403082c1234945ae07882e2a0b7416c14a516985fa47aa8b0c2a505463642882c09103ce0cc48fa81b68ee703fc87b471b81221cc439687f910461d3438d919e8e8344143a4472180ce07cc0c981630036451a388d161052d02163b980851e823e3c7508f7d1cc20afc0f282290e223b5c07891431b56072c180816f21b91c46114811303ca023c15f80610e2236ac15282950e96204c39e830122d51c4615f8061060209f485f873f0ff21c440a4816b22923862042c0851d323ce47ba8e5d011e079c19882cb04520c148fc40858582450c39091cf1d2639646cf81e702260c1407387411e0a021476681cb02de079c885916904150216025806501fe0214182910b0e221fe439f91fc8e830184112827704be1d043e5871302a1473e1608091045247c48e78e38a3e308a4048806105820c148ff83050452024403082c1066247c414c51ff9af60a9414a91f1a3e21d2a390c2c11e623a347288d9b0122079c1988113054a0a5c3a787cb0e4206dc0e581cd1d8a415470351fd80c20b0413e825f23f7088c11282491e0947c6409873d22d5473e19882990e96204c39e80610582479c8b5c27d217d442e0f38061060a45aa3b9c77323e23a8286bc031005e094483a8140a1a3473c2b690d69ec7008401783c08ee7442c8688f391e62339c7468e5123ce1c3a38ec091012a0a6411391211df11c3e08981e701da0174198809105821c740de91fb1ec61c3c0b68ec501f247f2387c1e700ba0b048b5870f10261dcc8c251fd82ca05d48fb8f60a3f744cc0a885410e261ddc1a2471d80ba1c74409870f22d605b40b48ec52313452470350d1a216479c1659189196a3a6471c80ed04fe07ac8c090d11cf605a48a48dd6a3130b2c04781e723120cc411491f985321d244118771230946268c48f74a3ef07dc2bc8220a3130b2c0f38e5919ee09fc8c451f58e3e0a628f9c56522cf126c299471fa2ce1c7a8f2c1070905442e8f291f103ce479c8f98f391e62339c72882c1051203b40b9918522161dde3e58776a3e7079c16591e923e6340472e8da502e6038c86851f38596079c8f58e5919ee46260769188a3d70b2c03081e7230a47ac85f51e984fa47a28f8cf411f1e343473082bf01da09fc0b991ef83ca47b618090d0a3d71cf44098772a3d30a0468051e785fa0bfc72851e59d1a3a8465a8e991c720b2c13f830501da05cc0f590d08f371de43cd50678096419a041c0490105478e4108718a3c342fc14790eca3bf023407382af008202820b3c10f02ce05228eec09703fa47228edc11900654766025902ea3af07cc06f415382a604a28eac22b0499438e8718298a3a7013480b51b580c246d28e8c0ff21cd473e07a843101811bfe37f80c0a2ef01848bb51cd8202008e011801d010d472e084844501bd472608491c7888e037a863c067218d020e0c78082a38b18fc23551c38f021b8a36ec05d01261b748ca51c1896204ea8dfd169042146f61b2918ea1f743ec06051bb858a42fa8dcc7830f2f208c3cb51b781320b4406f43ff81360ffa8dac2fd04cd46ce02e80c10df22084371807b000a43028d8c105044146be35c8548a1fb030487e814aa35b0c341a951ab8a060e82201c09b080546a603482d301bd469e03f9137042146860f3808f2341469617e90bea347)) (q (ReplayFast.packedGroup 6 0x5fe01b80e7057e441c15881e702fe1b8c37286eb23c61dbc895875b03720d0c05182e70d0218cc2a0845720e505fe03d807718c205fc7c2515781fe064c876d0ed1e0a452e02590e6a1db039c15f8225055e43b412f473d867e0afc1d6808505f208a439e8d7b054a452c14a473d84520afc39e914b8e9644e413e825ea27744e4864473d85320a5419882a51b550eb619f9143075a3e3c39e8e988ee305b485f43ada2860cfc04282f90ee23a4c7be8cf703ce09fc07683ad1d9a206c0bc8e591c1a013c89d816503223e148898f83228303f4054513b83060be413f82bf2282097c112913aa28303b486286eb230e44ee8968f04875b0c547be81e7011e0be48a48e0d02220eb411291279e0a448e02892008af315e42be8f8708623e0a630c3b122450eb68a48e0d007203b413f82bf00c2097c39d90c50dd61c04630817f00f61b447c283ad2247132c7c04c6181da09fc03b803524011dc619f82bf2286021417c8229224e1dc46868c5f18c23a8476b827f10361bc48648e611c321cec88e829505463c640ad912c8ee308a415f82f9224609fc65a833121d60a6488e8770a24708a415f82f921921cec39f90c5223a1cc43af86eb05320a5419882a3196a39ec74380ed2246206c0f08dd71c7244b40b2819100fe08449078eb0a25b40e434c8316a24f0be48968d0d04fe432486286eb2292449c70c512d85f247a411482bf21921cec862911d0dd60a641988cb52292375c893c17d240d44868938298a1af04448564315862a19a418e470fa22a0eda19fc08505f23a347a08f311e720cc4163833f1b360a9414b874d0eea43aa19fce8d1e82079c79882c706623ce404282f9012a450c67380ed0e1e3944033912d1d8a0cfc89087711c0e447402781170532088c11380331df21c7405780fd21ad44b674681e7066203e4163871d224f1d343ba833ea1a303d4868512183ba483288fc06123c1437607890dca22701748d3505b857a416a3a7c2c70e9d435e00f90d6a20f023488350c180c2430287dc06121f51afe35586bea2230b348a0504f80d6413a882c04921cd1b6604886d88dbb10d436e46cf80c61b3a879c1df21e5137e26f84e0a15b0b1c882429381220a4a846c2c105cd20d6049918e9063024c8de482f887e46ba416c2cb234120ae031913a905310dc88848278d56449a0b3c1df02cd021e0358086904701ac8e5482183be464240dc1df2301204e2179196902302348cd4807858a447a3fec6b122951fee35590ac8ff31aac846407b80ba01ea03bc05d00ed01f602e807c80f3017403c407f80ba01fa300c6ad0c0117f635685fc8bf71ab42fd45218d5e148228ec6af0a3906de04781b684bf018412f40a5811a029214ac091052906e604781b8837b023c0de43b980c60ee21dbc063076d028604680a087cb024c1f243b580c60ed21dec06307790eee03183ba8377023c0dd426380c2098a133c06104cd0986030826084cb0184132415180be05420a5c05f0295053602f814c829f017c0a7414980be05221f1c09307c50f9e04983e68147023405144ad8cee12b2255c677095512a633b84a88533024414c43e981260fa235dc6ab0d750cd635883348a471abc291451f8d5e147a19cc6b106710cde3588336894f19dc25346bd8d561af214bc091052d16b633a85ac8b5319d42d445ab8cea16aa041c06701051fa640d87e88f1f206c3c747df90361f7a3ecc82910211e7e414879e8e4720a439146d390261b4a3dcc8130f711cde40987368e13204c38447959042462a366c8210d991dee41087948edb1dec3b647538ef61d4a3a2c77b0e891ca63bd87288faf1f643eb47c58fb21f123dbc7d90f6d1e8e3ec87a28f271f643c947278fb21c9a1b3c80706cd1fce40387f28fd7201c3f547a1900e1e823c8c8070f211f8640387e08daf20d436b47ed906a1fb23f3c8350fcd1de63bc87fc8f9b1de43e647ad8ef21eb23e5c7cb0ff51d863e587608f931fe43e447bb8ff21eea3afc7f90ebd1cc63fc87308da3208c368473590461cd2359c8310d65209641786b29023209c359480b904a1aca3d2c82d0d651df641586b28cc7204433146d79016198a220c7a508810d9e3be8366802b1b5c00a46d38da60052368c6d100291b3636680148e2303ac02e8710a1d70cc40f382c7067d05e602e81dd01da05e413f803903921c42864c061237542fe089805f21d542860ee9210a0fb011c873507980d2455a83bc68b214141ae04c9076a0cb026483c503980aa419280fc09920d5404e081901e87f7026c1fd40af812a02ba136c06904d90ff604d83fc8803026c200427580d209d2138c06904e109be034826e84e701a4139429b81320a6a14ec09905390a7e04c829ea023026480842a181320a821e0c06b0781058e03381628117019404540ab812a02aa056c0950159070604b81c0837f025c0df41c5812e0712800c68920f91d1e08191088e73013481c471980d24002060c04701ee439a042c0850182404c7a046f184fe03c40ee8229011e0afc030811102f2072401c912d0dc6208436687190e721d1c00a86f12421404e1ae8f7d04523a840478f8f057e435470c90131b56039c152803f039a458a809cea121aa38647be8229011e3e3c15f809501f21b9c68680ed2406059489686e310421d1c14a82a322423c623a0c131091e) (ReplayFast.packedGroup 6 0x3482775c0f104fa0eb4668805103ba316464f91c1039202a464580fd1a5a417c0c88d2f0ade0844775863f1a69472e8cf90c8a38309f407882bf00c24384105872f0e6644e43ad911b05ce18a469a51bd860242fa3abc2a90ead46ee088812ea35f18f42f742979d1a0a5c79851a781fa00d401e91071f2946962228480a32f1d8c4054e2381c201fc1e584c31c45462e3ca87030dc61e2c8c545ed8bda1baa0c6c18d1cf5464e1ea807ea31701ec00383b4a0eb10cc7d64f8f8f2a464a777c4331f153bae15e87330bdb1d6c173433f852e09f40c6c29704520af4042833f01da06342f68d8b054a00dc14a874b226a310c03b46f980ee01fc01b919b1b620f541e586f8988b0ecc2188daf09ae36d22f6c3570109063619f80ed052e0af4042818d0bda310e048817d1bd20594030818902e63bac72281ff022e058c26382f909963bb48648ee303d21d068628c5a8bdb063419f80ed052e08a415e80850dee3b04028874118b239140ff81171886032407e8ee9188a064477583d500fe1b8c37590e90eb6097c88d82f90b820d4c34882e70d4a18f477790750bd9311607e8ee9022e01440b182f921924314375807700fe00f41ea8ee123823baa621c6f71d820144054471f836e1c7c14c4741831a0cfc37b8ec100a2311462180ed052e08a403082bd012237a4088920700721b8c37290e9227e1b34383825f22360a5414c85910d0a0a9c1998741035a02a43ca80fd1ca33ba42198ef0831b0cfc14b8085031a45240be8e509e5308c41284e5181da0eb48918dfa894b44d403d418d9ca2448c37b8c591c9606540c68f291bf6044490380390dca1c1c90080531e4212940994e51a2461bdc0fa8229057a45248c58dfb240e1b8c874825f05f247fa37bc0ed057a0a8c7c7433f852e08a404886f71ca20cfc6c582a501ce416a19fc165232e03840738c752296364419f90551ab1465e1148091232e469463a519782ca03fc8a59196a34b0a9482d4e518dee059472880c1198544ee89d874a9ca31bdc8b191491ca1458e07c916182ca41f237bc2970dee038407391631b1631d48b0804b218e466a8ccc361076d45860738229057a45846c882950e9644e412f82f923360cfc86a8d58a31f1a44361518b98b2392c19f8dc48def0a5c11482bd010a458c8cc8d8b19860a9414a874b22ea44e437b825f05f2463c8c58c591c8a07fc8d0c11702c5463e6c591cf231e37a28ccc229057a466463a82a5052a1d2c8ba90ff22721bdc12f82f92342435464f81e50226052a8d0cc752432463c6455199a0aa46628cfc73f0ebe0ca28ccc0ff232e012c873819323360a948cc519b98b235b28ccc229057a0a548ba86f718b237146b6803f039a02828cbc229232302441d6905b054a36428c7c03f0141458e14b9163009e452466180f721ce462e0c79180a2c7458c8a18cc2a25f0af48978294a30331647225163a2863946645833f2246334262dc43b0e01316618090c921a642fa14bc2971d8a316c7288c58a0eb02a40a080af01fa41d2728c2831df2012c72881652279394607881dd057a39446cd81cb04161cb4895911d054a3d8605080050529394607b902a8a731ef429c851c98b70a5c76280f11ca2339c62d805d01e2077415e809103060eb477c805122be381c8b1803d1e9602a407e8f5f1ec201fc8b8c6e30dd21bac3ca87310eb6084422e82e6a2c7017407882bd012201dc37186e90dd61e54398875b0152084417380fd08ba3d7a8afc1dd039200e438851578b6a092a883c41d01553d861ea83cb1ec23d947a990b9896216d481bc36907493e3e113803b052a466403b4e51852e3b14078914318b7366c0e582a5057a0244883800520b51d5e02082270142457c14a43ad81220a8c62d4297857a02141d68d9b054a039c14b8c5901fe415470381cd022200fc05086f30dde1c2489f8295044e3be402590e702ca04ba14bcd9b01ce0a9415e82971c0e073401f9106852f366c073905519ce00dc14b8165031a01dc72886e303ca044c385814a852f3e3c77c805503ea00dc02e80e7054a0af404882e3220e1d643ab8755226a44ac88e807700f6029414b818902e606b47b08e510f2a40dc22985031ebe041c1104f8f81ce0a940488c5b844e416a62cc28919cd18ce1b7836d0ce1150603b90cf217d0eb68a18ce705120eb48918ef8875b0cfc8c443458d22154c361433f857a0a8c022817f844e0a5412187370e95021604282f9067e01841d6817f1f1e3a647ba8c5918b63694163833103ce023c11482990e961d3488e913921de1dd413383450d0242e476981cb01ca06ec3a786fb0a820ab431991250d7542e67c7822910223854163833105f20a643a5913904be41548f44811839a435a0bfc17f06b91cf641285798fae15c222dc2bf04ee039c02082af220d05fe19f827d010a0cfc39e8e93075a367c18a80e71efa079c0478c4f18a20afc03082f922ae33dc01b817f0e764314874881122561bac38087551e0a01ec03b842b05ce44b40c4845b01463e147c184050af23186083848082ff3df46cf831519ee0afc17c825f04ca003c1128f05225a318407381e7011e0afc030817d02fe42e4903512d839a3186706818d2259204601b80e7218a1bac03d90e90eaa1cec39a912b057e0894157824510220b9430e838708c2103c22bc7a31049))) (q (q (ReplayFast.packedGroup 6 0x4424788417981fe04cc7ba8f39058a3a6462c8e5d03260c0c0bc83099b4a03a47d391d31f2a010c873804b1e2205fe154817e860704cc7ba8f391d32316472e819301fe0b140bc8da521ce0bee024804b1c2a3c4414bc1cd0ead063626b8faa82f304cc7ba8f391d3231643738e5c825f01140974133810a0a5c03082bf02f23a4c047827d0266063467b80ed030606240b9817d1d9a3e1472c8e0d229243546cf82f906220c2426380370982132c7c386711f0207a421d87010f2a3e2486286e304be01ec11283c71e0a3dfc02a85b1096218cc1d2418d82ca09f4749808f057e01840c68ecd01e207740bd818702de38347c28e59022e07fc0b184c709960be47c38f8108761c04862825f044a44f4782418da2c6367c07f816504fa063472c90ed01fe059417c91fd040f006c873418d82d641547064133852e05e413e8e93010a063476681dd026633dc1038d9f056300dc0e58710840f018415f808f04fa03c40ee91ef1cb2081c7c1845d2281081e8898f85098e3e1c218917a82673b3474981dd01e20afc19d8207237a39640ff8133067e072c22d8f0505624374111824885633a4c76680f1057e09f410391bd1cb207740e5820b0e5e1c2439690e50e661d6c17182b10c520be417d83028c53072c0c78e0d007e46ea181ce931d9a072c0ee8c4f18a2058c08681b7054f465c19a4133857e081c8de8e5903ba03c4047806102660c0c0c78e0d0392082c86e872b044a1e541538f04860703046cf41339b3e0afc13e8207237a39640ee80f1011e313c628833b05f603040c78e0d02220724105872f0e5a1ccc89c90e50eb6428417182e7066a186c3b487511f160adc0228132840f0774078870b0e56082c0e58199a286367a0c6c29702f209f474982bf0332038407a80e701da3e0c6cf8cf7008e081c0c690bf0e26431412f82250e8e3c120ccc08503ea0a5c0bc827d1d260afc0cc8cf723de39643148d9f006e01dc371878121d21bcc05e81e91f0e1bc40ca8f8519ee09f415f84d71f020f34181826100260eda181c3031f151bc613e8cf7006e01dc37190e90f020afc8f78e590de2006c0b184c709ae0be47c28f8104be0f3400983b48de309f467b803700ee1b8c87482bf23de396437891fb04bd1bce03082bf011e09f467b803700ee1b8c3ca91ef1cb21bcc7c3843f1f151bce26b8f81087a3e2a378ccf7006e01dc372870705f2058c86a810d1c1a0734097462982f20a5c749827d033218a21c1c311061219c2181c5c309ae3e02099c2fb06061cd43838061044a091c13086d10266162c1c185c3091e198e1b386628c5333dc22e92008b9f1654305445d811e018401a804f00a2014c03b8e0d1e0a3dfc3728111044a1c1c39a86d102660e0c123419982f23a4c3b98d9f067e0662220d11507750cfe01a8049009638347828111039a0abc050812f0e121bca0ccc1790ee6367c14b8e9323a2064c0cc8e591c1a00fc0e68111060242fc3868707025d0a9e77787471f05081e02380ff060206368638e5882f30a5c1148179054a039c048827d20b505e614b81791af609f41038165054e06340c180c119690a9e0b280f92292375c0be907d1969081e14b817904fa35ec042833f01e20eb474380510882076c05e81df03c638e47599143196a0a9c05480fd1d5e117410380af20be10140c88eb107aa01fc8c6846888bb045c22e81911d6215bc1ea8213226e01fa22ec163098e0be475890c90ade1cfc3988212854f09f411480f10122416c15382bf0676375c90386e321d244fc864829905f60cdc3b18c3f187a202a220c0f104fa0eb474380510122450c65a84411bae42dc07e8eaf1c46444c75a807700fe3ac401e83cb1d4e42e4755444181e20afc03092070dc61ba437587950e621d6c054821105ce03f422e8eae867f05e46bd8e7b052e09f43b98cb50dee448c743417981220a5c15f8061010a0cfc07881dd02f209f42208165030e05bc0bd8db31ada35640ff811702c6131c17c84cb1b6a43243a08dae888309f411480f10122464461c8c3703ba0afc030919b1cd231d43788d5900aa389c82f81911b66444c6d88441007a36b42e7807f0dc61bac8748db90f29173e02a83cd1b6e36bc2da9023206e173c2578f28888303c40ee91130452024482d82a7057e018403b86e30dca1ba437590e9227e1e54398875b22360a6410882e7035e15ac31486d10fb20ecc2204e6984fa466c11480f123220774102804b1c4e473c733c18f20bd389e13e80f1057e0184870820b0e5e1ccc89c8db98eb6446c17386291b7105e619f8297010a450c775818304fe02540ee80f10dee05e40278e27216e031406580fd1cd6444c71190d100ee01fc01e83cb1cce39a426384cb1fcd39a67fc84d71fc9399e7258e671cd239bc85c8e6c9cd739ac08b8fdb1fe6064482f4fdb84fe1bdc79380f11fee01dc03f803d079a3f6c7fa8fe30b6a0da482b9037006612bc1184ff781e2024415f80610dc61bac87487950eb6446c17386291fed38a61ea856f00fe44dc1064e2784fe3162711c0f101220afc030917082f309fc37b81dd01e2024415f806102f237ec02880a901fa38948898e2721a238a48b88e22a1a3024415f806121a13bae0ee80f101220afc030827d1dd605940c3816f02f634bc64f8c8b03fe045c0b184c705f2132c69890c90e82) (ReplayFast.packedGroup 6 0x3864202835f0262128c1c08fb500b20e9c2da8fc28667079c1bf82c50452452470c8111007201dc37186e5227e1c1c14c81ad025e448c78c420d810a03dc00a8741058a08a4048806107660ec414c86b106620ccc62f8dab006e01dc37186e50dd243a43ca912b0e0e1cc4864911b08560be434284911c32435476b81cb01460834202856708aa3ef424286491f8512468f1849087630b1404880610e96447489a91390df601dc03f911b085600f401b83b10b8236b48108dae8767021407b80150e8216441d98ed722be42dc70c43b3858a08a4048806122923864088803900ee1b8c87487950d9a446c1d98fb71f8a135c21f8fc08b230b14114809100c20cc414c874b223a457489a91390df6461c03b807f223610ac01e83b10b823c848108f24892304440e686cd0372028c0988591076612441c086628e830b14114874f1cc20cc414c874b226a461c03b8e4b006e1d023a7c2c523dd1d068ae8d6c802b02141aa80148e3f450c6bd471d8602052238dc3591cf51c2631e86348def18244dc4539803240aa247c5950b6d0d9e8de8dc482f309e4760411583ba0794722401581ee0b14114809100c2021400a810101f604140848cb51a1a330c63a837f1a5a0cc40e5871b0e3e0a640db820d0006447437786fb08aa028a00ac0f7058a08a40488085022a3a8465a81791cf607848a18d7b002a38e41b382fd04161ccc39887770686444475b4367839e375c0248e66802b450c6bd81791cf6078461f8c3d058a08a40488061060a14e46eb803f039e059c087870d0e26414400a912b0e0e447486286ff1ec2028c0988267055a0e04247859107660d9c3d24539809240aa0ddc73f031f41440a74179858a08a48a18d7b031e38e40c990671d0e0aa40bc418f860a07ac0c790551bad063e16282290122018401f810f02921c3438990510da2431437f835f04ce10ac1d985c107823aaa0bcc279052a0bf489d411581ee0b14114809100c202140bc870906fe1dcc0c78c2d185e34346618331215a1d3c38d8299022a0ab4106874d223a43bc37d880b0a7206ea0c7c2c50eae063c8ec8f18831f0b143ab8229102245dc38e8741031e419c37b8ec08ee7027416282290396473c6618ed700920cc414c874b21fe442c72291f1031e04e2384c2c5045230dc3b98d0d0662204438482988ee70b143ab877322123c623b9c229102245dc3b9819320ce41546fd4c37813a0b1411481cd186e343490c824786620a64123874c986f461482a8e188ee741546e247418dee37a238ec6f71c891c263a68c8b048f1dd412346f385fa4322229c06723ad05e60bc80f686ff079c0ee8ed682f30214162822902f236ac17dc33103ce0bf48904179a2ba450c6688d0d04f245a207bc0851d1a3cc40bc8ce701ee366c17d86f31d8a07741bf80e3006e0174047820b0e5e1cb4398913522563d9403c80a308a61bfc1648f6688a7101421584531ebe042432484828de702141ac82fa86ff072c1ac8ec485f705e467380f71b36038c7988e8d1e820b1c198837f0db20bec76246f181ba120236cc35b01090dfe07b8e8d1b3602140e5835b1d89091e87582f921aa479a07bc17919ce03dc042915d050e3be207bc08502f2339c74682471d8a0dfc36c803b01ed1b660ee8710836f0cc416391e3227e06dc007829886ff03ec0e490b71c0d06de19881e7036d091e04281791e623a3437a8ce722ba3be401d80fb058e0cc438e874b226a01f48c4871d0e961cdc01d822702221b64123837f0152014c7a54179810a3cc43788d9b1d1a1bcc0bc8ec48def0b1c19882fa8de7366c79890551c0e1bcc37ac3591e811bce4088223044e3be402582488de3021408090f682f305e407281cb03ba010415480a10dea1cc4105462985aa080c8e4433f8b36182a188c56f08d10c268f390ea85f70774904418d86c20ed20bfc03f02fd05e68ec8ef88267040483e40f7a2ba3be2042c1331e723a647ba8061058a023c04280f71a0247a40c1818902e605f47698fa91cba38548a490d51b4a0be426380e321923eac26590c503d2316c7cd40f782ca3ce40bc827901ed05e679c817901c205947ba82c5229a0c220bcc1651e723dd4162914d05f503de89e8f10810b04cc74c8f751e72021407b8d0123d2316472e83571da607740bc82b11b4905e607581dd011e0b1403081791f360cfc3ca86e300ee01fc8d383cb1f4d05e607581dd011e0b1403081791f4e469c03b8fad0dc606343ca417981d6077404782c500c241d43ca86e300fe0f542658fa881ef04cc79c8f75058a3a640bc8ed3062209e4788804b0e8e3e9c815808901ee36940e5907501e6077404780610f2a1e1439590ff041a46f42b78e5d032e3ea2188c13302f23b4c79c8f7504523a64047806118b2397418880e101ca03cc6d28fa7008e439c0c78e15022207243148f9b0de20114097870501561b3420e83611f2918a674c8ed31c2a07240888f75011e111431486f18e8e3c42314c229058a0184022812f0e0a43a4366911b06be116e2e083c086233ce474c8c591cba3b4c0ee808f0622063c0cb8e151f520724162806108b63e6c31487950e56083426b856b1f5518a67d6818d887e063222dc2c500c2436c19fc43d1f590c4679c8e99058a030417dcda505f60222181c20d014644ac396417982663ce407f817904f2)) (q (ReplayFast.packedGroup 6 0xb141148015010a011c05e807d196a0d6408a407d80fa375c0b581811c723ac42be903a808f021402282c50452011c05ed055017a32d208ac2c50452045205ec359048e3432023c085008a08a4030801502ca011c0cc8cb519160604697810523ee34c41ac81e9086202f46864199810a005402282c502ca419c0cc8dd702ff3a1c13c817f0e3d06660428015008a01f60b2906700fa0d6416281b3041606646d582971e3106661148279041901f60829160808f041416281651a5a38948338f2704f206040bf8ff31b621ce4023807c808b00540228ce70db2060c762413386ea0dcc33840f78f160ed2022c085002a05940809105008902f604882c70662438a05ac1012209011600a8e07008a05ec7624045810a00540b290671df2381c7468227008a366c40886f4808b05940994015810a03dc00a80b5008a066467b80eb01c63b346cf912706b209ec1128f7d05fa02f20ccc045002a1b6476680e5033101f620f80aa808b0054042804501d601f41ad8e7a80fb005402280e301d602d407b808500fa0c246c543678f92151a184c0b105f70d646d540b1850204c203ec01501c242dc00a804501ee021403e828105aa025407780eb045202c405a80e100c20d646f48ee9022200e48c081ff10463bc477185c322361cec36883611dc2014c88342b18c660e8203ec015008a03bc07580f7045202c405a8061010a1b6476b8de91dd20cc4088803905321d2c89a91390da645741af8ec104f601f488d83af0b823b8c156c4450781011600a80f7010a011465a82ad1d42450c6bd80e50e350ab68ec8e8705fa09e48e54045810a0d5402241b9892612ca097c12f01ca03cc6d8412f9b1603a47744083a2fa34ca022c01501ee011409781b90562020c63a80e5198506e602280f70452005405a8115009e05e6070902a810708a405a80e106620a643a6877501060c22097c04501ee08a400a80b520aa045617d8d0c808b03dc1148015016202d40708085022a06e40bc82ad0e92386476b811101e63ef48ec8f1904f2011c1148061008a04bc38280ab21d21b3420e911b06be3ed42e0901906c23eda156c2ad022242b4158cdab01ca3b5a156cde901ca35620bcc0f70452021400a80b5022a06e48a181790326419c0d9820b022242b413c8f18836704c470c8dab02fe3c62098c229026105e60bc81b301d239847de8c5904f21d1c78c41b99a1a435c64541b3845245dc0d941799b5645dc6b64115822a06e48e7915d041607240bc420b84f237ea0dcc115045230dc0dc820b18ea36ac8a3827900960832105d15d0dce09e466841b98452082c8a18dab037235b2105c2291a1a327c0dcc3312216454414c4115837208a40988114837306e461b914322d236aa0dcc2291a1a04c619882fd22760a6208ace1903923b5a00ac015010a03dc08a81311d260a040dc8d9f06b23b340ee82b083730a0474980fb08ba02a2098c115002a3a4c62780f7010a0b7c7be82cb03ce0a0417e91ef035e3964782813105960a0417e81af1e0a079c62782df022200e403b86e30dca478c895915d1b3e07340dc41319c1a04c46cf803700ee1b8c37291e321d244ac12f800f041606e605081b9201a028a105c1cb1d9a44b486a413185960a0417e8131035f08948c390cd04bd04560428355010a005467b80f7022a09e41054115802a021467b80f7035e005407b8e931efa0454782804b1b3e0bf41568ecd03961bda156d14720aa0c5470681cd1359082e8ec8f04835f3df408a8131a2ba3c1208ac2fd0596089405ed19f04bd005607b8085002a04c405e81151af60a0401b8c3f187a0cec162822900ee1b8c874913f21920a6414a82f1066e0ab48cb4115850202f408a83b301f6025416a82c521d2432488d8359060239ec71c81e3074e3acc2268eb70b863aaa08ac0fb012a0b541d982c5012201848748795219210ac18083a71c7102f614081af03d2077416280bd06b204546c58eed006e01dc37190e922363bc42e184d71dc502f60d7835901f602540f481dd017a0b5416281151dda019c1d38629089a3bc47748ee30b860f2c367911a835f0a041b382c5012201841ac8381021211540d780371b1636c48898db3098e1be46da86e308621e520d7c229058a0ec414c809100c201dc37186e921d21e54398911b1ca20ac41058db1035e3114366438185aa0b141c086e308aa0184048879508560e9c242c609112d1156162919b056211521c0c077070200f401b8dad22ae36da1c0d18700ee00dc6c8436786b20a0416a809501f60b14030809107021b8c3ca842b074e1c2c22a848522be0d9a242c0fb216d11568f78e44874f019c0ff80de87030a0407d838082630054098808501ee0e9c75082811af600dc03b86e321d21bca1d9c6e3230e457474343a79d420a0407d82fd21924314375838180ee00d4054437f8d22154c3634131802a03dc162809100c2021409880fb020a04241bf83811b563b5c7de803703960a0462c8e2900ee39847df86e3098e1e542188fc087030dfc162822906620a6414083b08263005407b828102610cce37687ad08dd08366c888111bf506ce6b688111b8906b610081628263005407b82c50452024403080850e8208340f3837f066636ac01b80770dc61b94874913f22561c1c8648299052a0be40d681b30552435405186cd1e32) (q (ReplayFast.packedGroup 6 0x11dc2124dd190f224341478d749b0b026c04b854d0a6135d604c8dd11aea072c0e68de09aeb374404a80991a9e07246c24d73812a026404b81b1013e3a046ba82a31ae53c46788887e91f7026c04c86150c3e23ea7b2c48d09513d8604d80971ec13a0e437884b025a22e2740c0950132025c6b78e81054a3a0a7b0c4950a653d7e249850709693ba677480cd004e058c75a88d0865f0a0403b86e90ebe0cba7a5c095012e39cc6e781cf1ae13d063d286df0c8130ee3588099012e0ce461d91969e631fcc3b44805900a1e9273ac7a50fc216a26e8c0950132025c6b98e75039e3742470c8e1067a247a793c90f067a236a792c6d30bf93c8612d8f329e33449435e48fb91fa173c47d4f1183622432782c50b1d813be604d80970936157429a4ef191461854466491b8136026430448ab9156246c30d88a89157183c30a88aa854f1ac41534eef843a3b02776c4ed1171235e27b88d69dd33ba445848df8136026430a861f11be2382775c48708493ba619188889dc314dc19e88269daf14ec28f4ed38136025c8b348df8b9e237a6bec1cf039235f2766c6df0f493b1639384a69d83154c2c04eb78ce61a7440b87dd0fb2196c2d54eb58d1614343524eb385ae08cc1374eb1a19e0522757c2d31d1929865308a53070e2912755c15b092612cc27084e3089a4082753c6ab0c2a18b43ec88371cc10a9e30a828f054d3a8611c823b0ce13a663df87d10ae53a4e04882bd0e013a36115826e9d0f10d41b283bd23720fa273dc43906ca170c1de4e6f8b860eea736c1131b6539ae04984370f2939a616581ef0f0905d60ba814e9ccf15a42a34e618d021af272ec10503ea037a72cc10503ee037a729c649088a120a728c2d1203d39167228d0905023cf2725c0ff2295391613e828919dd38e630b8d32906720cc40a4e0d80ce3832714c67f0d39102620484071aa9389e3218e238dbe207270cc7b30fe1082e10583b49c2b35740ba8d449c1b01ac2724e07820e03e46ad4dfb87960eea6f4c51b07c5375e3eb88249b8b17e431b4db981320b6406f4db78c0e418a6dac10f0226351a6d9c05f21f936c602c80329b5b1a5c3384295857a089c15182949b5703740658da5804609ba6cdc63f05cd32d62248cb49b23077c880814e9b170b4c1764d7b8f8a20f43e187f30c4a17ec32b86ba815703ec0554d6da00a1aea69ac2ff1ca534ce2c585aa9a63171c686c7e70fb520e63d988388d9b1a343664d01893614ba0a1c119037d04f60a1801b027933de31286bc998712542594cb586e20f021d4c5a90fbe1fc21cfc39f003e0ea264fc7a50dbe191a645c0fd0155317e1b583a098b717ac3544c598d161a92628c53b0ae5313e24a84b4988b0fcc0424c438f621f742d4865f094d30fe24a84b8987b165461cc3f30c0930de1cb84b8985f056c616c69909cd26b634c83189053124c25b4811a0120ada1b6c66b0b7216dc02c836d07411e0e24984b48ee70fcc2994757872e16f23a7c4770b0d1d2634c815b06311d0625487278f6e209238fc5950c091c6e1f9852c8e0f1c9c41247058fa215c237cc69902b6141c27046f7818e06fa37ac59900651bce24687c10f6612a2373c5990b2e00ca372c4950a591b660fd81be8da71fcc3d246d1824a06fa366c5eb0d45198e16c901e8b2316542dc4527a2aa1a72248c44708fa037a22ec48d0a45115616c914e888301843c49117218a1e140058260883b024c21c87948767025407c80de8763006c12443af80a602aa1d3c3ff08060dac2144381a2561e0a184c3b7238601ea17dc1f7020e471a14bc05f1052414c0a842478b361812106c03d078e0edc105d1c300f107060e08f9f07a63e4a0e0c3c7079a3e620ccc49b0a5905fe0fc811f037d04c629381c0822b1a4436240e385fe052205ec101016f013481540b58ce208c4019859704a102c62da83a2810b126c2a5852c8107058c26381a880fb0464038c1f1037d011e0748043081a0292022c1bf0386049c2964015810a0054022804719ee0d6c0c18ecc80df0bb406e8482808f0594080835b1d9a05ec8828e0c808b00540b28085008a011c07080b7010601bc03880eb01de038c03e8e7b1dd2362c04a80bd02e602c47228ed7022e0b541d381ff1de211140b18ee305f2170c22090c880fb01f46bd914902fa375a03ec07d229202c417d4083808e038400a816502fe020c65a8e7b01ca41f46bd408382fe011c0708045002a021405a81310332045416a80828333011c070801502ca4412098c13101c204be0b2808a816b05fc023801502ca021409780b5198603cc696412f825e03840b2907d026105fe0bf819920aa32d20bfc045058a00540b28085033232d46eb906702fd066602380e1008a0054042835902ca022c08a4047802a011c36c8199030639ea0ccc6d9008e011400a8199002a011402386d9030602c476b41b38b46484a0ccc2c50502060c62140bd82fa060c6f440b1850202f203ec359058a02c40be8e18808f01141628061012200540b2804700fa32d466181dd026204540c3816f1a5e327c08b81ff098e058c69882f90996348421d8701218a20ac69a4131998605ec645407d810a0404022801502ca441403e40bd858a04c203ec07d1cf605ec6eb407d82ca419c08082c522c2473c03e87571bf605ec760407d9ab205ec6c54047808a) (ReplayFast.packedGroup 6 0x3e2c7d4869f1f3213a40348067004a005c286850510b621a442888550d0215c43e7900521121aec19d8627063a219c42685eb108621841d2825b07120bfc7274f8b9f5213a428688630bd2179c83b8f8a9adb35b43e745798af242227d4c68b0d4515e62bc883c9f4f1a343514d0984ee34227cfc06b00d217827ccc50d1efe3e5645788490642221a7c5c85110ce216c4308f8510a93e261e38cee9f0f164c2ef4f85914a1c127bfc06900ce0d2c18a4f75803a09b27a5c6e90f0e0f2c1da800700f13cfe30185d89e230afc8604ef982e647b2778c6cf04c13bae1b083c507693b861128e5b859a0982252c4a50f55390602680888eff1dfc3cc4e31a09a0f02716c5d31d19374616d91ac9b970dac1fd4dc18aba0d4a6dec6930d89361684f826c8227079408981509aff017c0f687009af712741bc86709aeb046c00e81389acb0b141334c5f83d6054261dc7790c69247e7bf8634922b0e7402a85bc9217087c485491386960dfa3f9c17f09c11dae3b587c50a3d1f0e3f987c2921b0e9c212490b88f2160a484c96d13aa04b45a1490780d209bc01480de920b205c3ee85a8901f1abc17881b1101d240e34786c29203124c47ec6990ce1238630e88e091f70e2447cc58d0b5123be0ad869911c923b6349834b0d8d239624d852d196a139a470c3870b51235e24a857b0afa14bc03e8c4e917307d46dc47ef8c1e14ec45c865f0cb217ec3f786ba917314ec3078d7b10e922ce33d869c914b185c27588818712310a43ec5b90b6e016462f487b8c42027c43cc7a50f42105243bc69909b90ea630b86250b1a0ea42fd48758a761472439c183031215d2438c053015d0cfe04d8099067d21be2d285ee8d4b1f7c40145138a261a92436c6ad1236239a00ac0151165066e2fc8f3e802b005445e819b11a100560cd801511a1215e34786c4909f19dc178833d054d108612085ac802b41dc00a86b101a2030c427887b0d16316435184e9084221c4240442190ee19dc436887d0e7a21cc04d809500560064232845f110221d42f58420909f235c4278ee9019a030c01380191da63ad4110813b117206c448d88a4802b026c04b85370a62213c77480cd0186026c0158027003202644708015121221e448690771d6a173c48082210276215c47783a51216082409683891bc9005646b809b012e026400a80cd0186009c00c851b20ee3ad4110813b10de22e604b809511723d2c1808f751b79238634585f7114a41dc46b80cd0186009c00c809711c221b40d88eb5044204ec42390e711b60c047a548e185e23ad41478537019a030c0138019044204ec6ba887b10ee14ec33b88830d8e0cec15348a5819a030c0138019114a41dc75a82210276374246fc4610c81237604d80970a61236e71681831929235e06788a9805209b2438c09b012a00ac00c88a901a2030c04d80950bd63baa210c3a50841213e0cd88e511ae213c76988da909f213c43848d99bae15ca427c8dd019a030c0138019012e06c483b8eb511b2213c110813b041204b46e548d78336239445ec50918b1066e4588ee91146066c7b0886f117a0bc433986b1019e00a404b81b111ae1acc3b6833705fa0bfc1368e3091af128c04d80950c42187c47d8e5b084e0e5c48a419b9146066c774886f11ae0a3c30a82f10ce60254013801901320a9c61d88df05fe35a40e581cd1c82370410e813a91bf0bc430a828f187606c433982a7067a244c77c890891af066c46088a31dd221bc33986b10136025404c809711c224142e788d7120623e430f809f0d661db446f81b1120236142988ee1120d23864518ee910de19cc358809b012a025c48d88ed11fa188404f86b30eda237c7888d850a62247c470886a91db19fc3398e8111561f6440b869d09e223d246fc2f11aca0bfc19b46bda00a1af246bc09b0132173c04a802b003222a245ccd65060235c243fc7b7094d066e0cd886e90fb026c04c86150c3e21fc2e7887c8673188447d419b914619cc3588ee90672066c46f88d90d663d8439488db0362235c45c8567019a030c04b884f044208240e9816b1c5922e604a8099012e141c6bf8e95054a0aa474d8e8906b647640d3419b8672066c45c486b8a6e209a0cdcee911460ce433986b10336187c359876d05e23d844358337036222f2435cee911460ce4476833d06763d8419285671dd20344066809b013204542b2886b0a0e410430548ed8ce61ac40cd861f0d661db4178867f11da3d847788f110ffa0cdc48f8f2786760452778c61f05e20a3c1538c3b067606c408a8f2691db1ac430f880b0136025c482828f0b1a30ec36b81b1091614cc480419b8ace19cc06680c3012a026472d8ef1120a066c27b88ec9de33d8446682f10ace19cc06680c3012a026430a828f033630ec27b81b111dd245648189151ec21854147890b036230ea72dc09b0132173c461433991463ba419c84ed1cb5066e3588615232e066a72dc6730d6222c4461867f0c3e149a19cc4ed0ce61ac477886b30eda22c404c85670ce6033406180951f0a066e178828f054e0ce417f8d691cb6072c0e68e411b82066c1104f85813602642e788cc9de3026c04c85cf1de122a61d28426914f026c04c861d0c26229c2e788a89f07140c3c14f7f8f961c027becddd0396352a7bac1cf1c593d9e444824111853a0604d80951bc3))))) (q (q (q (ReplayFast.packedGroup 6 0x184c5685229813e489e41292258f46104a911c37906d609242de5221874216f290fd00f1165455e3db84ac9887310c8ab521d985a21dc0ad8516a43748541fe52198356340290bc5930bca16e290ac4430ca1484e22183fca4231c9c256520f86e211241fe520d8a762362905c6ad0b1a18442d5d0470b55482620b84430966125c24a8402a1c7438c27252078886121a344c6890bc5474606480cb23a148164bb83251615480e2018443085147fe1048dd6891315cc244869ca3b7026c25984b506d6476a8fdc6730cea2db203ec07d0b0147e63df8704a3eb0c9c4bb51f1805a42928f7c4650c8147b632b869ca3cf13c434e51e58d1613728f1c4510b05478613c85c6a3af1edc3f145238f86148a8e9c68f0bc5474614e80310805469e59f91a7168d2f4627684f117a1473e27684f11799472e1be85b6a393189c3fd51c383f2071a8e0c107090d469e8d38b4c9af735ec20145d98bce164c2ec46f389d61bcc8cd4fc38bce3f0a8ddc4651bad46e64008640a0ff179c83f51ad8d02189c35d51a796921fbc5a0519f88ca2ca22ecc6890bb12f56312862d17a946761658ef8a337123443a5191893e19c28c6c32315fd46261c48c43102d461607a8f8ea30313b4256517b864e28a28bbc5eb0b7145c611685bc97a72f4c5ec5163a0e22ca28b0c6730cee2d2a730c6271cc1364602f8d90a2bf1aac3ec9157902e22ca8aac32312bd4546102835ca29f03640df514d823205028a3c67b0cfe2c2a8a0c6b10d5a2c5289dcb7b225b28a4893c3231609449627584ed1659448635586ad16f9446e27684ef12e9444e8898b690c1e2daa889c6170c222de2058c0590161020e1008082a22303bc889430381ca0c0a2e2c6810b893d2e0778f4a9df30a0477c4fd781ea366a734c0611cd1399e2188e669d57141c755429783da0a5a36ec0ef0db93f162288fd69f7f01047e24fbd9f7a3efa3f7c6250fdd23ee30888fa9cdf10f47374e538212394a72ec2d51cb93bbe2858eeea20f04248be40e383d6038a149c2c705254236078908c906b10e441a4831886a20c2417c1ef105d20ae164882aa0fb016483e43e3885a0f8a882c19f20b53fd60fe8ff49ba307fc6e851018202362a0b3c05f02cd021e0808086a06f173481b48a78c42229a436c6b110d904c60fe8130a0230b5c80850fd8b863bc287bc4630ae143b635587a4a1c721dc86a50e18bce0cba86ec34b1b79436e120861f1a65435e1698272a1a308ac13850cd860242b2863c66f063542e6025916ca16f03f40564ef188423bc2856c22504f2097a6b2c2291ac942862ae8d0098f701540a04181830231ea7ebc3cb1fad2f5e5e9919d17ad2f4e313862517a5422634b85930bb127261c683891485271e0dd825e938b27144e4838d138d41f62da822d049941d624a852ea0d707f40a150678b3e00ca803c67b200e1aea1f1c363080e0f8a82fc23320d53c3e16582fd21f514ae093852b21493bde77b827f1e1d416e07f808aa0a7060c0758076a09b26ac4e0824113a938e604d806706260c2c84f867106f200ca698c58b1c72189c69850378cca19ac84f901985a609ba806c0530151372664781731b91402602690e69ff304040454e5b8b86396a7fbc48d094d0c0e01f83029cdb08947364dd79bae15d27fac52921493fce0ef80f11b653fbe82983bc9faf3f5c1e88fec9e1f09ec7874303839e0c0a7f2c5b71fc719ac25c4fe19c4619027edc021002e050428881389f8b0abc0524fc38b2616da236c6db08d9171631385c48f271e4c1eb4fc181da09fc15f87951b661b8c00180769f7f3f5c1e98fee9f7b0f1c1e68fe09f6f08a48604fb5858a446a0d7c27b035d3aae34c8eaa9f3f00441de4e6d84ee3c42727c17103be084270dc79107b934b61548cf298ef34b42058c769b131e1c88b90510f0a00240a54d798b1a18442d54d1f8cd619942714d099a1233ba3c9c793103d329e2fa85f30b2616f22f0c2cb234517762f086650bb931f66a481df1a8931a66348e79039a3622634c1cf039235e261bc493186d319e33d86ba90c70c141658d9090c31a3c7cf485b83ca39b242ac141034121464218c7f18ca072c63e4843908631a40e68ca69087073c0e48c668843004c0028308865f1a1c351402598b214147d480250042005c75a813e8277187c2104025865e393c62c813b004a005c4218e1b074a17ac286885a9087393c62c850d10a10cbe727813b00ce019442a884303420cbc45a813b00d601a4012801707960f447a483a50b6a0d6c7da8886865f00e4077869b065d210e7278843050204ec0358069004a005c42883cb07a2216c7a485eb0749215645a8e4f027601ac0348065004a005c75a885510b617a42f58863074a21841c48d1719c6170c68f4e4f8042005c0b29077027e393c7cc4e1b80d63edc1e583d11c353ede0358065190f32241e18c869f33019c0328f9890cf185c46c485b90b61194433420d86c208327dac06b00d201946728ef79dee0a1479b431d84ee09ec68240d781ae034c0358067063a15927d6c06b00ce124c271413b8276316218ec49b09c504ee0338065063a05942828e4f02763e666df8f9902f63eae0b78c7a9f33019c6df8065192f325c0b58c7e8277008400b813a9b7f060c0be81731b7d3e2e13390d302a1393e06980c5044121a61a9835c863b) (ReplayFast.packedGroup 6 0x1c7a4cdc99b18154c6690e866f25e948862cc922086f712741bd52af8d324aba96ccb411fee2d3a955c5b525b1466e955919aa5ff09241159098a3e34c4432842b3851e0aca8c8c54b1a013de650d84f714453c263588b1a95b71a548c847058fb214dc382445788be2b6c207865d08ad369e8f8829a9b43026c97f4d959b2a3de46d382a91e2936566ca82a3055e36826cacd95054a3c2298bcfc111f94c56168829e91fb126c47e5313a4460ff2988c2d10c0d4c3e2ca92171ca2181a986c2d105354ad606392b49ffb16542dc8ffd261701642db52b78bca1932117c66d045e4ada984c321161137266e4817d02d6328a983c1a702b607fc1a9530583f2047c0b1530389021942980c1fb21490ec601683b0a5ff0dac01952fd86d648541fd52fb8802165c1b585bca44300740189220a5f3052c0048794a5ef4b9c55452ef86ee0fea4cdc99b09ee4bba97ac15b213226b4979c2db04dd3e7622683c09f2f13a42724d039a063e5c1e38f9ca5e34a9c29952ef970e2e2c2768b90a5db294453f845f14b54bae34b8fc10ce10ae631082b8a5d3185476252118cee4842973cb19051e2dea972c4bd098a08c27ffc69923212b0656184ed15813ff62ca860b22e616e27e0c2f31f812b8e5658ae309d62b727e6c4cd098219c27e3cfff1f9a1ae47fe4fc185ea00ca5ffc44709012eee5ff898109f62eea5ffc4f509da26125e7c0611f812f0e22f857493172f3c4c58bc317fd2f863098fc697a31a6424f82f50ce12f165f08bd1178944960ad831498331a643378316981744945cb4be197c2302c2758c18a5c7058461652e18236047433852df96160c8c517451d8a76147296cc45f25b14b7629d908aa5b711945e48bb0a5b30e142758fdc87d7189483943a7884a0e9c1f59044a5af123495652d58d2a176a604c6ab0d5a3022713c6251c4e22ca969c241209146e63ee91b8a55b4ab44055259871204ea3e1c387027511c623c847101bd17ee92c8b008a4317ec3e18520a5a31a5433890678b3a419a330c6610a3d47d68fa8a2ea59f0c944b952cd8a6e1b0a84cc6992131482e312920aa597240c32686290c951bbe3bd86ee8ac7158c361520b8c3e19d43ec880b241620043f6864305464b2a5dbc38d07122eda35ec6bd0ffd1a9e28286a69f0b13ac7c24d6d9ada15ca965c58d0bf949c63569270a593090449b52c78d4a191a7c2c4651f094b1645291b8a587163c34286232583096c2e3445d88ba1f0c2fd52bf87c2103a915c505200121fe275887e95cb48ac57252bd8cea482a95dc38d1fee475c2d652b989c2138c2268564a56f16dc02c8248978713e45e152b581b61202959c4f3164547e640485709c47388c323451da3f21472958c2e10c854abe24e8670a34f2cc459f8b4707c2469a956c7bd0a3d422e1c2845f09d6422c7fb52ab8f821ecc7fb48098fae2022954c53724651f9e3f387fea54f112c1fe52a5a4fe388c84b528b845a4a2a2ddc5930b753f1e24683e115b713ac1c2845f094e103c3d087b4959b2b34310861315b52b365f1861515992fbe5f78fc715494a8e246851ea5431894320529f803a00c41d0529d8cb23b126d6c5931b5930463568c109daf123476b4bcf979e262a94dc4ed09e213d44c244dda0c613725e7c4ef09e62f3a91fc46518030b8464f4bc5980213dc5e25125973a13ac5c85025a1aa40925cac67d16ed26864d08b2d16ca13ac5a549a19342449491f49a1964613c45a0499b972a13c45c5498b9342262c275899a974319ec33f867d17414a6627d84f712c54a5e4b584fd16454a5633987d8a527163c31185fca5231abc3568b54a51f19fc2934fcb86422c127e4c2df06b93f1e3108b369db33b647e4856f1db93b662b585691db13b6e76d8fc70ada3f2a946c6af0d5a303a901d203084d4a2e168829ca5130e5c943c36b07f91fbe1f087ee95a72b4c30986150c1e2b525e4c46308be2f227f0cfe111652bb657686150c1e2bc2942d2850c26185456b528595de18845fb52838c4e41ca940c4930a0a12ca93fc6270c8149f6118824898231aac3578c10a4f713dc8af52558d5e49525fac3790b6d2bb6611861b15dd2b4e5698bf50c422bb293cc36b08012b4e30c861b15a5479624991e4a4ef13a425b52758412074a939c4f7165149c682388f8a3cb14148f2526f8d2e167c338526d81f61942934c66b0cce49a2898c0dd226149ae22f8570a01f403c34e526984d6178a293c6730a4d499e06d90a4a4cb164c2f285b6a4c713dc58e52618d2a19c292fc7f10fd2171a92ec49500b2015425c5171a2e20a72837d06f1165496e30f87d890ff0e2447c887f0fc54966192896ca4af0e341c48bb4a2e316648b852518886494292ac48d1d89494e51283231601494623b83fea49f04b44bb5157a2ae1f8a926c01d20f1492e3468316a493027c4ee524784b63c02922c6110c2a2a82921c67d160549062768b5e8deb16fc2dc839b0de948fe27b8b1ea47b1a5c18d50438a1a410a91dc49b10ed3b1633b8ec4a47311dc2c152378cee13c48af523588ee15fa87ad0f5155548ce34386c2a4630144057522f843a1602844c5eb0c95193e2f292170bba193c84490b0a457184491552238062007c911522d8b1e18b42fd4bef8c2a184c54c4413813e104a572cae50c3e18745694ae595ca18845f7522b8c2a)) (q (ReplayFast.packedGroup 6 0x2492020c2051f0612c42c08587095e0294072936b0ace06b4109872f0e5a445c89a912b0082152c80a40418962161c2c08117095e015c020813906ba0284084820109ae019c22384d902b63ba485e91a9006608c42418405072e028c8268037041d02861008067088e06dc83d40418962160408b84d700ce12bc02b809d06aa04e426c88db036e071c1a382db217a00cc1188041006e01dc77b937f01420f346ca40418082083e1078cd0808301048ef8d2d0141083e6638cdb1cf6333a0e3cec1260d06de0ad8014835b061c10285870b02045c10081650a96405476081ad0d32135c072808d038e060c2b38d251a5e018c1b28435196e07740db820f0e5e1cac88b8795077a18bc69f41b78ace0774107872b0f2a0aec0db8cf905c73a8414d41b7836e0b146888dd119d5090e2258dca814b02947c1411b86de0e8a052d377094603949b581cb014a0814258858106aa12bc02b856720d6046c26b81170272059427f8caf19664e0c45b84d911b632b4655825119520a0c12142518b6a0942121c2bd05c61d6439b8041044e090a655ccaf213e32ac13e89fa91b73a8483244ff8396039401b84ff079a3a5c14480770dd21bac398875b042202ec17182a5055e3a443318e8489ff00dc0e580e51d360a2403b86e90dd61cc43ad821101763a2208dd06b088e015c0e580e5040a069c46d8139005a046c8328cb1006e13fc74d8e9505120a9415e8077192b460c17144ff805e236c64a84ff209e38fa64ac10d01ca077c64a8e4e9963236c10281a7195e4e0c4a748dba6fa32dc0b68e3a814b128c9bb81cb26d608142b3835d02123e0c02b84b1095e1604223906b117a155465881e11aea22dc74f8139005a009c010810d022e41ec2418249080a02940b788da814b0394108872f0e5a43fc895814b014a38ba74fc447040a069c26b8eac9aeb042475c4cb1a0d632c475183cd1d3e3a9426b8369209e4d1c0d3811b1aea0c5417b4ead82123ab475cc64909060e5c2fa4e37a1fe038a64ac72f21fe052a45bceb9079a32ea3dcc28500ed13fe64a8e3b079a38da251c2051f0612c42c0805726d6159c83584a30396059409c811726fa22da251c0e526d608147c184b10b0241ac2b384a30f724dfc37487bb09fe072c9c047b981ca4dac0e582051f0612c42c0906b0ace128c65b938503c2084439787b909fd4e1e19d9150a70b32c41aa8caf152e4e0e15282af195a198c654538181ca32dc01b80790dd21bac398875b042202ec0f08ea306aa3a6c1448e8985c60a941578e950cc63a229bfc03700f14df60c28171192922de0728cb71c7600dc0ef816d116e08429bdc0c701b6120a9bcc443250d4dde102936ca6eb0bc419b537383fa06fa7d5c17b040a36fc7d5537180b200cc1ca8250a6df0c341ae536b840a4dac081936d8a06161a85dc2c321763f5a8dfcd511a960eb46a750bd806200bc17b86329f7f077c8df81489c6b024415e82a3217938ce1128260814b3efc0208e35014a46dc1548e32a6d7081480485112152161a76dc10301153b6676c8edaa6d308cc16b826ca6cf11041db9365801a004c8605363a06e3abc2de431187920c429b0c36b254d4d7e21f84330ae1144e3458512a6bb056c0d3535b885a11aa128c05904a14d662ce83bf0bbd3ade33a8eb70cae19542d553578cd614bc2998379254d4d5634886c30aba112c1fd51b98c4a46e46bc53538b36176a9a8c15b03494d3e90a8604842b08549a6c34906b920ee3f5883a8f271e4c34e44dda08a13729a5c0591b414d262ae8198a3ff1ac48ff4a578c32295a8e2c0f523891bf602e86fca68f174c8105345845609b29a1c43b1dd5471e08180650406471a9a0c09905ae037a99fc43506ca0ed211dc29f053608ec302533d823e3fd299dc1ed02a14ce6081857717fd4cde2ca8606a58b119430b92c4a2a71ec43c6513781da01ea7efc43d044a1c3a462c3df0c0922fe0348067062922de89b8078916b0f1c7ef40178d16233c00b86950d3222fc0338065118a22dc2838e0d0a6e069c10288b5117713dc8a99096916f22bc1928848802f1a2c45f806700ca008400b88bb119e22dc2769337109204fc6e4533780ce01940108017266d22ee34588cf098a1a4434a8699115e22fc46288d309d2034c03380650042005c1928849212e207c3eb8141034208142b9853b117606fc6805337828206928bfc5371065343633686650635172668685c89a631a046984fd785863f5a350c68b0d4123e630888f89f7f039c7df511f859e45fa433c67510cd218e0308862a1f3017c87c42918522447a6c4c05f1b1144562e18e7b222a0992387c5c30e1e396a99ac3d1007a01e27a5c73f0dd201dc0028260841705b47a583cb20a2208400880030415216e047885aa667012c847525b8cea496a350c5090d414cc648188570bca18a4326532fa596215a996d07b0ca11c96246812d09521c9484a532b869e0d3406f53298a2248ba8e7c54b17fb473c5df84f717f920ce41988b2a64f259c1938a1ea64b14ec3fc53238c0e40442f14fbd812a026c2134d3d9f7a34f2990ccb5055a107a98fc15f09c63e742704fff9f823ffa46ec097013603348f988dca63b19bc4d648f38cce19a4094485f8b2e0e542db485390be13dc27d885290bf217c27e88f289571234255531b8a6e1602605c59510fa) (ReplayFast.packedGroup 6 0x1ce46a4856d03c60f0c6aa804d01e61cac04493c182ca08429dfc1971ab90b966a8828501ea0b0c31f8eb305ca0a8c6a753bd8046032c01883c1273b174c6b0537f88764e746af4f9fa77a35149df8d5120b605947cf8d4d033e357421e80ff016e35541e28eeb0f0e445c82887ab26fe0be417f8d5305b63dd29bfc065029a053c6da81db03d607b404b8d531abe0b6c8e380df1ab6112c9bf91c49f3f0b0c21e93ab0b860c04132873f0e8641443c58f9f02994efe21e80bd1aaa44146ae8eeb0f0e1e2482890c520b605949df8d4d059a170c1808267001e05329dfc0ff277e0be492653bf829e07ac9da53bd81fe064c04553bb9ff235429dcd1a91a9a3f7427f53b781de01ea9dac3591aa540a6814933e8e730f2c1e483c318ca357439c8d54a7670a8c13b82e4a7630f2c21e83ba9eeb3dd4815524da49a40aa9d7c16f217d14ae17c834906b2352429581df02de36d40a453ad86c602dc6aa4fb781223eda913c4c71a893a960c18ef91a8a3a9417e8d53275a023c9138d46a75b1e5486086e3000a414a752c26521f643a40008ea4a75709dc13f8d4b18ca4ea69d187471ab54e8e13e93a3274a4e9e3ac8fd6a74b170c21e911722720edc0098e5aa7474e84632804b059a170c1e480891aba065c6a283011fae417413253a181ea0b3413f939f8796328a9bcc41726f1201e13b82a3100d4e7621a842f1ab2356c04d91c6a737105c6aa53998a52418a9cbc2bf218239b41148d4b0cc6353a9cac635080a17dc1fe539383de079c6af85291a8d4e466a2933d89ae357a913c11f0db1468e6a28e1523453e3e0ef81dd1a8e4cf46a240b186c23554006835f1ac20b0c31f80f5085e018c38187011f1e1de48ba8405244e18d42e18d4d0162352c14a938fa022353a9c6c2851a95489e1b28361186230cc3099226a71707fc9c58163098e006c6ae83c9079a356c80b8c64a7174e2463281971aba0f241e28d5b215235529c4c3cd2537131c6ae4fdda3b2392613c8d4a8fef0b3c21983c109ae132c2e08d5f1aba1ae40f786391cce1f243fb4d1b8b860d8421e83bc9777037c36184470ca126564ca8d1b07963f724cac3c3078e34da4c5c98b17764a6c27e84f71329132626484bf0ce135ae26784d5213d359e6b382a9054635aa6b3cd67054a3922456c8ad1c16353c1578df2915b35cc4568d5101da46fa9c2cfc113594e0e0b0869909c14e064a789c1025a2a6a712d37f1c4a102c6ad537f881a101c6ac44a581de1294983537d83be053a9bbc42f0ade0f242375373803e0f022abc5570d854dae21f8794a6b7101c98385f90f521e5c1f25331850201fa988c05702814c1e203935aa1e710fc8794dc585923712963cf01050e33ba927d24f13bd4b06117824a91bb159446e80dea4e34c443264ba78d561ac45d34fbd8cea1f626dfc61d157d20e641c8ff6992f36fc7d58c969a3b0f2c1e18d1c9efb21f41cf4e71892649826eec21d06b9373635886ad11cd360e23185749127225c8958892914f0e5c7de43398672229c54c4d8190ae0d5432648dd81a223726b9c2a9054a37d248bc6170c1e245c895891c99e3027c20a4c6f9efa3732636cd811ce207346ee4c6b839a360a634c249242d243e90b88ff803200a4124470f98d21c3a474cc6d115b22b463582a318dd22b615282a91995220e474890f11fe22b46b988828a73030c29c4cdd99ba17e467851df8926140c2714cc98b820ef2445c897110a0a3c4454c6d98da33241578cf2a30700bc17b4fe3872e3f8c3ab44a1805e1284807c53326e614b247cd00f11f1454e214842506fa0f7c1d4512b8132026c2e750fd8aba463a402c673100942ee75990370c0d41ce1808fbea0d715b40f182109fff0fbc3024f3d82fa0a1c49b4ee995f60c8c50f4ec194462d741208a9e9d73259c27889629d5b13c427a89629d4b1b8c03b4ea38b1639d210bc2170aaa160274fc61124e13a6e23d839e8bff03d485d45238d2e0c7a290c52107c217fc32f85228a43184c1f085209d2b1a0c355833d1e313a4634292c098cf17ac8448c670c993a2686b864c9d0b131c18a4e77848235e2727c2db1b0938fe24a84b51c7714cc835852c809f013c0574e2f872e12ca6efcfff006537562f293310c9516b630b828705124b1c2d64c43870a18746214dcf89364bba1ebc3d722a63fda684cdcf1a1233626e7cdcf04fe09ec78b4dcf9e020a1479e4d8780ba03b415e86fe9aef06dc1428c949aeb124c34c815b09c5319e919862921091dfe29d8c66871f0d8c1f2877f071d322e0288c8a8df3124c37c4d2d9f06140c688c0570965336e19e82f10669334633b8966996f166c303411d823204742974cb18c4e1a048394caf88ee107a656c1cf039235c2655c2cb04c932a616d826c994710f487e48f583c203cc38148b7916e09e41418f3c916f3c5c13e8f00915315fc08385808f7319dc3ec47378e6e07340e48d868e6f35dc0e78e768e1f1c3c6ab462f8c5e3532396cdd303963792387cde703963752317cdcf0396377a27fcd551a9a355c21e822506c20f1438744af84822db2251c4f114350dbe025927c8427186c64f420f8bf223d20e3c8a901bd06de01d87b8814300ec03c4041a6d63e0c2588041014205bc0c181871945029613f8f4a814308149b580a51f06010405041ad805a4192050c4b1034e))) (q (q (ReplayFast.packedGroup 6 0x80c6a490f31abd1dde8158c6486870b246b143138eee447a098c1310fee356a098c0bd1aaa0c4c18590370ce203d46a4830d1aa64f8c17c80f30686174c09883c31aad0d0e16991cd04dd04c62e085d31aae358c031842f06c20b3c1db8787222e1dd43c28343011e1ae46a381311abd3e2e7578f11850e352a229c10508a53a4e077818320d538d63b08d53085e063c6a682db0b8236942e0818f1a9a03d46a480f303be018c0808d511c6a3acc6a7418f831e36de2e18d62831f0894131818f0e7d0ca64e380f51a9205bc0ef8329029d22e616d810301ea35240ef90a9205622e46aa49c78ec2354c07a8d4902de077c13c82831a9a354405e82db020249348158d5526fe0be445cc01d06c209bc2e08fef029d14ae81b830f060e19c405e8d5506c20b6c9bf80f51a920c441e18d59076e1e1c828852a8ec303d46a4816f03be018c17f88b91ab610bc0798d7f1a9a1d841418d51017a0404169902b1aaa00741b083c304de17041db8d630f0e1e2c1679051138e23d23b0c0f51a9205bc17f8db706531c4c3b083289b6f03d49be8d48831f03d46a4816f03be063a6bfc2ff044a09e4165825f182b1cfc89c90510f0a271e004814891730bfc07a8d4902de077c4148d4d044a09e416589c6905303d419d8d6106ba1fde324910084ab0bfc6a240f581ea3582122c359224903d612280ff01ea35349e5801f205503d607a8d5304aa03fc88280b7011640ac6ae8d5502ca064c9e78d45062a0c140f58d6314660f3c8668d5a840f42b46a540f581ea081a3d6ccb51ab11cd61e083691aa914f61a186b91ac509166ab8f9f1ac5081e03280ff1172353c16291091a9608940459105016e40ac0c98d55003200d46a28e5d060209e46a8825f05461cec5008735048a20a41c48a0481eb03d46a685d31b5503d62248d59088a356c226842b1ac603d46a88087017a4f3c9e940f5859a03fc8848d4b044a09540308d590126357c6ad827d01ea18fc3fb8d550812081c12f873b0e8644e43cb87ad0f0a0f8c29e903c8fef352c112825501fe40240c982071a8a097c8628d7e840f0be407f8d4d060235148fe8193040d052e6b1863f086603d42e082bb01ba1fdc6a2805f03d62ffc6a682d70baa353c74987cb0c6a18e42fc86b91ab2357c6db84c302952ffe0f5805f060a247c3c291332272003c133491f8012002c7c548078c7e03d415d82db05b235346a793a32756352c7da905d27651fde1df87f68c6302441148e6d1e22352c13f910918c9052e1df828d09c6358c2e080910576032426b854b0a5235146a3805f03ca044c6a8814b17fe4a9c6ad85f70c7e03d448f414b8b8214a46a381131aa207946da8c4f0a32357404882bb019210143188d5b206640044c581651fe6052c6a4870d21ca06f419883571aa5044e15d82d305aa35346a98229060a044a318c1e500be18fc07a863108da13e442d411384ce434c08946318c7e4612271cd63019210cc21e843f0872356c6ab8d5f1ab2130c6ae8cb70986418c3c1854b0aba40cc8008bc50c62473c5ed8c1509d6301a06acd4503da357c0f28d470b8208a46ae93df1aa60b546a88d630d2a037406a80cf09c60efc71993991ab217e44038d4b046200cc09293e9a09e35829efc2bb019207ac18282670e7e41440a7817502ca439c6324e33851a32da050c5c11aba0aec026805918ca352c70a80ef07aa028437190e927be353c16b8d4d04f638ca9efcd4b0b824f7c6a682d31aa24f9e151828514014f9631e863f090e356a9f1c1df03c24f866a2830d1aa54f7e11382c504f609829eec1091ab610bc218933d1aad4f560808c65020a35240848d5b01c203249ea8d4d27ba4f6c13753dd81c2040463281051a924f546a680c927be355c9ee826ea7bf04146a4810118ca04246ad80e104154f7601880cb07814f6e21784311aae35ac6af53d583be0b1477c51d182ca05b4841c1631a8913560358131089a080c6dc93d51ab214a48e884d5214a180c84153d5889a080c6dc93d527b3130c6ae53d78bee0a729eac0e100be10b404986ff0e6205c42b78210a7a744146aa842308123574521c3cf1485433616693d30e8e43346a553d38e7e4144180814ea7a3003c1304e498206442472453cf8096392297cc7ab0f4e43fc97c53cda21240ac6a5801f279609e46a653cb8ba636ac1e053c980ca040406f53af85f20c349d78d44a78f0f2c1e68d5b0aee35728eac05923a943ae0f082c10f290b1e0f08091058e1bfc3ba90eb278706fc6a34ff581220b1c3c24db19fea351a319c6331b614c1e03481b700ee352c01a822b007a00cc3198d54a537062494d431180c610b404980f306220f0c1e493c31aaa35746af804d017a35449e290290f0a1e5488b872b0eaa4f1c9e0846505ce09f41418d4d244f352c8eac5b523a940a60ef9226862303cc031842d01260c446a893c527921eac3c281e303be357c6a2901926ee4a6a80cc63f1ac50c46079842d017a10247fc901903be35140cb8d5d20520c4280cc0bd1aaa0404079836500c610b40499019076e445c3d58785260e0aec31e82eca03311441ef80bd0846102408085c1221240ac5218d4b003a09e480c8d4ca793445c99f53c78986355c7208d5507864cfa9e1c0930786355405e8d51278a1ce46a480f3085e018c0f1879527854f161618d62a787) (ReplayFast.packedGroup 6 0x81c6ad80ef05962ffa05cc2071ab603bc0088d4d011e02e46a381f903f635145ff8d5283e3132c6a240f3840e356c07780111a9a076c07a81f303ea31946a2919d1aa503be07780f3055504be2e0812f18ca03d46a4818f1aae081c6ad80111a9a036c06383c1196a007c1b483731ab2108c8738093081205940ac8d4510c6354c0fd82031a8e14d46af851b176104be2e0818f1aae00446a681db01b604bc1e08cb506d235646aa8093007a0a0437e412f80223534165825d04b2354c3a58829025d063e0088d4d031e35140ff8d530596081c6ad81f31a9203cc0f88c65079610bc6db863985023bc20f8c0111a9a01841038d5b031e35140f98d4901e610bc0fc8d47011e076c0ff8d5305961e1488b80c703e2065c873804d1aaa06361e1818c83e3081c6ad818f1a8a07cc6a482011abe15b46ae858503e20f240ac898483e335740c790f31a89063e1038d5b03e23524079842f0c72354c0fd8d47031e05bc42d418f8022353415f8d51040e356c0f88d49085e03cc1058c65002235348ec8d4b04f20c040c74639840e356c0f88d49085e03cc1058c65018e44243b08d4a83e3081c6ad842f0022353407a81f103ea31946a38d5301de20b2103c2071ac117868ec8d4a840f178463280f51a9200446a686391aa20afc07882068c73031c06c917c840f178463287471a9603d46a480111a9a081c0b78d4503fe07e410088b91aa6351c6af9139011e05d47344207802235344d78d5f02ea1c7404780091a8e07e40fd8d451aa618e41828206935f26bc1008d44935f07f46a382031aa600446a683052216081e86980111a9a17846328747040d1c762f08c650e8e352c0088d4d00c2076c37f870120a2431445c871d1a8922e60088d4d03fe354c17e90ac8e3b178463287471a9600446a6806103b618e46da81fb1afe354a31cc0111a9a076c38e45e1802235342f08d5303fe07ec3a58d451a8e18e482891bc8c7335842f08d530406357c0fd81f51a9203ac0ba8d47011e00446a6806103b61bfc0088d4d01b20afc45c45e19ac200446a681db01b6031c16585e11a8a07e410081f31a8e357c6a4808f01d626bc31c8d510c9230c439582110ace121a618c0111a9a01840ed81750f2918e64d785e11a8a07cc6a480eb03f2351c04782011abe00446a681db01b6031c13f86390422159c24380111a9a0b2c03081db0c7a42346b1936b0ea918e64d785e11a8a07cc6a480eb03f2351c04782011abe00446a682cb00c2076c39587310f2a3d2c21d85c10c72355a4d7d0330bc340f40088d4d050200446a68d6103b603642f080ed1173441c6a84829a19e01fa3a5c1f503fe35240b68d448c7310dc3d642bd81e203b4155cd4901ea31920aec2bd054645aa0abcd552046355a097c1f503fe07ec6a48f9f1a89034e07682c1004735dc151938e8023008c0088c65025e055c063808a8023008c0f98d490306034c01181f31a9203ac02e82011abe07fc6a9801103b601dc89a815d26d2353c7fa8175887e358a0aec1610045034e01180d901a6033401d803d1a963554115826f04da1a5c185815d0c65008e0088d451ac60aac011817485570aac6b0812f1ac6351406380d90e96355c31c85c11b491d2e06c93bd03b3174c13741759a8a00440ed80d918ca40f40ec80eb105235740ba90510dd201fc03b83cd007635846ab8e2d1a950c4e0b98c648557351407a816f1a9107666a481f51aa607dc6af81f11a8e03640ec826d05f2358c85f83130e2507666a481f51aa607c46da8d47002230c46198223045608cc6a58d4f066226bc0ec87290d660aac1498e370e9520a66b18c6502da03ac00881db0fee008c4148001000600ec87c8d4b05860b246a88e511a9d20a60b68011004603ac0ed882900ee00247584829a07a017400881db01d6008c2a090f11a8e0b3c0fd8d528ba3068c045412f818e03647ba401183b6031c06c812f1a8a07fc10081f31aa6357c6a485d1002220a4139826d003a439c0cb8d5d0ad6358c6b0843f0d7202dc2e98d5520d6355a414c5d1002204bc6a280c702ae439c0258d4b050635840988d508ba3031c0b285d118ca439c0258d4b05064eea2e8d033025f17440978c6502e600422e8c0c701b209b400e85d102ca439c81e8c648ba30364136801d018e40ac008412f8ba217040638d610ba6358c6ab812f0c7310f406380b71aaa0be407a8d490c72356c45c88291aa518e621e836101e60f0c7f983b71aa61e1c0fd820320a236d499d8d5e8ba3031c06c8da480e710f46b1401181b231940088e8d1e2100466b08c6500ba076c06380d90b82174c2e88d631aae10f40088d4503fe07e410081f31aa6351c6af8d49059e1ae404780eb041a1bec3808d55223a1f2c31c863d00e609b49b482231a9e0a4c17082ed1aa101ce06980cd04d60a1c185815d0c66352a008cd611ac6174c6ab843d18ca004463280d904da08ac78840119aae358c2e081db05f2053c38a878b07760ef4039800d002243e416783491aa543ce0f981871a9141ae9a1854720bb1f243c3503d830635240f981731a8940ce6a281f32013060c6a447f7887a10fc6ab84c31abd008e17c80c701b209b49b4822b1a9e352c04882c920121fdc0118c64a0130bfc6a94ff383b60b3c21e8fef9b123644048800d1a9e0ef42e08eb29f3f1dc46a347f783ea)) (q (ReplayFast.packedGroup 6 0x112422584431aae357c6ad85c31026004c1b08e5b1aaa4eac6a880bd04b23192409c42b01960edc40983c918ca4efc873429d823e351c2eb8d4d005a0a741f4cd591ac610ac04781ad00c21c0c3cd8785222e1c043e585f70e3e0fa428d8d5f089a111c6ab8d5b0b860d9431a83b708c20f921f4c42b005e006c1f483e706c610141d18d548f9b14bc20147a989ae355a149c11f1a8e175c6a68021004e00446b1829301c203bc06f8d5b088a111c2218d571abe356428d8e7b20ba20ba149cd63023e351c0f385d71a9a018404781ad05261d3438086ff0f0a43143e491170f52355c2e183bd002646d23d4c11f1a8e079c01784d70996357c6ae86b91cce0ab46ad46fba3b23192149c6950b82358c08f8d4703ce0cec2eb8d4d00c2023c0918121035a0434017801b005a19c42cd8593053a353c11483310df60a4c14c85f91ab21d3437f8fb721de06f412685191a9641141208d5f0d961ae45d6474d8242047c21f843d1abe41a46ab46fb811e06b4086874d223a43bc37d81bd087a10e428c8d5720c635622ebc15f0f5117562ea85d70ce11ea60918121005a09d434a86710f4f17346b041ad835a358a36dce8d1a9506b636d81ad057600b43d3824704dd1e9e0d682bb005a09b436d82c91a9e180c5e846db835a358c164905f1a9d06b66a682cb1aa60b140d68d4e8a8735ac6af8235046e13246ae8233006200741e08d631a9e0b2404880ef019611246ac860d0bf21ddc2b4843300ba0f545e68345010a2f5c5ee8bc708de150c36d474b85e649a4937473f886610f421c8d5b1aae356404d88228e3b04340df8db48a8b03bc03c83cb07aa355c6b08d5d206e132227fc433059e1e1226ac061012203bc14082fd219244e47348ff51abe07ac6a284c72536464c6ae432984fe44da0bccd4d044a355c72d8743227243143c5843d059a170c0b2806101ea352468d83bd07763554006804d02f2357c0fa8d5b01de0f2438090291ab905e607a8d4903c605e43c2413181ea3524084808b02ca07d46af81e3002214e46b1843f205602f46aa87471a9619242e081311a9a089416683291aae208c80993cf05aa159c1308d530e7e1ae41b343299c92396c3a1878b1a3504c6084902b003e1d1c6a5924d27960be40988d57065235121f1c0eb030a01e2155c43d00c60b2404882ab03de0dce12c8d5285570f2c077843d00c60b2404887950dc60aac1b985c31a9a3abc6a5803b1f1601ea1b9c091059210f403180ef0e061e2c6fd42ab80c603bc381878b0796098e2e083ba84bb03bc03180f5017a35246aa81e30786446212cc0ef06b235240f190d91d2507e60fc82078506352a0fcd10901923a3413e8d4c83eb04bc6ab80f51a92111c08181f51aba40a42bb84871ac21d1c3248d4b1aa20a0c07a8d490c9235440788d63058610f43a38d4b0c7a040c0318065002207e46a693411a9e0244151912883f319246a88d6305861d1c6a5810303f107d60818447025e355c00887471a9607d46a880bd0a7235548d48361078a35346b18e491fbd07d685481f483f303d46a4822501e201940088e5b0e7e44e4398875902ba0b9c6a793e51b72159c6a981e1042107d60978d571aaa0f143a38d4b0206111c0328011050607d49a08d4f054628020fac4ff1ac504be07a812f003e0da41b881f9202e07d426b81a283f3007c0438d51278a03d46a480f106e2356404983691aaa00bc6ad84231c4a10b42618d5d0ade0f3c23488eb0f521e9c3cb879521d60f8c0ee8d530a324c046a341f5884e4ce2097cf9d025e063e9ce8d4c825f113426b8d45099e3e742e080f51a920194008812f1ab607d40778d610b96413c6b182cd10b62ffc0c78d471aa64f3c04b812520564bac85280c91b81063e7ce85c109ae35140ef818f1aa603bc7db885b1a9e13546a341f5825e076e6ad81bb8866358a0c7c305037632aa097c4d70172358a079d0c51ac902e607a8d491a8a077c866401183b600446a682071ab603bc079812f18ca03d46a480b91abe080410181fd1a8a354c6a38db505960c14047818f21f211647df418f8172357c1008d45025e319407a8d49031e355c0b893d8817304bc63282071ab603bc0c78d57002235340ed80db018e10c40fa81652296439c6a5801f0782170405c8e6d277507d61038d5b025e319407a8d490ada10c407780111a9a01840ed81f51a8a07fc0fc8d531a8e0b2c047917883eb081c6ad8431025e319407a8d4901de063c6ab80111a9a09640fd8d5305960c140fa85c1196a35640498d9084b300446a6812f18ca096415f8d5123b2352c1128d47040e356c07a8d490ada10c40c78d5703b60c048de82790e261c5486287cd04c6170465a8d590a36151212ccd47011e36d41038d5b086203bc0088d4d03b60c0487c412f81e6081c6ad80ef031e355c0088d4d01b60f541e88d5d1aaa408426185c10996357c6b18d4502ea40f41668bff10b6354c0fd8d4681e7081c6ad80f30862357c0c78d5727b200446a682071ab603cc2188d5f0406354c1008d45060a07dc6a481fd1b6a03bc2b781711f7d03ce1038d5b01de03cc6a4812f1aa607fc6a2816f0406357c2b681fb1b6a00448398d4c825f081c6ad80ef025e02e40798d49031e355c0088d4d00c2076c16586ff0e6207d46a282011abe15b410884cb21e635720fac0111a9a) (q (ReplayFast.packedGroup 6 0x4846a281e5035a023c02f87030f161c04862818f1a9a170c08690f921f6099c9d58013044a35441db8d4b00ea1bea14bc14d1aae04846a2810d0042009c00880e101de037c6ad84470886357c14b8d58862701cc6ab418f83560484016818f05b609b417a849f0251063e09081ab11e600b40c782bd1aa241e417a8318831f04846a28d531ac606f40a68d57087a07940d6808f021a44ca0a6c313029a063a31dc4451ab518e609083011a8918a616a82d91aa2353c15e827f1f6d05360908d45060205322eec2811a99175e6a98db91a9d0d060908d450042009c0088340862700bc18983c0868318a40848d5323520c146a64313829a0be40908d45005a037413a81e7860235320a6c14d089a357c0908d45085607b42228d5b01de04340d684491ab2024c87c81650196006c8738312829b006c1a08d5b029a4074632414d83ce3544017849f078204846a2810d029a130c6af81ed02a241440b982bd0b8204846a281ad014a35342ea81251ac6351c21f885a829b079c6a882bd005e0f042e0849f20ae04840d684e11c2a053482880a5031d079e1a08d5b005e0f0401080270022079c0848823236e138a1a0c02f078217040908d45035a03bc2eb8d5f0986357431c8c650bba053470a83d51aa21c4c8288341218a1ba46a68079000a099a31cc0f5025e05c46a445dd8bae357c2618d5d024206b40a6871320a2385486283d50dd2116c1498d4c8baf03bc01783c10b82127c0908d45035a04340f684312266023c48f8d471a9a04942ea445b857a4cd46aa93471ac10d0600881e705a60a7639f8d62852709fc194800504bd05360908d45021a130c70a814c83cf04846a2810d005e079c16982d505a235346a98d4f0782170462f8255a1a635920f3c1211a8a06b4086802f0042009c00880df279203840828c651a9205b40ef90f9011e351c092812727d106f60908254824717541e041219ac60a4c0908d5105aa0b441698d531a9e3534091873b037a170417e8d64837b048c39d8293024235441698d4d05aa354c1688d4f037a355c17e882a837b0a4c06e8f628247047c6a382930242354416a8d5305a2353c19882d31a9a08a40f380dd035a0434017911d21ca0a640de85f70bf214642018d588243048c090802d053a35341a08d570baa057c1384341821a047c6a38293053a353416d8d5305ae353c19881e7057a023c0d6845b18ca017421e86ff21de06f428c877505120b7c1a085ff0d6a1ae46ad835d2036357a22dc293053a353416d80f51f910a7614980c900360a7413f8776853b0af414e8d5f087e116a2a4c2bd0b8639b49d48d4a88b7079c030811f1a8e023c0d68785222e1c04862845b1aae170c72d80130779116e14980dd0246048401793e887d346cc37e85c1007a1cd214ec29d087a1ea214ec061057a079c149811f1a8e023c0d68701218a0a746a981e7023e351c04784d71aae170c787429d85b2353c1148e5b0f51079e14980dd023e351c0d68021004e02cc0f481dd03ce357c6a48d5301ea397416d8d6318ca35446a6827f09ae355c9c48ca28527047c6a385491aae0a4c0f4933c8527009c0108011053a037c2ee8d491c0e358c2298d5108660fa407082931aa6175c6a6811f1a8e023c22d93968bbb358c3a6811f1a8e077422d8d6307d2009c0108011053a037c07085d71a9a018404781ad005a1c043e585dd1f6e20ba22dc5491aae0a74017845a8bbb047c6a381dd053a15246ab802f0d6a116c2eb8d4d023e351c04781ad004e0084008829d01be03841f482930bba354a2a4c5491ab2358c1f480270042004414e80df01c20a4c6a985d71a9a018408f8d47011e048c0d6802f0b8610f44168d4903ba1c0431c90fb0f961f3417c85f70c761ad41a945499ac60fa4013802100220a7406f80e10bae3534030811f1a8e023c0d6802d0872204c35a85491aae170c4168d4903ba1c047db87cb105f353c9eb863a905b038407a8e070e72328c632454990261ad46b18439004e0084008829d01be03842eb8d4d00c2047c6a3808f024206b48348d5f03d21522409c0110526354c0af83528c73023c87d936705f24e2a2eed0fb05f20d4a2a4c51b0dfe1f242a443e9853a048c090802f1ac20fa48278d5687d3009c008829d0bae35346b193ab1aa24f2429a429d8bae35341f4829d1aae18e46b1429d87d2175c6a685dd053a353c21580cb00c2047c6a3808f035a11342248d5f1ab2358c0f4851b0e061e6c41a93ad0a6b0a0463243e98bae35342ee829d1a9e047c6a381231026355c22684491abe14d46ac8d6303d2146c2fc83e916a9204e4168d5b0bae35342ee829d1a9e358c114842b023e351c0d6801b1cb6170c3a18fb70f1607a44098d5f06ca112c6ac482d8bba0a746a7842b0bae353408f8d47035a11142238d571ac6357c2e181e91f6d17761498d530bae353408f812301de356c6b18445088e110c6ab85350c72177463280ed01d63544414c3591a9117766a380ef1ab6110c6ac84471abe146c2228d6301ea35240788d51105204c42ee48299a9a03bc6ad84451aae170c5374639a75635441408fdd18c90a7621585d71a9a047c6a381ad053a07a40ee8d5f1a92113422380f51ac6355c6ad8c650b861ce431c429d88560a4c6a985d71a9a018408f8d47011e06b400d87010f0a431488b8d63053a) (ReplayFast.packedGroup 6 0x35746af8585030e10c442e885922f1018e1038d5500c60f246ae81971c81018e16380630162358a163c0f51a9215b42b7852880c703d46a483111ab2081c6aa804d06d610bc03193c509fe03bc39787ab0f0a084423488f1030e10148d58d5c840f10bc03193c501de0f0c1b08207032e44f46a583b5222e1e14141888c840f0f0c07a8d4901de35742b78187040e08446a6872f04fa4e946b1420781ea35246ae856f062235641e1845101ea026c0328021040e0a0c6a5822b2212012c01980c901120ddc9a28e390345081e2c38a4883f303d46a483111ab20eac38681971a8a0b1c88b83b71aa2081c6aa852b0b8236ac0fc8712840f0194010804d016e3684065822b040e1c4a295c42f078646621dbc42f017a04048ec924d1aaa352c17c83c306c2271c71a83b6858f1c340cb8d4501ea35241888d590136018c00882c70e2a35449e4810123b249346d58d4b0b821d842958d528e2b1cbc07a8d49032e35140ef842f00c603bc01082c327821e142b6808f1b62357a386c0f51a920c446ac842f1ff2022c72080890e1a354406480cb1aaa007400f8789222e0b0c31f83c304de1f2c3d591c50b824e52389cd570e2a35349d185c31a961c4c77047159ac203d46a483111ab2026c31f82c300ca10bc03180ef08a200447eb87590eb6445c38681971a8a077c380932d11311c36217808b1c8202240648d55003a0f0c1b0826f0b820eda112cd571a9a1c346a582251ac6396c389d139274d1c369d18d628c73078c6a444ffa22e0ed222dc1ed03de4f820eccd610a8607620a7c011089a053c1698603120d053e261844d1aa2135c6b58d451c2a116c371870b029d0b1e07782db05ae354c6a78d6303d6024427f414f84e209bc17c82db029e07ac6a9429d81d60be402e8021002218e46a882d3053a0b1a31cc2df270d18a66a8915103064f8c10282bd00da0084186830f060e35140d08629108a4c1a314c2f900221b8c385871d0291180e0828d490306435c7578d4b007604146a481091ab6017407080c927c60a1c03b913504de3acc9ed8d4f1fea4f549f045299aba131c6af43e3a7c608421a0c03b01c20f8c03d8d49050a04146a842fb84fe0afc15e8021002244d489c807f0526059470a82f902c50a5e15e8255a03211ba106cd55007a0f5413f9019094a1eb20decd4503d6468a0abc3cd07a6055a05cc0b91a9906b62ca85bc82a30dd42de414d9aa235246328d4d029a351415f828900ba0af4010801102c6020c6af850d02ea078c75285c10be50536180881a82430b4c136830d1a8a05cc0908d5704de17040088d630e7e0834075882882430b4c0ec8d60821b44fc00882db0242353c2fc810d1aae174c7168d4b052a354413780290a86208c6ad412187be3acc123905e82271b646a3410d85b60d943c0913f087217e408682951a963324746410d88721dec1b288310a321e046a88cc90e16008400890d7214a0d646a393af1a9103ce8528d4681671e0499f4021829a355c0398d63037a357c05982550226351c0a68d57024235140d6810d00360084013801101e635448ee8d5b02a235240ef820b18ca4f24080844b21ce35640b280931b65054605981bd1abe03cc6a881211a8a0a5c6a68255035a05346ab85c317fe4ed2079c14d1aae0a5c6a685c3037a357c0598255024235140d68021004e4eac0c781df1a9203d417d8c652742356a059c2971a9a05346ab81211a8a06b429480b31ac6170c5ff8d5305aa0b646a88d4f2756201c7da8d5b0e861e2c73d8d1b1ab240546aa40b381ba0a5c6a681bd1abe05346ab81211a8a043405980ef057a356c6a8834105a205446b18d4f0e26170c07945299ac6180c0898d47037a357c2948d590a320a5c6a6814d1aae04846a281ad0b862ffc7438d530bf20b646a7460381ba06f46af81211a8a043405980ef057a356c6a8834105a205446b18d4f0e1a1e5c31c4297852e0b5c6a78091035a0b4c6a882bd0242351416d8d5303d6043430186291a9118e60898d47029a355c28c852910623562301c0f518ca0a5c1698d51057a04846a282db1aa607ac16b8d4f012203240de8d5f035a04346d9816523ee385214bc1131a8e049c017801b0042009c016826d04de1e9c97542558042009c00880e101de037c2238d5a837b00b412a8d4d037a0b6c14b82f904d915264818454852f09546a681bd05b604846a281ed029a355c0898d47024e04940d6810d005a4cec38a878b052e44cc0488093001a353c6ac83bd0b82417c13a8603061e19c214bc02d052d06f612a8d4d005a354c0de8549057a35441698297852e170413745499aa605346ab810d024235140de933b0e2a1e2c87f82551a9a07b40898d47024a017c0d6802d22663fd40068d4f077a0b5c2e089ad04e9095631c85491aa205346ab8d630b8609540908d4503da06b40868297123e44ca12ac1211a8a043416882d51a9e354c182825526751bee9da8d488a9315246b1462982de36ca2a4c2bd024235140f6814d1aae06b4220c5c32756063e22093650779044e6b1818f1a9a04846a281e5011e05346ab81ad0b8610f439a81131aa20af42a486fb18ca0c143148d5282271cd40a68d57031e35342e181211a8a0b440898d4e8e6b05346ab818f1a9a170c0908d450e6a0c0414b4735824235140c78d4d06021bee0a68d57087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319402e8785222e0ef416182bd0126017c632805d0e061e6c20e87550dc617047468d4b036e4024086c2c30afa0b9c31e862308fe10141f240f5886a024c04382bd00be31946b08d63058603d436a86fd0b8200ec36d40f580be3194010801108b607bc0f68d531a8a04340b186e302ca01fa077cd61010e017c63280ef1aae03d42e08d6302620a2402f8c6502f200d401e803b244e3552098c05f18ca1b8c3c093b081eb03bc6ab808705be3a346a5805f18ca0a1401d81790dd61d6c1728d6281df021c15e805f18ca174c716814f1a96357c01d82850862358c2a182c30c7e09d409882f908b6357465a8d59012644340f840879aa235840c380871ab603bc6a682d30ba60762077c05f18ca0a040438d5b1aa2061c03580f500be319400880ef1a96071c6a78fb521d21b8c0fc82071ab2026c06f82d51ac6354c21984d4840f03bc6a581c71a9e354407a8fb521d21b8c0fc80871ab6061c0358d6100be319400883df085a13546a982d501be22542e5860d1ac617e444b41f9858a02440438d5b1aa2061c02f8c6500ba10ac22684d506e6357a0e3c0871ab635440c3806b1ac2017c6328011236e081c83e84490c7a35546ac803d07a21292077c0871ab635440c380f501de1b8c8748ee11ac503be02f8c65007603bc9db918707aa05cc0f88d5c810f35440088d61030e11140e380871a99071e16985d3120d021e6b08649010d061e6b081f90c92061c6a6808785da0b446a782d51aa6017c6328021002206fc1408086830f358c0c3805f002201a41698907038e46a48db833f012e026c6a78d471ab217e447383311aa60c341ac81a1192e2192107c417090507e60c38d5701ea00446ad81f91ab2083c6a78099236e46a46a680671a8a017c63291950f161bb41e580ef044a1b741658d5306b23e64998422583be07ac37d420f851a07e46ac8d5700be31946ad83cb030e358400882251a9a40dc8d4860d041e358a112c0f500be31948ca8789218a0a047da41f99ab6061c008809b235235346ab81f91ac5081e16882ec83f3017c63282cd0502017c63280ef273d07d602f8534830f03746b0805f18ca061c1768649050e0a046a58d4d0496193c75741878856355c02f8c6501ea061c6ad80ef07961b3c2108d631cb635340fa8d590896357c155938e83eb10ac6ab80f500be31940c38d5b079603bc21086cf1ac6396c6a68d61232a445c3c58d8b0f561bb431e817908d600d401d92270811061e06e917d1ac105e61e593b682e307a4079415da3a23522098c3d50ad20ccc9db412f8bf2114421c803d07a238941b1838f26b616948d740f581ea35342e08d61026218f432482e91ac6356c16685c31aae03bc008873f00be319402e812f196a11346ac8d5f012609646a986b903de1c0c3bc86371b8a17dc98a8d4e826303d46a685c11ac20bb46b180dd05aa0b442e18d4f1aae40846aa85f30bde0f0465a90850b9e0d7c6ac81311ab6109c72941318872017c63280ef07a22f5c9ad412f80d6037c01583c081eb358416980f522fa356a07ac5c11ac23acc6a780111ac60b4c48380f51aae017c632903707960aac6af844b0c1635642fc805f18ca3abc6a58287149903d616981d90c7502e60b281628163427c137405f80be3582043d1691a8d018e2ff8d6280bf358c0588d51278a021c6ad80ef01ea35240318d4503be017c219863f0172355c0978d5d02e24be49bb412f9aae021c6ad81f91a9a4eac11240b9810e356c21980b11aa24f1407780f51a92018c6a281df00be05bc0978d5f0ada0974399872b0eb61e547eb8091001209f46a78fbf1a9a0be49b440b181ea35240438d5b01de018c6a281df00be04046b1843323b240ac045816f1a96007c0d180b11aae4f2c6a68301059a305485640b1810e356c0318d45075607e44e38178810f018c07a81030ba2021c6a881310c9217cc2868ff8810f021c6b180631a8a03d46a4810302de40ac00f93cb0171021e9e282bd1ac6018c6a280f51a9205bc0fa8d5f087e077c6ab901d003a01346c48d551a360d846a683bd0b823fbc17c827080c7018c6ad80871aba065c76d408780c6356c6b181030162357c21f82070e8e352c07a8d4900ca00440c3856b058e11140438d5105060974399872b0eb61f1c0ae85471a9e1ae46dc8d52810f11140989373010d0b1e07a8d4900c6356c0588d5f0ad6061c6b1843f040e355c80e804d1aaa3bac1e287870e621eec12e85011aa21a6c09886490be5097615e8210816303d46a481f5098e02c2103c0f51a92078c6af902903ea02c60c38d5c80c703d46a4806303c6357c26b8d5706223e3c6ac40638022018c6a880bd020214e405882071ac6357c263844b09ae35749dc85e0816303d46a48d590622355c26580b11ab9081e29b80631aa202f46aa80f5058e11446b182070996021c1b88d5d0b0a4f2c1e78a49279e3532103c4310a6e018c6a880bd1aaa040416380ef08a203d46ab83c306c20ed43c391170f921eac2a3846f0c4e18ac045825d032e161447840b19ab211440318d51017a04046aa842308124f345214063858e4f1407a80ef00c6355c0588165025e357c21880f51a920594108872b0f8e04bc6af93c505be056c26d84d30a8e1ad4103879500c23534727835c840f02440478d4f1a8e11541ae40b19a9203bc22884cb09ae) (ReplayFast.packedGroup 6 0x84005816306161a6400280cb09a604cc091400b800a03240ad800b1aae134c26d909f273a09d2005c15b02ca354400280e10192017c632800b0dc606dc9a28d4a80171e040ad8d510016357c9e28005019200342e08272801b10ec3c0800501c2017c632805d07760ef41e5800d1c0e18e43ca400b800a032402f802109a21364041909f1c0e1ce413a842f04c5001600580b31aae00142268d5f03da03bc6a24005800a356c0598d5700d6017c632808700f6353413f82bd0022018c6a98db91a9e03cc2e08fb521d21b8c04b84cb1aba06248c9409780be3194043807b1a9a09fc0028d5b002202cc6ab806b00c6354c6dc8d4f01e617047da90e90dc602e46aa800b1a8a07940f68d471abe025c26784c301be028406a40f3801600146ad80b31aae017c632808700f635340778d4503da357c2618d5d20420832077c0051ab603bc0598d5700f63534043805f18ca132c26b8d5d1abe0f542b482fb0f560a5a031c00b0166051c6ab400b800a356c07780b31aae01ac043807b1a9a0afc02f8c6504fe0af400880631a9e03cc6aa803d07a202e437e86e30126002c8748d5904be11246dc82fd1aa503ce0598d5706d2018c6a78099000a356c0598d5700d6021c00880f3078236e406f814b1aa503ce02f8c6500ba021c15e807b1a9a0afc0598d570892356413f844d1abe39ac3aa80051ab6366c6b14063800a356c077808700f6353402f8c6504fe01740488062817300f41e893b6800b02cc6ab844500d6017c632808700f6353413f82bd002200140a78db91a9e02e42e090231aaa00f40798799226a44e403b812f219103ce0598d57088a02e42e083c106be03d46ac8d63002201ac002814f1b72353c2fc80ef004220d41f28519080a469407981711abd03ce26b857b18f902e607a8d591ac602cc6ab8445002201ac002814f1b72353c2fc807b1a9a08a40778087057e017c632827f00423ed439d8743223a1e5c3bc82990c6a18f4241840507ce14640da80f2800b03d46ac80930166355c22280ef00d6021c03d8d4d057e017c632827f057a004405c8fb7000a175a05cc08700f6353415f82bd01ea3564049805f18ca017407787030f36358c20e87550166355c222827f07d2170481183c102ae35541af8d5d007a132c8788d4502da04346a4400581de021c03d8d4d057e017c632827f057a01740108011218243ec00282f9060a43c405c8d44829f354c0a3c1eb03de4e4207ac0b31aae32d42e0807b002202cc6ab806b2206021c16f8d6301ea0b746a98371013611140778d4d057e0af4010905717fe351426984d71d421b2c019803501ea354c0598d5701de021c15e807b1a9a0afc5ff8d4509ae357c35c81ef0996357402f8c6504fe0174098889f21e104c602f818918c903d60598d57088a03bc035805f18ca021c03d8d4d04fe0af40088db91a9e32d42e0814f1f6a18c46aa90e9007a1b8c19483d31aba132c2618d4503da357a077c0b31aae06ec6ad80ef1ac610e43d640ef802202cc6ab806b1ac610e46ac91030856021c03d8d4d057e0af402f8c6504fe03bc07a81bd1aa636e427140f58fee358a077c0b31aae135c0ba8d5e816703bc03d8d4d1b6e021c15f805f18ca09fc15e802100223bc41e68d5d01ea02cc17c81311a8a058c26381950c72357a098c0b300f6079a097c2f9004200440b28147210502ce0598d5b00be319404382bd00f6353415f827f1b6e358c77883c71aaa09943a18779222a35642219379041e17dc38440f581ea03be21a843b1ab203bc6af40f5810e01ec6a682bf057a11046b140ef8166356c223805f18ca03bc1e393c727361202077c08700f6353415f805f18ca09fc15e8ca31ac502ce043807b1a9a017c63293a11ac501ee02f8c65010e0af407782bb1ac60b5c6a780b31ab604bc6ab83cb00f6352c6b091d51aaa00f4144805f01ea3192097c0b31ab603bc16b8d4f1ac6037404382bd00be31946b093470ba6355465a812f1ab103d60bc86eb0eb63f5a03dc03b050a0a8c64a807a8167358407782d71a9e024416d8d531ac60aec043805f18ca02cc6ab85d3055a32d41ba8d59087217e407a90d105f24abc1858d4503d6443207acd4f057a017c6328d4b050a0eb2059c0ef05ae353c04882db1aa6358c15d8087057a017c632805d087a02cc07a8d5926f20dac20b90150bee4cdc1d1939300b21c046a59175052903d607782d71a9e358c2fc80b3010e0af416f80f523aa46fa059c087057a017c6328d55007a0f1c0988d5901661b8c144807a8263017c6328d55078e04c407782d71a9e021c0c390d127ce352a0c3c05f18ca35541e3803d01de358c21e82d71a9e024416d8d530576021c14e8d4905120af402f8c650dfa116c9c98d5f21ba406a098c0ef1ac610f416b8087057a017c63285c10b9a09a40988d59029e355401e8361078e03d4184414f996e4de2098cd631a9e017c63283df0bf2183407a8a4d078e35541288d4b0546283a07ac05f05123192077c069010e017c632801101de356c8818d590262355c14480f4826303bc6ad80690022111406f802b1ac2174c15640f581de356c034801107be03d46af84472682037c6a78d630bf2121207ac0ef1ab6021c02f8c650042004407a83cd1aba358c098845b03c607b46a48d45032a058a098c2c306ca10d404982bd00be)) (q (ReplayFast.packedGroup 6 0xec6aa8d4b20fa3582004c05f18ca177400080091aa6002e1678d628013000405f805f18ca00340048f10800700040028105278a3542000c0050002002c00181bb1c0d002e03c8d5100be319413f800b1a99000e000805f002235646a480731aae001c6a28c65001e353400186e30e1643a465a85c127a22082008c4391ac5000e6a4800f1a9a001c6a2805f18ca05b403c800502163544031800100e6355c07080770022000c6aa90230b8202948288820801f00040398d57000a0324011800f1a95008e0038d4500be31940b680791aa200140708022801701e46a8800100be3194005938c80f30004002810903b5018e00082f900c635340dd80071a8a001402f8c651ab6381c0848d4910363542031c00500be31940058d4b0376356c70381091a9235441428628801f38b46b0400b800a03246b08e2d0625002600280c9045609bc34b80c50186017c6328021060e18cc1448d5502423542000c005018a030c02f8c65004200240008d4d00160034183830f05120a1c6a88d4b0456004c0908d54801b001c6a2800501c2032402f8c6504e642cc6a582851aa2358408481050ba6356c6a4820b1aad002e0038d4500be31940b9800b000e35140f28d470012008436c400b801200046a6800b000e351400280e100be319402e90f1000600ec87c8d4b05f2021a005c021011e044a000c05f18ca001c6a281730012000400786e2800307d400280e100be319403b800d0002002a007c70b000e351401091bd0225003600280071a8a077c6a48e0703da357c070805f18ca01fc39c83d527b2355a005c00b1aa2001c6a2805f179e3192005c0071a8a0014070805f18ca04146a481df1df100260038d45000a0384065805f18ca01746a981eb0012354408481051ab635240b6800d1a9a0c140d78d610016352a006c0091aa200346a9805f18ca42c46a5803b000a001c6a281051a9205b40848d5b03d6038402e907926d208d46a78ff5226a1512004c00d00be3194004828504fe01e46a5822b1a99002600280e100be319402e80071a8a354c0f580090f0a44e487f80631a9a0c1403d800f18bd018e006805f18ca018c01d8d4b010f08ac00280c904d9018e0038d451aa607ac02f8c6500ba00140708009221d004602f8c65007a0042004c00d1aa6001c6a28005018a017c63280210122024c00080091a9e35640318d4b045a4d2c6aa807900221b8c385817301c501ee182825e80f30014064805f18ca09fc1368d4c80230014070805f18ca008400880b900ee381c0ae40639aa6017c63280071a8a05cc02f8c650012001c6a281eb000a038417f8062801b00346a940638292433c0db400d801a023c6a38021002206fa006c0071a8a07ac02f8c6505f200348868d50802708ac319400d800a038402f8c6500ba001c6a281eb0f0a43fc17c8021002204146a487712785002e00587950f0a43e437191390006003c99a807904ce35541e585c12042355a005c0050212356c0038d4501c2017c63280910012353c0a4907d20a235543749334800f001402f8c65000e04146a481830026353402f8c650502004c6a6800b21d2003417c90c91a9e1a640028007020a35240848d5b0192017c632930d05c6088c260825f1aba02ec888401380be31940028007020a3524006830d1aa60a746a7860304d64c32006c007000a017c632800d1a9a180c34a8012801b00440108163000a001c082805f001a002c3c08005000e04246ad805f18ca0f2c7378d628027002c3c08005000e04246ad80c900be319430185c11b0a134c6ab93dd1bf500360d484cb1aad002e002800700be31940058d4d0c061a540068d5d0982427c83c8005000e04246ad81051a9200346ae84c71abe15b40058d4d0e56038402f8c6503060f8a006c00500be3194003800b1a9a180c34a86e3020a35240848d5b01c20314061802107aa06141a093351a963554858822b061618ca005c6e300be31941408005000e04146a481091ab6038402f8c65001635742658d570796060c03f400b87aa061403f4007800e355c2658d5d1aa2002c6a682bf00be319413f800501c2004c1ea8d5b1c0e00346a481570e6206142e08f4a8027001c6ab84d71abe132c6ae805f18ca35440058d4d000a038417d872f0f5600346ad84310ad20952006c0071aae135c6af84cb1aba354402f8c65000a041c6a4818503c615ac12e40079aa2002c6a682bf00be319413f80070dc61e04874800d1b6e098400983b8801b001c3718d510016353415f805f18ca0f346ae8db7098e00346af400780be31946a8800b1a9a09fc00280e100420044003816302ca06dc03b807f1a9600f41e583cd1aaa356c7038d611aba05342da85071d35001e02f8c651aa2002c6a6827f000a038417c80071abe131c6ae83cd026201fa003c2bf00be319413f80050876018c0f18d491c0e1ce40bc8293000e03dc3a14063800a03846db818e8017354400280e10186017c632805d0042004400581630d320c341858d5305820a240318d5700f61b8c983929b0306357c6a4843b08b6381c39c918b000205e203dc0631aae35440058d61002200840b1830d1aa60b04185869900f617042e6800d0ce213446af407b8ede00440108163061a354c16082f9000a03247468d4b00f635742638d5f08b614f203dc05f18ca062406940638022) (ReplayFast.packedGroup 6 0x436a11ecb29008a2d8427b84f9047a2dea14ec62703e10a66293869d0cb624120c0c53716fa19ec03fc04516c201fc0c0897120862dec939818112e201fc14c8b7d0c963ad45bd804516c21144837418180fe3ea48bd8b7a80ff0a645be818100fe2dec2f58b6914523ad44b88fcb165244848488505168e2a941c4861f25a501fe5948b71008a2d845be84f710660cec83788bb08a201145b08651145227641048971224e428c03f9124830318f40228b61118e232c2e085e916522dec27b88b3103e1f5c4199007059e41bc0c08573187623d214cc299053a2da2071c61901c50a7614e8b7b16f201148b18b60853b3ad45bc804516c22df44b8829d16e246b441e87d71652119427c857085474274594429d8bce1764261903e85332de459486170cea44843ec804516c241c45bd84650fa215c427c823d9d6a25c20e8c26b0479011602281d084c72da48898fbc808b01148bd8970808b098c5a380450a962d54246829d22420a62131c21d008a1444151829d16fa14dc1318b1526ba209c19e8b0485473e0c09b8511203a161a14ec55300890a66339853704c6276458a829783624ab205cc67701710a563138b71145201d41ee83db07120eac2ec8b68808b01140e8c8bd16f501161a281d1224201145bc8aa50c3619cc64f82e114510996285922e83a3074410e91e283a307445a384510a0615fa0e8c4510afe25c4228834516fa13a41328b370b0608142848b7b0cf61a7440b87230f62276409684a91eca12b42458b5506fa14bc21481ab013a0742149caa504cf186c3be4265808a2de42308b2884c701145bc82618c362a92022c261008a098c9198b7a808b011413341db83b612ca022c04512e214541328b3722422ca414986a8808b2df41318b7b162a05941328b371652098446488cd13b20a54287857f115216048009091154a11d485b808b11ae08645b88a29160a027c1ff8b5501be011412d8075067a31c40d882db1ae10a564ec826316f605941328b3716522d1c09e812d070a13cc2848c5b073e387a149c5eb0bd22da45b882758cea162c30e904711c10996132826784c62dea132c2610a1248d2131c2651652098427484fd04c61602132c34516fa44843398261116620641338265246a2cda134c35b0ca1099e274867304c21aac459881710321c8c3d889d904ca2cdc91c8205043a140c4b88b47025a3d940e98b5503564642132c40517de1df2131c21d12e109861308477166e098c5a38451117a2a942a98b29070a2dec339912110f62762131c2610aee152c24984b306fa22f45bd826108ee2cdc94884510ce6276443d8aa484c315442aa86511192233483d425f84b63d6a12ec4f1188501de03b8fea816b2a9430d8b790c3e2da49328b7117de2ca4514869b119223342df85b7045e42ac1d8866b0cca4ccc05a805100aa12e45a384f1212e207c3eb825d08524c8422884771a7a2d8428b85710a6e23bc893425d8b7e014408d42598bce3e9a12ac60f1c4d09461288c1f0c5a308a128c6250c4e3072119cc211852188c6134229824a01c2112c58f0c5a171a111c1e303c220ca107c0450a6108362b086c2841719d433b8bbc840f1a2c6e7867083f318843ec41f58b1646b441d85c483e31af432040738c4e01ca0f5c57d18c105c60b88d671ad1079e0bf84de83cb0ec463d41db8afe40942c041d98b2649820e3c31906360b6c05841bd83624dd20ddc33d157906de0ad90ab00963f0497f41b58d620bc440641af8aba063e24d871a831315a48d64187976e2f041c38be4830b12541f98e3b0971060627b84590a7e41ba0bcc68f0aad05de8498175906e1d943df8661066d055e0df81c503fa14b20a6c14d02ae29520b8c09d1ace391c1578e5682db00b4018929f0dea0e920aecb25163a0e3458f415794c205341c28a4a829f0abc1528f02829b2724530414b93ae2d14096896e829303e405641478d621f62099c0ed0bda414a098c44307f504be21b8de88247017413f82bf21e100461478010824317f47988334823716dc24785972405044e3839094821b14ec6b641058a763a6428f40f7a5b62f245f540f5a58e0a0413c8cd881e717a499740ef89da149a006c5a30019038e231864081ab33142b68d4081a7091c65b90271e7d031614683348097015402581a4817f11847a040b9825a1d02059c02f003e04e2052cb49025a276a050cb3f025a274204bc44308320ffa047c08f054a0aa4786840d1e25023e04782af1ee210347bb408f9e0610347834005800a36a46cb82a31b45021e0438dc702fa3282043c16b02e6323203fc2e904dd01ee110835c80f348b42c7925e80ef26541e88d2480e7185c2c586410d4a16a2031c71f02361812009c0690025017e24a867b189e12e4274837d11f100d62498e2e8047188491440218c42027c40840118c1e4a4a007c28f19b500361f9860a80171abc33b92d6801319b43328316800f37240bb8189030100160028f7b05523c5a002c2af054a3c2a001c4c1099a427a000c00305f200346a6800106864da46a740038002000c1a18d4e8007002c6a9800d1a9a00240038d4500be31940018d4902da0014070802104661b646a38541006a00ec1248d4a8017002c000400d800200841658d530226001c6a2830100020b146a780050012017c63280031a9205b40708541007a))) (q (q (ReplayFast.packedGroup 6 0x33aa28cc4210a4d143e1c3887a89df13bc69d88b51fd9140633e867f146d13fe358904889df3f1468e8d2889c70e5c7f244e18c32237a26fc599045616e226dd32b022913462688c6e89ab13540e681cb1bd5135600081c91b1905760ae8b43070a2cd2268cc6d039e07246b742b38ea60aca266c09f000112a6292844b25dd12969578dde89430bec25b4485850e414a237cc7b262216f2235c47d0ca10e0635586b1175d06368088253062d011e0c68381008d0a967838d93054a3c4a1dcc3b9208111a627884ed1585116e1808e6488b328bc22bc2411555115624d84e0811f052c0008449011e11545f942758d5609d2052c0a512e511567058e130c7e383a224cd730001094608484868467094411941f589d201cc22883c90b0a14dc0fa4441884a403420f443d8b16238221ac3f3048d10ce717866b0ead10be2f98590885b08242778724883310b420c92b3168110b64b1896b09d6259a210c6af0d622c3a20cc4f909de2c7a204c6751d3d0fc62828034822707f40e1400b891a06c4358800b0e8215ac08943e988ca47fa1c7c493052a0c7a1b4c38f102d0c7e2498f5f0a0e0b5c17d8369096507162768f64824f0714093802f063d0c1618281c303f61d2218fc699060a070c8e180db03fa4b8c0fd831f0781060630e818087cf14ec0bb43e589e22bda1f1c55527050f560bb8a20877b183c02243bba49e2d32094c15f02510ee67ce8d1e876f06c4246876b26e905de0d88176875b033c7e083ac842f142c10b43b5a0da4c421d6c69921864e12050c0a112d10e3e3d88f6486ef25d44ee812d169501f6281807d1f050dd68cb87fc86e71ee43e88677070a117c27592110aea073c43c43658cee287a1b0c0c11c823b6c214431f8baa0c7a1afc4770ca50d0e16e81e7810a152c0f343418936079c296433f8936157485086910fe50cde3fe853724310cd60d587fc802f005c7d641e78936079c68043338e324cda198c2871c350ca60fd86d086270c3c4724311a322152c0388582861f131c0bf8d0080fb46442a5807c86132bfc27b8af6860b04940e242fb826a04dc01942258d020892173c4391b890b962f28d8085bb0fc425042b38c2a0aca16dc617196102460488d8685530aa442b418d885e063216bc5071ae90b4634a9358859f1a442b142cb892634b2163c06526650b1633b8456857f1aac90542bd8ce6457a155c61d25750aa643092ca85470d3408a429585e649ba149c055211d098e1698e5880af04e409e80571985014e029836b08360e8a130c667218d01de03b8995079a0f241e28d1880ef01dc13083d3079e348a130cfd107aa345a03bc0771fa508f616d8272830319cc3be85270fbe195c470410d89ee49ac3e887d30fba20648f688e0816b1a2c353407f8fb211940c04045847a276403f8b7d008a2d8405a8b79021a1f4440b82610a6e23b45828e2916f63ad44b882090551098608687d1008a2d8405a82a316f104360868b47228202d45bc82610f7104368a080b516f204341498263072e4a045528b7b0c364a52149c0b516f201145b08b2908ca01fc5be87d1102e15c42ba8537041223b44b88b051d6a38a45bd410d80fe2df48a08691008a2d8405a8b79166e118c08681818fa24b342b8410d808a2d845bc8b3708c618643ec867316f6141423f8c6280ff02d45bc86ab021a01fc14a82bd16f61adc339829280ff02d45bc810d0c4e2dc435a86ab0a6e060403f8b7b0d063ad458282ab04b2098c3e842bd816a2de40228b61052a2dec33d9162852b02d45bc810d008a2d8475a8971055628a459487d308ca01d43c783db052a0eac8f28b46821b02d40868eb516f619ec33986ab16f20a4e34e8819052504360228b61016a2de44b882ab0fa21f543e786df200a0af45bd80e3166e0434340868316e22c1412c8b29222647ba086c723008a2d8410486ab021a1aec5aa85371a0206ac13181d3025604b461b8b46857b1f4c40c88b2855701145b08971041202d45bc82a9a33e15d205ac04516c20aac5be82a916d20af415f8b710d0202d42f58b7b165213dc34e88170f620b1c228845f0ca22cdc17482c504de4d8c81b82f306fa0e5c5a38ff711fa2d52163c0b505562df41548b69057a0afc5b886810bd62dec0228b61165213dc34e881f0fae06044ec906f0aea14ec1048b5511de25c2162c0b505562df41548b69057a0afc5b886810bd62dec0228b61165213dc34e88170f6219cc8af88c9119a2fbc162837d0b5e0e6c1cb8393168e3fdc98b8b54858b02d40228b6105562df41548b690bd62dec3398b2909ee457c5f78649057a10a41aa915d001216f205ac2ab16fa0aa45b482bd057e2dc4340804516c2448446488cd0c9a192c7d382e916f60b0416283b1058e16dc05a866b0dce03bc293805524ee2d1a163c2a916d219343258aa5057a3e9c5bd8673057e0ba416082c5045e0aac0c08451008a2df489089d9119223341be887b166e11cc1cb907b17fa0d247e38315099a0c5a162ca2905522da42df90a901e90b061378eaf0b3216e215fd265242e17942c9869700b245b42ed42bd85522da48968b7b057717ac7d442ab85522da446488cd18ce437489d42a9847a0aa45bd82ab22822a9492d881721ba38a458242ab85522dec5be867b2242149c30f8aa4855342045b89141145219d4552861f208e) (ReplayFast.packedGroup 6 0x14a23ddc6ad0c2a1f621dcc593077112ee33484ba82db00a40b6476b87c61daa242c477085100ee01d84848df7165c37d42978d620a5a3d6c6ad1e491eae02e90f0824703b409140798c5a01e2162c38505891ea6339927a85830b4c1604133851204ca0b6c01d02d91e9e07890ea8db7185c8dc43fd87fa2b8a234c61110fd0ff6560846909ee2b620a1c6bd07fa036c0a186da8f370e241c3898c8f330c8c5834797843a06a23cac60f14ad1e3e10485748f172d8c2768b488f1306a408b81a68f0f2d742768b428c5f18bc6568c6b1ce51e1633f92428f031ab460484ed182d1dee9208b448ef3086438a47778eee2ad43088ab68eef185430f8b9e8eeb152c0ed47718ee22afc3098ac68ee318543108bb487473e0c05983a28edf4b3c583476b8aaa076a1c8c50707211d8617d8f5e8eb70a3c04f8d9e8eb3285c19289368a5b124c29685330d26157c36847558a22075a1bfc37f0aa6242c2e3473b8eaa1cec5ec47558c1e186c563465d8cba129a3a6ca9f153a2a540ba89c08e87004c18b47418cda071a39fc49f0e0d0d461a88dbc8ae70e542b9473b8c2a2b22301c085241e180a39cc9a70c2a256239ac6ab0d5a3092399c0d9018e0bb2397c2d302120bb238eca110c2a2a1a38cc327143915ce2c9839d0ae51c562a7858287c7124c28183e28e2716545e8420384061592386c6590cfa3b1460247099d66181a383c699263d1c0e3108a968deb19b437a422f8cda08ba37ec26f05d2193237ac6650de91bee1c985b68af716fc1c9857a845f08bc2dc46f586360c6426f92f28ddb11cc32944e390be0e5c27185b70b320bea375c50700690ee62cb83b88dcf137c84c447388f611cc06f46e3845e36b236ec4470c9502c698e80b08db741d422586bc847708ec30446d58346069c024901c8d9f1204630810906b91b2e288915a8d7b125471d46bb996e40449a946b78936157c97146a7818e032c2b246a592da0c9c5124693892a19c22b9c4990bb512ee337830b09cd0e6632d857287230e6425a84b307220bea1ccc49709320bec1cc84ba8b3b167c335859d05f612d2330d24500890e8e16583a28cb7344425a46358596140c1d1c3a30371180e2a5923a893b12743014175867a4c9429d81b102e90f9e19b8b2c80833e0c28181b90256010219bc0f315ee196c5978b0d164a2c8c4e6833d07ce2c840438635067a0cda32dcaf701e62c941928b2f161a258c19e821d0a162a5c2c0861f10d50cde339880b066e209a0edc49303b5195e28181b883b73e0c28181da83af08743a741d39dae31440e48f648083074c02081d6836b12340da44558a961152327c4e9263506ae19e90050ec61fe429b9375035641d21bac1b106e915769b492d4866f1d8c19b40f381e641dc2ae45dd8d8a0d341a7863706aa177231fcea1054118ee33a8e748abb157459646398c5618de17590868abb2c942ae86358c3e2a5a2aec55d21fa2c822aed0dd161a19cc04389cd03622bdc40587631e4e4dd2206c40d064a0c8c49e440d92f60c9c519411d8926180a02bc11d00ad082e2ae820a880f31dc203840d18e918ce1908af68c630d2c00a85c68c570b3c26d4629843e037a252c0fb0159005e00b84a48943005c250431f802e0c7a1c7c017071d0a4e00b829284c7005c13142fb802e0bea1d6c017075906de00b81b682db005c0b6460d802e419a301c01725a1136e00b84da8bff005c88145fd802e18ca2f6c0172695178600b93848bbb005c5dd45db802e4baa2ecc0170dcd175e00b88dc8bab005c6ea45d1802e319a2e5c01726e1171e00b932a8b8b005c99645c1802e36822d3c017262d11c600b84708b47005c7e0457b802e1bd22b9c01723b50ece00b83b28923005c248456f802e41ea06fc01701bd00ce00b80328933005c24c456b871a25fa2b0c38d13c5155e85b926d0159146630f8dbe84171a44189833e81e743f428c90dd0aae2c342b0851921ba082c5928017002a03cc59083450ade12344e6856b164d15be4f08b8b085a3ad44bd456b8b161a14954880e8a332c7c28c8569868a268228cc51917964374523832317111466596820b161a123459289cd0a3243742b445198cfe2a5c30f85188ad3021c556861f24b60a5c40b8537212e240c36186931719158e2cd93228ac32c7c2b08eb51642158458688bd12c627342168b2285670acc6bc4561963e2cb45928b2b21ba021c30b8af70cfe03bc1a28b22836b06d42d38ff68aaf29145c38eb506422602159c2b30fc9151e3108ac48a8314dc481453fa04e091a25cc39d122a12e229ec0af10e201440d641b3802e06ca29cc54d0d8514d612d8c4a81af20240714087974e1ac435790fd174500961c884b2802f009445e8016804b005c01285370a7101a6232808680cf0f1c7a640658d5e21ea00bc887119e0c9c4248017043a019c032853d1fb6068200bc0d7002e0c8c03488ae80d717cc2db406980d601a403388bf1efe0984617833b11a626848bf40d7802e145c2a08e0d1efe1a6406b40178a6a212428380168a6b14fc03580670a6a15022a2d2cd21ed150e14382811dfd150619188e3064e213229cceb50a723e5229fc5110a7b019c032821d034d14e6035806900ce098461645358d32477a298c27d199514ae17f82fd1ca9116e22d8f468a53183c31186408a4b166c8e9451f850a)) (q (ReplayFast.packedGroup 6 0xc224dbc1770d931b244fd832315251b2636489b706460af45858af50d62149c33c867d160e485c58149b7942e19fc29386b114311b264c686210a9b0c8c57c440d952e13dc54f4177881a05dc2a68323064e22c4583895f05d24ca43658511043a0f561ea86d48a9b28ac3ac82e926521b2c288821d0daa00541eac201092105de1ea8323064e272c4af9329043a2bd429b835d068a1dd419d8b0b02ee2bf21eac7592652087429b835d068a1dd419d89ab14320f5451744fd93224cda223c595269e44ac328846b12fe171c2a686c8881b103431e86cb26f64ca422384830192042410e835d068a0d4a206c9b7081a13f48aa8936936f0d144ca884190821ac44db4415943a27ec50d8415135522be0228b4916c62c1c35688ae8cf319cc29387d90cf219fc57c854515fd26fe89089b7a28e149a4dacb9b09ee2e3a4d7cb6309ee2caa4d6d2631665269e59384f716bd267e5a784f71641265630c861b153126064c08b3886234644188937b037d264675088db261a0d724c0c6191301263e4db8ff71369263650e862113f52626502862114a503fe05b80ff0345197632e87d893074a7c42449818c422a9a031d29f00c5241605e86508dc322cc3708527120a2b347fb8acf0c262b7a4a4c947126a25144a4801112751dc63b884f1159925fe80a871e92f7187430f8a02856b0a0c15a4979a61a4cda4b8cbe7013e2b724a1ca0b0c422952424d3370e3e0a6c06e8dca8a7f14fc2b147398e72183c424494199a6335c2b68cbc927f3f3418d46f7815e02b400d86f6927b17c43264685937a296c04f8a1284ef3bdc672827719fd038e5018a1101c628222a2c7d10a8902ae02880aa8a4306c429045c98d0a096c2e490da92530d3442b491f8c36185c505484190820c8c1938978908328c4192893a8fe724bc42087f3125123ee47d8a110c42296248ac09f17d9242e0848480920b2b3431086151fee2fa2430c86115ae186457840d781ae360a47dc61b0c32280a47cc2a3203d21fe3db8f649037340c43f881a91eb11c421243e989f20fa239bc46508c227aa396c7370e5a0002479c2530d89168630386090b420fea363c1c303f607f436348618c42186c5fc446390c2118a478c0a901f611aa16cc2d90c0d23ae33c852683673d840d948e78d32152c8c8817f11c9238e2c4860491c3404465b48df8c3e2ae246ec6ab0d5e304a0d9c1b30d2522fe5ed8bb907c22f2a0b8c537031d05a60b8816911d1170645f8af10c2e2ba22a3ccb50a8e17022b0c9e50ac2279a2b5c9810ad6261a46bc5890b550a6632a829891a7481c213410b8216037a2a3c5a10c09146628c8547176510f633a877d257a41243ef92570879233e2c585aa82e723a40b981708b5719d42d545c1878232d406e823a80c7170403148cb805e232a3c0c6ab0f01233614d860691970fe4807429d8d020a72464c6b11759231e463861b0c32185c56848c7918e2b9c3108bf0918f187430f8ad4917f186c30f8c1a91773ebc13e8f6a80f31a0c12d8078917329a45208a81129a29d421689be9027297c29d8a5c8337204c0cd48b58b6a17c2128c89904a122be33f80ee913f227c14382811df522a642882810c5d227e669827919d1183634a860d0bc50b4e1698d849133037406582ec912f044486542b9813e0ae2446c5550aa215ba13dc27b10a11276342825b0939221e4088a888bbf13242ef486b94ce13cc4a5449d87c201e21e3c70f10a20f1c39b800110d6072c6e9443b95b612740194431887610c4691487f87a20f2c7c94879990e3232435cde5078e379a3f7c7ef128d15762ae8cb688c726244bf8463130909ee268827b0c5d2186430899f08c2263a432d369266d218e06180cf05d9208e033827d104633fc68183c319f91fbe4a1893f129225043f7894c900f20f41ae4479900e11e2430c45f08ca26421e2cce5078a338a2e7c1ad0b82173a42fccb7266e17c242ecd4105023db242dc27919d921663038609013606ca28fc85912690c7628f831d19aa09fc78a451f9e76147c77e48599416283c4d4880d14090aae4c3898112fe0aac4c1482981ca45e2409c27d050220a20cdc8130512066a426c84d04fa0a04682484d99d60a2479d4845908a33aa415c82b06020bf4731482b9a6a3d12033c067105521264d3861b12ad20ee41d8cee908b3d3c1e38f56907b032406c8220888b111412841c18512070241dc2811eb60f2c7b5483585023dba418c289050e0a0477a482f999e334c1e18ccc905720ac674482d87963bea005c677001520ae67183c319c920a68f48d0b0bf233ca411c28100cf019c1e883cb1e91019e0338f5483373cbc0cd8f38904333e469f85f91a5d206e67e83c319fd201e5eb880690273374673421181d608423fec4650ff901be084806e83e318940f8481194b60f84539480f851e1eb2406c12d0712455c47d480797aa2f7a3fed1f90c8d1fe633b87a50fc20e242d4865f1d891fde9668f8488f32f4c5ee44558d32142c0ad8454879f176416dc5a3120107d60fa83cf05b504de8a480a908f2161a09ac8a71fc61d5c09a81370bb106d63d881b48fe7118c30c80e31b0643dc323935f0586078c86f41b98a0e06e23e9c58f0c5a3a423e7c49525e241d23e6c37d08111f2665385be882b027c20a443d98062f8c21e8bbe882b118420a47c788ca) (q (ReplayFast.packedGroup 6 0xbec40b869d0caa4a7217dc7b10cb902862568ff7014109de254860483473bdc13b8cce8023004454541778cd61d020afc83f0fe5054e56987d88287163c407406f82ee4374026c15300c613a402681770d36068c03782fb10a64c540a183cf02bd126624983950e0e0ed20afc69909261ccc44c92b90aca057c43b84990b2607441df84b3073a00ca24cc5f307820e542df43cf82ee068c03184e905f6485c14843b5873a0e541e741439c7e313c661836b02850c7e24986f905ae3e741ca84b285f70134031806f0346054c274817705f61ccc24c42fb82ee068c131d2171d5501be0d1815300c613a40bb82fb10c601bc44c857f0b0e098c1ac8315183212d432d906085f705dc03184e9242e0bea0d1c0630d92018c026877102a60b7c27481770d36068c5fe8781178a056c1dc831f0f160bac1da41a382ee068c0a9431f8c4a20120a9c31f00c613a402681770a5a14bc42984930522054c259452f8a5a0c7c026852f02ed14ce10c934c8a5f3e0c165865705b604e401381528a5b0c7c03184e9009a05dc10a860309330b5c189920f1c7d0c7e34d8063063e26821dac5bd016e1e7a18fc17700c613a4364821d0b32161a18ed1a7167a2d9c5ad8be1165d018e0bb90dd00c5039e970846e80c705dc073859300c6013498a81d1242e2b4c18e82bd10c60c7c8fa431d809a14b407341a3843a056c0d1850b205a069a073c17721ba039c18e42fb86aa0d6c2c386490b720b0400440e782ee3aac03180e702ee0d54122c5bd0b7e4d8c00440e782ee437418e837d009a4484073929f076a018c0bb82eb05d202dc13782450543056c0d0418d8a664d8429741538b2615cc15081d080c705dc86e8063242e1a6c3e48063009a1b842cb866d073a0e540bb804d0b261a5c10a86f50b461a4c0c681c303a20bec019849902a51bd67b083128dc305dc0318597009a180c336d21715a6173a301c21d0a221b2c2ccc15b0da9165e0bb90dd00c60134296d21715a61a6c890852306fa1f22291c673057a209429387b70cb2129c5a644e78b0612f42c341d185e6074221dc43b006619bc1df84e685431a5c129905f054218fc11c874b09a6148a031c17721ba018a1b6c2f304dd0ce634c8493061e1d04296406380c60c7602691f517de0af2031c1771d56018a189c4930a0e1a640ad92b88523124c3c1865b05210b6e7c182cb0926140c148c0b30e0e04e2073cad30a4e0af438640638d3605dc02680630d32039c2f987c906da089c1da88710c7e056c002851705b5089e37a85b881cf1a6c0bb804d00c6488415083130a2e039c1a8834b21fa09bc1ae8315040a052481d8d95063a4c9c49a89a913fe1c9450340e7827a013491082a10c7a05dc17c855723ea36544599381103a00046ff8e111c2e1fac0738227050644bc4ff8a0d05220892189d22102b64bd433682f50b7a11bc189831103410c4e10d8357224a09bc06e9302862342a4482406382ee018c2de866d0cca19ac0e3815f00c616f4332866b02ee19b40e3815b0622018c0bb8913027a16fc34d85f30b7a165c2cc855708d6022c02d803306720af4441431180c605dc02685bd0cda1994335935702fe071a16dd3811c55018e02681771226018c60883b506fa0b6c8fa81a3843a142c0ad81a285b719ec37040638d32180c2a58312809b05dc89581ad0b2a01341ca839d05b501360318311035a05dc34d804d017a1e7e274898b076a4d42026c69b02ee0c4403184e9035a262c94f906d076a01322e7c2bd23e9018e0d6906d253e0c440bb869b076a018c4c189790d2e16542e7851711fa126c10a86d10a5e130c2b145cf809a173c41e829b266d173e3ca835c809b06b4026821b016e4d42026c1ad06ba06a4832804d0b9d018e0d683b5062241b494f85950b2205dc34d85f30e12437403189790c0a01349a792fd0f3e145c18e91f50d5619ec4c685268f3f1e7c0d4830f03411e7e63086508d933ab49934311862206b40bb8595073a44ac1ca82da86231b240d6906d0622260a364c595035a4884836860512f24bf43648795a0ca4cda364c35d00e2464233cca9f16ce003c58844a38d5e1ac45c244478c5a1dfa20ac2a3053d0f961469336858b2d045998b23070a4b6215bc995130105de0bb844715f6111c50b82b7082a111c29c83e5064e257c3649141137e3bbc33c42b7888e485c16282b70eb228e451a85010d5a184c07789b71dde28ec15e84f114650ade162844715f2011430986ad242e2c0c33e80ef136e0f94193895f0c260af47778b0a856b0ad415b42c582ee488422381ad0b2a2be457b8a9309e2188415e82c51615111e0bb8323143e111c20a8539008a1e548a089fb06460c9449b867f0ce603bc35989b70eda3bbc517800f1431111e0bb8323143e287422380450c261ab41918325126e19fc07789b70946011430982bd1dde28ba223c17724420c8c50f8a1d035a165450d898d09e20af451782c5888e18144db83df05891c0e3818b1c888f4cdc98684468f3326cc4d88385131d1b2630786191725105620a85398f3228aa20ac177035a164420a8afb0a722bfc27686c88a732be430c8afb0d3617cc57b853909e20af458544158cfe0c8c50f837d082a286c40b91e68a7305e434782470a72372a20ac79f143a28ac30c8414936f4634511417782ee26dc184cf790646) (ReplayFast.packedGroup 6 0x18e20fad0fd068507160e281f48687014c58541f580a60d1490241c5843a014c7828b0a831314442c3405383ea014c0c481c5057a1aac33a85a5066e267c27b89d306ea2c420fac1c50312014c30f874c838b06240e285a50b2e0cda0e2c61f152506260c4834309d20bec0e280530cf619d41d480450c2207d410e93290d961d3c29b845107d610345ab41f583120ea40228611064a014c355867512d224941ba896083130d0c27482fb038a014c33a85a50a5a0ea419284550312087499486cb066e14dc22881f507aa103635589db06ea2c5a0facb570cae07d480a824716a50ea617d81c5068613a429680530cea157457e86ab0d661ca44e58af5036201021a1c343064622cc40b86ab07510d0e17d81c50cf61aac301821d0a221d3c2ae852683a729945388a7d03a626ea0e2c343038a3ba427689b6838b014c1a188b3102e1aac0e283230753496c4fd41c5903e1f5c40b87bf0f621aac92d81c486870bec2d286031dd20d0c29c83370c2e13c48c488b286870874285874e866b06c476b418992c224942ee896880bf09f46984053881a0bec2d28343075211540c48045066a125402f8e3b057a13a46619209135e014c8a94335808a115433a88af0c4a0afc74a8a948313103422a82fb07e615ac17d83f3081a11543558675057a1acc3ec876d0f160cd40c482470ef50cd6588833522cd0ea620685a50b5216742e184e91c7e330c19b89b507be0df427b83a91731170e206855d05791676206855d0b3916a6206855d05f60fcc2b5859d8d36266c15e4343881a0bec22a82bd09d20d0a2aec61711bd10362d28337081a19d42ae859d008a198433d86b50d561acc293876d09ee19e22cec40d0aba169419b85a50eee165e33d86ab0a4e13dc57f455d87ce0bea206c2fb07ce1574206861f0cf61aac34d86750f4a149c3f081851341103654a840d067a05c60b888328ad738fc0c284e9243d157617d83e70cf61aac34d86751526187c3d285270fc206144cd45599f76170c7a3454d88ca1e3a1bfc2cf06fd115630b8454830b0fcc0c2837d11c616a2296c47704d21d3a22ac61f154d0fb633a84210fb10f9e23b87791d0218dc328844107da15ba1b4c8c510e907164e18ab3155e2ac427681c51dae072462842fb8b4a092c032425da57a011202bc50300ad043635588c880af11542a5805681e70da445940878b36176a032c06500de03cc043810d166a2754550809f0c422d743398b130d621acc3a982b5051a0a3c02290dd196e2dbc15e82fb0f0d0436037808701e60194296810d21ba2a0a086ca77057a13dc52540f380de494c043c59700ca03cc86e8459135a03cc032810d010e437412e85970a9a19cc3be87df08b213dc339840d139a090473b83e68a9b03cc032808721ba0974037867313a63b0454f92bd07cf00847198044821b03cc86e8a2f00ca165c7bc82bc81e705e403289b7010e01bc1f389030a6e043407944fb8b3615721f3d2df0cf605e430e80650a99062641b8801031249fa0c0c58b0fbe1fa48f08d32810f0f9c86e80650b2e1e140bc83090a4e06040434459857a116475b43e787ce019403785590b2e15ac27d84ed09ee3aac58f456b96ce3b045af86ab119d13ee2cb84fb057a2e522acc0651742165c2a6c30909f70af4784852687cf0194037867323ea165c35582bd0efa1f7c2a684fb07cd15367608d3316bd060630e81808a332d9c27b8b2e85f713dc27d89630a8e0b5a14cc4f7066d06060c083870531019617d806509eb08740ad850b0daa456a17dc065122601bc17d84f48a1f2cd43108aa089eb1a942cb93271d5a173a1f3c93712de436c4a743a38f3615aa17dc50307450806278833682f3153450e406582f201bc10082fb0d964ca446384510a6e0d1432b877506fa01921eac6730cf60f9a032c673228e0f541f38aab167a277c0328b5a87cf1aac35f8c9f06760b7c6ee43d593b62ce45538b810d5621ea17dc06f0bf601bc0bc8201068a1dbc30b865b240908060bc806f118e08045a182fb166908061008eef07aa05e403788c7169a0bec59e43d587aa05e403788c70ce61aac19b92371662273c54d84610a1d0f560bc806f118e2d2459c82fb85f60cda100c1790ede01bc2fd8617068a21041008eb884bb1aac78442178a961602100c32509ea2bea0bcc21700de08040bc890310ae1564318801508fa1712100c59d0c06087412e85110d964ca423a86d5002a08042b7425d8b3a0ba428c8603043a1a6c00a83e704ba28bc15e84e922b60f542c0459d8c06087434d835d002a0cec32883e70c9e144499486d50b3a136426b8dd10bc5193e28c825d145e209c32782bc8cb70af427483a2842f1a6c037865b042d146628c825d0a59196e1aa893c842f180c10e869b002a0d742f8864b08ea085c2b7425d86462be457d8b0b04ba2c02301c759064e45522e4c58b0b91125e24a88ca805f00bc39f41d18b3e0742012c4970049023e09e808e8bbb1ac41ba45999236177202bc057189d165e30e861f153115fe7af849321c515ce10d835c800b17d4002453f80fa14fa270c62709c114be27b926a81c72844506862701c514b64bd8942896b081415044ad9ec2125466182950ae512a62e984ba85f713c41c282fa876b44ac0d6871307690c7e283831e8943124c28384a0879f3aac16d42fb8ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x53609e85a51d82413422c8241050608249c08de280cb0d741a590910b4a444c89084e900c9041e46b838280cb287c3fc8a1a80b707cc2d2824b212213a441e910520b20a7c02d908120ee04f40a7814d05561134204801d00620bcc11b8003074a17841e088fd069208840838637008e01940b49380829b20f482c805b210205340a7d20107660074137855e829b169484884e903e6016c83b8173210220f414f9059220a092c3468229029a18dc328822103d6157c25f8462829b0e7c0a68f0d029e363a114c13d08aa000422482af1c1507466fa82891901016e0f9909120ee016c0e8834b1d0a23b20e8d0911f4e44142d2824b09d20aac2f7820505320c3c686923d0d1208a42618d0082e7147c500405ba12241dc09e85a5049607cc41e829f1f4e17bc0e890592382444c88285d30b9a437489083f5089a016c35b88fd07660c2c824837d008e10a49c081730745016e89085a522264164824837d17a204f407c844100b60ffc1bd8032889b04f41208283050e4e0464243f58b4a3e9c2f790dd224217342e9909120b24704889883d053e441410284e905321adc47e83b309520c2c29b83f50a3241221fac5a504963b0422c886702e6284214cd1210b4a444c33a88b907ea412414c92bd1372251c5268a7b07d228f2220c0f908510fd633a85a51d82483451040f9a402052407c801f0806110211dc24104f2019c54b41f3889a3e9c84085a5049641dc09e81f305d23fe485d823b0abe15bc1f783f5094a0e7c02d83550b46492a2afc34902c20c520f9c1f3089a4204848868d06ba0d1c2af849b061e0b8c2318d0d0c0d165e09e85a5049610249b7801d006202241d28c9708b2166414485968b3320bc4a089848b2f206c4b1456b997a0a2475e45699e1a0a24666455f889a07cc9a6835d068e0efc065868d0ca214c6239823b0b42373c4c841f3889a42042a3853123620d640f94531889a42448408547107a41640f585308abb0c3c18a41eb83d611cc1ab81f28a631944226451986fa10a40a644ed85060a1c64244a38a86335a231d09f08110aae23184a280cb16941cf83a300ca0aaa26ecebb050232f2251c8310a62331a231c28304f20a1c66f4459a592253a226d091089a166c3468463089a11649868cb688b311342cd90910d1a1164231c2f304d624fa22cc44d08b2419465b4047800237cc6fc8dfd1bee1124023438389820e0a22cc59b06ba20f44664455a7023cf4474444d90de3e9a206c3550c0e42ec004440984de4bcc40343e383622d621eac4631e4507f63b9871b02fe07f4368831882df11fc6f28e1d0ada118c710816f098e370a01dc03b07aa060c6898ced19f647ac65c43d59dba3b1c73f91eb1d9d00ee23f803a879738040be8cd6865b060c0bd8c9080770cb4231875f1de63cb469c86e9007507ce0fb81f3263a4b8a1dfc0df242a08ea1d4c34708e10b5e01983bf0c1909364048640830b1ac403f41378d56189c7a040659e3e3c8c1e5882e804b119436d40058b4a009401480990032009c04a80c3019e001412682d7030a3d9c09f813700ca3a0c74080011be60bb46b942d7910a0c9c4234185826e009400c8005004e04e47c14137804a169400282fb0c3e3d9c4298eb6800b009406780c3012a006404c80290d36169412681371146019474082ed000904de012813721ba228c30f88d5030a0af209bc025010f03347b08057a1ba0c4a012c2d707aa102401282d70d9100961d482d70b4a1024274824b00ca009402b869909260b2c7c183e3052204dc09c8087022e13741d688f480af015c1d4440987520b5c15e891323e90fb661f83df0d790ea616b83a907ab187c17d43a9a1ba0b5c22c9299252d0e4615e8b6686eb0af44bb433f92d60c9c511432594420c9c4b442fb929e0c9c4fd42d789ea1a6c16b82fb0c3e437455583fd06490cde1ac8650864b187c45988170f7e0c9454e8a9b13822a7c19a8a94864b16941258065093619840b8871b0ee60cec2af86d10e910bee16b869b1342437422c42d78b4a012e0258eab07220bcc13590988097124c283815b0d3201940258f288253127c0944299949e0e24532424fa2864424081842881ff03fc0d242038df20b5c22685070626080c0fb912521724d72100c2f3063507d62d285f083cf25cc1938a2a838b1c644b241b58052006412741859dda2302008ca8500222902029cfff0ac901060c281c5064a014c2d281b5008200541a281f508aa079c17d869109d219d424981b907220cfc1be8ea1084210247518045196e269a0fac2fb038a06140da805300820d1419285a503ce1a442cc80450f9a06e20f3c29912d5010628c8b1b13be1ac490282fb09d2009433a875508aa079c5ad81b10d661ca402041b5830a014c34d85a50ad208045a64185838a19fc17d81b503ea115434e88170fba0fb40c291410a4d07d60e2867f0b4a07d48a086610a4d07d617d81f5038a0c8c0d7842106ea187c4fd41f5838a19fc0298f09066e149a0dac1c5036a01143089141251d06d60e281f50cfe0bec0d784210a4e19fc33a861f0d3a2a6c54a8a9d036a205a19bc61f155507d60298b1b0d622d342d28aab066e187c3fc41c5838a07d42d2829915fd0dd6475859886871a442cc41f5868607d41ba84a30cea149c32c89cb15ea1e1457e8541052d0dd617d855d002a) (ReplayFast.packedGroup 6 0x4484008808f1172054c3be87170fa220043d9816f0f3204b4071414f90360a0c144882e829b134413c862e82974bcc186801d005a2152071cf65031629ac52383d110e5004601d8ad322421f64405877d10021fb43d9801102de3fdc510406589ba09e41438cbe801724d44a2894d1d4e251a001d09100060d2c4768351098e02c2001ceb500050026251854310b5000e00486cd21223e9c00280030a0a04f45ae806500b60d5417486491ff202c42638161061e132c2b7800b07be113a032c00500121b348488505121204f40328a25008f13b40e8400b898e2424023809d01c605cc8268b4316262d4402292450015038e541853b14d9011e4d280e3132d000e34680090d9a424400285051212000c023849b061e236c0bb8606808f0024366800521221414484800306aa0d241a383bf01960d5c3468531008d038e4c386f31339011e00486cd000a4244282890900060d543284003a122141409e85f70d9a3e9c346800300b60532001d0910d1a00141ae883d20b244140a780b10006130415582e3115a282a004d0dd1d6a0022008ca1500222a3a01dc677234d0026848868d02d20604004803b0692011c24d830f038e05dc47283290b7a156c8f9805f250d011e1aa833b2122141409e8181224213a47d3868d008e05dc2de837d1c82325c6688739011e0aac231848b12ee33444058ec5200a2d247308998811f1ce489086d31291011e129833b224213a418684cb098e0e0c2d7818d01823b6c1b08ad3011e011c9c080a502960b841dd86810c4e317478c4047808e09e41418e04811f2b4c89083651172054c40588250fa2200441b87bd0f6e074c0718e61011d063689082ab117206340dac71d0c36183c507418d86ca202c41290050f7a1fb43db87d71292074c730814b14f229bc29d809c807742440b481810a0a04f40048fa709d21a6c1ae82450e6622647fc90210b5e2f440df80a10cde017c0c6803a81431a347e6831880772264399856506fa4c5416f912105f212ec02f8ad3094a00ec1dd80a50296189c32188010f6202848d3403b807609ec90889ce807722e401d92111025017e1c9839b0b4500260b4818122424244274805b107a0d5c88280b10a0a000c18780090556017c45c85bd06ca23ec1be8153104a20043db80a102df29145328a5309c2298a0b4d0910d1a06042ca813f02ba0d1c1c18607119a4044100415d9f4e1a341ae814da176103460c8990827f4244346883d06ae02c430388cd09823a8207cc677168502761968dee80bf41648e080f9121900960ae816e800f08cc7b7883504fa350c8ec82331f650016012800511a2001a027c04f0351001e02f84f5000d0256399821480bf00940028a2d21ba2aa45c182410d562aa430f8b650cea277495e88250b5601143e285890cbe162c5ba8247196e0f7c146887500420252003c007000a00945168aa9048216941258b1900be011497382b304fa04f41bb8df3202237c202fc025000a2d2c5168aa90482187c2d2824b12ea04f41bb8e0303ea1a5c2b18b2d075613cc1c4807511021e341ec4007804a00144ee80071552187c516805f027e0114973858d1cee1f6c3f287ed0ea6180415a83df013a027c6f08b3a827f001c02f82db0d2e14fc281852c800f0094002813f145a2aa41208517000d04fe0028025145a2aa4120825d004a001458c86b1145a2aa4120861f0b56162c5ba8697196e124c4c8883d05c5041e34b86ba800f28b45b28b4b223625d44ee813d06ee08246f68dff107a41647258c8f000e0a242298e1680bf00140128b7f145a2aa412082e121ba2e0c355805f16ea0afc022859b0c2e19d4110900a812b2cec61c8b58804b3ad445e8025003241dc11485a5036a030c87380d1019e026c04a802b013200a47d383a5020e21b4840826f07820aac3248609084608ec572809b0b4a006401583a5012a108c21e4107804a3b4c012809b0b4a41dc00c802b074a025406180d1090e108c7d385ef2122009c09f8229036a439c0668863055617342e990dd0aca05a425d814d03a23f34083422991120092110c28d0c0d009645e802480bf185c02f41818bde3e9a02fc6810c4e060440186430506017a0f9c389114a061a0f5c65f0c75061e3c685ad07b905f6469847e82d71a3418c83170b9a3f32012ceb5004905a62d28ec108ae09041418287153a14ec683410782fa05ac64c402583e642440128ff900b6437483b8169020e0972058c68d01620c520b9c4c70006128c44f856d09b9000e001826e82d304f42d2824b09d205cc0b489370c3e325c0bf84c70796340489088b910264af43fc8a4c829b16941cf83a307a9041e09e85a51d82413422c8241050e08249c08c7e80b71a3441e905923620d64229873306320c54840836c804b07cc2d2824b21221a3402d934d06ba0d2c1a380252102019483b813d020e0534155856b08124dbc18384631f5600740188237099212f41d285970ad211cc1d14107827a44842d284e902e6187c0b48937020e325a0b4c5a5209a116450f8045101a286a032cedb0ca1009602d81f320ee01940a6813d0b4a444c1ae834b2242094c9a6824b004a0d8406080891db6006c0df84d12092061c2b089c50e6e0a92012c5a5029a04f41ae834b04960aac9b78c97004a074405283bb057e4562012c95712b225744a8802512a5)) (q (ReplayFast.packedGroup 6 0x43d43bf8a9c80231a6402d867300a601bc02b87d900220252029c05b0ce61bac04a87d8809719ec3558005009619840778b42801704ac3898595020a000c34c805b09ee002c23781070a8e014c03790ab026202040694131981616d438f8517227a01dc0988443266e126c46d86ce820f17940834053987a1c4c2ca88b3102e1efc2a38053243a122c3378369064a4bd484c801d1d662162005c5950d32124c00583b5120208c43028011215640e44bc8c37269e0fea095c05b0cf61aac002804b168603bc287800500b6012c5a184f71166205c3df8699000a2c4c4ea833516a2126c0b8833b03f9041602d84f7000e2e0445988170d5619cc08290030fb10416003805b03ce04140028b6b021b238484c912505e61e52082c005000e016c5b581e702b61a6427b8673000617cc5b9831f02ee425c40b810501c61cd43ec40e382b61a640bb82b7044e038c2db41058b223ff424780e310f902960318aaa812b0bec031c6150089016e0018b65012a43f404a8007000600145b68b7f0936029404a8003000a2db45c18b7515522774355805b22c22d2c0328b3b187a0114973861500c5016e24d869900b60ce4187922302ee12e42d340a58bca1b8c90b40818d32056c0bb85470c0a1c2435b83f907ee44942b785a7068e0d5c1df80810541025686e8003012a02945548b59170614ec0868b4b21162cec0018b59169612344d08b830a76277417c8b19066a06c421687c1020a25d419587b302b603e4182875d1eca38f43858166821b27745c18b590a7600444ba84f90412426c58c87d103621c8c0ea9275013e04ac61b8b3a805f13a44c581b702b6485c1dc802f0b7a11bc07f40d38b2a034c06b810d035a090c302410d81ae151c910931881f303dc0ad86a700a603e485581e501c6442482281a12036448c21140f982b61a640bb85bd06220e6c02f8393075a178484c8349029611cc19b40f7a4ca038c90b40538b2a014c0fb934d0abe42ec16040e38736017c2da86e70491034e34b85e501a5035e2ca90ab0e3e02c61fd80dd203e181a052c00500062db204ac003000e2dfa032c62106e5018e2c7862d0f5900ee99b86c3097a0b8a008c20304c5001e0018005000e004419f8b5d153e186c01d806321ba0e42031c4e91342016e66184ad093100ee86e8a9f0c3600ec4d08390807718f404a83128023437402d800709ee11940328327000600140088063014a13dc23286730076186c17086471006206434e8655247d00ee27b84650c7a2aac33d906f116614dc40e881f0f221f5c34c815b093615d490e8205075600ec3c983db15460df40368593052a0a845e8843b00aa1f22052cb6f154222cc30d82e11c45018e17d861b06e9004627b84650ce6004430d8421247d004655580111539016e02d90fd00c5028609a806e80c7016c00384f708ca019419380a1009613dc0318eaa8143001435282fb23ea018c30d92a512dd016e86e800709ee119402d85070096080c01a806e80b747d419280118a7641ba003c00316ca001c0328003002243f40028465014218f402d8861187a2bb202dc00508ca02848b080a508ca2bcc1fe86ab1bae3d0402d82050c4a1a5c24d84fd15dd02961c0923e802343740018065000e0044047c61b1551004646e846522c248fc46e916115e60ff40088ae0800f000c0038b6480af1254047400780ca000c02b800680b748fc579805b15d5028631e85f5049647ec2e08ae9095e0b846238c9e80af1254232863d000a2db434c90fd011e0e041da8aed0c7e2aa497382e1247e31341288c52800f18f4003809500ad001e86e8005000601945b6863d000e02844308b8315522d644ba82e10a7613e43fe40a18b26124c3ab84b92156176a003c4650c7a001c4308b8316ea2d64340853b2505001e2f98397186e1f24247916f000d02761c78eaa80c7125434b8593011e1d5c031406580ca288a047d25d24f9012e002804b0d49019686e806509ee119431e8005011e027430d88fb036a2aac837853b187a281a04ec0650f5228ba047c91f057a2a0a032c003145900ee459881d0dbe00ec8e4405b88ca04da01dc62706763f2432240258c363b3495840118a761cf2005c4950b2a1a4c24b84b90b4500269c0861b0149000e75a90dd000a4244001825921022d7451280d7121204f407c810d049600241b08e41220a0092004d08104b23e9c848868d000a011c02d835504a205ac3378991001232dc1859113192e268c4c3923f12a90026032889f062a15b426380088007000c00586cd0495002e75a808f1f4e000c12585b1076242ac848913d0d1a437406b813d00220cec33190af06920e0c30381bf0636325c2d18cd10e72002c02888a9125e24ac4938933125a119414e40119f4e092c84885b10b6a035c09e90dd215644f4274835d02ba0284399915d1d5e226412891210da20c541e08429028a131c1878ad300760044454815301621f44400809d02be24aa04ec17b030621e44e6401180762b4c89087ef117200443be817b013a204c3d98f651441035e2829090811f023c00140b180761df43d982c50076375c46c80f70a760c74022408f840a3e9c12585b50b6242ac848913d09d243741ab912306b620f482c813f0a0a407c74680b123820f042ae814508520ffc0088823033611e45ec8bcd01ae2ed2008cad30076) (q (ReplayFast.packedGroup 6 0xf7c38f8044814b00040528b2d15ee0c8c50d40a58002286c3198eb512c5027619e812081370a5c0d88c408133184c916405f80022bda011c05f004616c485580b10801008e97d81ad022a017c2f58dcb01960ebc05b9337051a036c037809b0bca212400e802d2442008c0b18139145a0aac1ad8c9704f624c2011cdcb01960ebc80a824306fa237465a83df1ebe12c42bf8583013a2cec5c18b651db2026401189dc813b29fc34292ed152229cc29d8dba8047027c011809d050e30aa04ec021013e30d204dc09b25f606b46e5933701ba036c6d3409ba1560ec493383fa813306ec55d405f8c96021c2ca848f00be11f47be92710ed617fa04ace510c99017e043848f0b2201641b584431b96017c2ca809b1efa125483a80950132169c34a833281330004043848f088616546e58f7d00be41d495a8099005a06fa04cc115010e165424785910886372c7be849500be41d404a868b0d2a0dac82b84810212040c630809b0bda0e643b08119023e13a47228c97129a252c49d894512720cf42ac87fa812b19c411881250bd9021e909937917e9017e2ca809b00be021c9388490810f110c367405f8886123c6e5854f2569016e3a391d90ca1014e0458089018e006c0b1404f855a192a015c8170f7e0da2013c0c90de1001611e908480034374002804f00560964000890f00020064061902b09ea014c8b0815b009e44ac6e6802702820a840d2820509d2016c46a88b3102e373445587d880b72484488805b237623da029c087000100ae002800101a2033c06680c3120e056c75a84f5224a09841a580530bae00aa02dc9171241014e06686f4800b0004027800504b2014a002c001000a014e44488d1064e212a015c02b004e00640148e312439001600080c30032439c027912b000a1b3445e90dd0186034424380cf019a241c00c80990052014c449889511362284448888f111618b42328f8c80a70bb412482aa809f00144618000809702f48ec8ca6808f189412640178e5a1c3c1e184d51cfa13546be8dd88007183c3dc4001800213d40014013a47223c400f839b195e0f9c82240018006244c00091f505f6005c009867b0d56149c31081c4802f005c001809500a5005e00082fb03ce186c8fa867b0d56149c009c4e9000a000435280031d5a4c9c052829080230fcc7fe40018006244c00184f50026012c00180a50002485c93285e5215601641d0801106bd0006001804b0026029404e916117061aac003800105be005c5bf8b2d193e118459d401791321ccc2c980110f9242ac1d8915d1ca206fc21391910c0e100a008c59307360e4c02f85db002e0d541358c188003000c0258013014a04f404e837717061aac2c9853300220d741a38bd1037e4644023804f0002016c4ee40478b262f4423884e70b0636b414a855100be0c1c06f8429014e0b5a008c0030096004c052813d013a0ddc554821f0116011c0a48011000202e45bf8b2d05c201d464240478096004c2c98003014a04f404e8377043e022c5e8800722c22e0c3558aa90d2e0d5c0239123015a10a42288a2d18022dfa056c05f0e85011e3e4804706fa299c528886b242102962c98f830596124c05985da8027000c27a8012809f48c443887c88027000c16d8013009e014c04e80a5027a0ddc554808b0022325c0bf80ad000202e4596807510a22772052c2eb08d5014e23b92390aaa15442e2404f80060b6c09e809d06ee2aa404a81490002492459d401380060b6c09e809d06ee45840258053009e0b6c09e85f311ce049c052857b2582004c08d85b700a21762009c6990bfa004c118855f062e0ea427340b9937a027c52d4053813a000c5548b8305b64584003804b06ee02e409e814900021aac029809f167502e610c82db027a1a642f988e703860d5c052857b22464b043a1811a814b0bd4094409d917a000a04ac47704d1023e281803481032d644ee8aa916762c6402292e70a41013e1c0886100a6239c027405393d227cc4fb89f913da189c05f404f90c2016c000853d0dee08cc029804f1bb5016e4b8805b091a2454570405b90c2020404f8bb900b6264a040c95b1596016e27980b880a708cc5768c0f181a2b840a18baa809f06c45d2897d17522094279887e8097001400188bd16d90046008895a805f4bdc62a4011932604f41bb80ad099a24c2005d1430292013a003c08f16fd000e0038003000a002c3398b25164600444b190dd165e012c04e802f11660af440b87bf139a2a5c58f8703161a1eec19a8045187a2c82025d0dd0006001c005801112c600145928b2f00961cec08685f301c5012e0058007000600444b18005164a0af427481b700de10cc4d04011864e286a005c00700062cb2003c003000a001c02d800b16c62d7419f90dd013a00bc0088045153e18541c84011800e016c0058b63000a2d74001833f21ba0274008400ba1ba016c27b8005020a002c8fa8b6f013a012c89080a50a4e148c33e837d24ca2dda025c00b00b604148fa800516de0274001801182b61654389810708de151c04080d301f2487438482608017016c27b88b3102e1aac339800b0fb22fbc02d800b0d5619cc27b88b3102e1a64082804b00221f6404a815b0cf603dc0bb805305ba169c4778bd1073614dc23785bd049e12d424440538d5619cc45988170fb2205480280450c2a) (ReplayFast.packedGroup 6 0x11200cc05b002600a42f2834500321ab400081791742184c29340198032042c8b240298292016c2f285eb0032004c085802316ea013401489f513da27a44f789f102860e1404c87f10fea1ecc3d180428053016c2f5804d0292004c2f28b7500464a3401e83ab00520064085805d000201e46078bdb180e0e1433b807d0aae1c9c2558ff709d20f3427291c3108501f602d85eb0046004c94240798c2601e45fd8a67093a2e5a03cc61300fa02e41c283e114a201e45c8407d96b2184c316858f07c2026422e807d0fea0734912407d87c212ac70c809880bb004c02d85eb16750136026805b0bd62e0a026c05b0bd63bbc06640438c264afc7fb845109d2161201ec05b0bd60334085801900b600f402186490a161612021c05b0bca03e4328403d8032004c011803d08560ffc055403d8032042c2c1805b0bd6179401e81490032004c011845124a21924021804d1f3622fc443805d1d660a0479b405d9f4a3e847b985f917ee303c603851b070a0f5c03e8e96809b010c02e810b0052016c324804d0046494401e85e50bd60064009863d01223b8c7728ee70126221c0a082c3050a09fc3808ebf1d861f2c8578eb31daa3b2c35c82e68123010c0119251007a016c2f58019002602440518fe68123010c02e810b0052016c324804d0046494400985eb007a17945ba815102ca159c0a080a31fd20b0c0488f5304fe227454486ff0c5a0d9a048ceb31f020244398821081470a244434043821600a402d8649009a008c9288451007a05440b281490bca17ac00c80130ace33046938d2b1a4222fc05188110bf233d475981a30b6a010c68b40a39a4e2fdc6078c070a360e1465983d700fb470c7cb404d817633040788cfe807b016c00c810b00fa028c0268649015600f405dc0ed01d63b42055c0ab086e10fc7f440ab9fce10e47f8403d802601bc051804d0246016c324807d00ba05440b285e50032042c2b3803d01a63b947ac8fa1215e3ee40f087a7015500f6009806f01460134091807d0ace042c00c815102ca016c2da864901d200f431e80e30176050477281331f41048e0468093191636ba071c1650246038c1668fa48283042c0f181e903de07b473c8ed51c86047c98040e382ca0a043d540d38ace042c009815102ca01bc02d807d0146013432485e501c601747a98ec31e6e034c7ae40e980ba3f3c7ea8f931dbe3f6407880d383c60b0c20e80ab8e560842051c0190216008c928858280fb004c037802300fa42ac200407d821600a466080191a4e078c02d801300de16d468b85e5004618f42b38d2100fa024c0518649251602ac7578d231a5633d4639840719ca03a41648140814700a467f8651002601bc0148d210216330407880191a4e016c2da8d1702a205940a485670087078c6458c730086034c0518c89196601548a6415180b6052e2f580cc8293016c2f580190216160428880cc828727d44f883e113d9016e02d812681034c2c2dc40298052016e00c810b0a161602026c0190216160a014c01902163b6c2c140198032223402d80230026050c0a485370101006600981430aa600640148249009a23420a4c149003200a463481430aa6006401480130046052c124806e82972464491862d12390526446814900b71934009806f00b616d432885eb0aee195c0f2879701990526011810b08d619342f5865108ea17945ba835d0b8e01143168b8281f303e485582ac828b488c82240138046042c009810b08ee48e401183a7084a112c38a8e810b89042e10e810b01990506030846c821717ac844857d0d5103e6156902302a1033609080f88047008c23b865106b6008c91c84770b2a47c489580cd0216155406f410b85d6008c91c84770b0e16548f8912b269e0504285855506c2042a0a0c0230b2a050423b85bd083648e48f885870c16139c26282e28283008c1af84772472161c2da848500a24b94124407d9a4e10dc69040718a96160a011c0010b2a01c42de81410e124cdc38f807d0cc6008a03ed191203e0ec48a7407182821654895807112fe47c403e83cf03b6140c3b585510c52161a03ec071028a48844244071828a01f48c8922120da01c40df897903f60d720a2c5b50129050e2f586a0812b025499b4141a61e4ada09fc45912d904e634a868b0be104860b28120826b0cf458c4131800218cc519412f80022c22020c001008217ea096cfa9024204ae7d480f8824f1a84095812712e904ae09381298d3603e2093c6a10243000430193090002180c516411b825a2bea07bc92912061a3c07b41198d3610ba086c48d00550416000853881df183c3128fe081b325cc03dc00112be03e484082bb12de25b403d82df05d209cc4a78459049624dc86d85c904b61f9407787450c920a2c416896280f7041407c89370c6e4204000810d04e608f406c807a821b022c15d824b0555041e7448e4481f3000407c4105800222f407cc60312e903de99b8563099e0b8a077ce891e0102762c7862d0c2a0a3c178809c81c7000486840db808a2e0c7538aa881a7102c18140a38396028a068c49b0525033e000804124a503361f7871e8197123423440bf8c1e1a0c29d83ea817b20e499240b997f62fb41c28bca806f00dc01f8c9281470d8c205812f0dde028a05bc52b08b502ce065863707f502c651684af155102b61788a16814f)))) (q (q (ReplayFast.packedGroup 6 0x11201dc37d025e13a40008b751d12096c05c92c10b6645cc7e68f330a5602dc05e8b830d220d3401d92f681734b1c81788b6809f49942df85b716ea434402783b10cd6199412d825f058e02e2021c12f16ca01e406c837d091e16dc022859316ea010c3e340d988ca02ec03487b10fa215c429b853b231e2e0a062cb4b16ca2cb459d8be11816011200cc0230646000457b8afb0176006429d808d022a0d3c0628af51396070c0d88e8f04fa0a0413c8e9d19764764745401982ca000400c807901a61a742448817103e1ec43df87d71fee3d9495185710716072408881dd08ce432a069c0010cf61e14172808c8033119483885710f0a1f442c987b10031031611e90b3195205b42dd40c18002008c5ce40bb81760c8400280bb06463ad45ac40bb80022bf2056c46509d607ca04fc37106f2178a04dc6951f0d02663a882b881270004184408b937a284c59d8887008a1d6c51f408985d615ca03ec0050a1a40d203acb3b13ba027c554406996963fdc5ac405d800a006e00d8a1b135601a4090807d008a0174515809b0c1e1f5436f87c700ea289a02ec1210036017415d8a2480bb006c090807d008a286c4d5805d20ee287a03ec01b143626ac0908c5909d227ec03e8a190d620224512861f20ee1fe450f40898576048203ec01b1436048403480011456119404d861b0fa21f543b286df00fa289c3208627145e1a1c19786c50bde286419d9337015a031203ec0690c36048400d8075a0fe024c1f48a1880d3048445e8028803700040b2832100d2030482d8089227a022c8a2801d00360324063826d037e05344e54069864205940668c590002272c05d806900fa01d42828509013200a41048c7e80d30c8409880bb02ca0c840668c59000201d428490590052141404c806923822c1c2328c8c80d3059400080cd18b204b4284883d0bd209cc0b280cd18b2142403a80bb00020c844588165025a033462c883d20b2141404c8c8304f209f46408c850496114c2f58029064200048e08069160d02ee0b280cd18b2141409e40678d06019a05ccf891ea102d61f18b1881570ef403c40a3859e43f46e5871e804b2aa4516802500f1026e27c854c8133257c08d89ca812b21141e283d3079a3d22049c67514490246048827d05023272048cc9b05123932047c61b00fd014e0cb8052811b000496f40858c42104a03ec0010c6501ee45384e280f304145bf4073811a20a2038c62119e1019e30781f080bb13cc406405b820a2a32026cd1505023d1a020c0950b2100a60148a22807b019c2da883a8053008c5b2800115fe0c8475a896a804700044db40219dde0d4a00cd1cb1fed00263ab806e800b0014010896d001204a41f889748013002400c83450831002600c800921c20332004c96f12ce33440118029000a2584358800901b100a60028019124a03643119233210a437402285370676257c61e8961076e25a2011c96f000a03644ba9097102e253c30d8028800b00144b6802180820062002c00512e6052c095400592ca258c00c802106960014492402180320084842897480431a6c06640198032000e83b80028033000c4ba803d12da00640478022803325d44b1802112e625dc4b584f71166206433986ab00e1000e00c896d12ce000c4b2838d004225cc4b18461009a25ac20c88a5030e24da026c01912da00f44ba8509003225b401e897512ee259c0018965071a00844b9846100e640c44b74019819a01e40018965004225cc4b184610c32334409b89768007000c00c88bd083100660018967003225b44b1804d004225cc4bb92c51f0a189402d40198032000c4b38cd112ee00844b986ab129e30f430d896924aa0df47e1896f0c4e009449b401999a225dc0108973008a18943558009926e00944a7400392ce25dc01089730d5625d401e867b12da006434e88170012000c022400992ea017401e896d003225dc4b38c4512d20024079407184ce253a004c03d12da008400c800906e9017601e896d004225cc00c896312ee19ec4b5846520e203bc02dc5370a7601140c78968804301ec4bb896500420aec02e805b12dd0086010896712ca33444bb86ab12ea00f44b6801312d6258c1c2845f124a21ec4a7402180f625944bb807112da00844ba85eb01690086202807112da19cc34d806f00fa08fc022892500e225b4355894f07ca008203ec97512c601f433988b3102e1eec4a7407d807a13dc4b6801312d501e683f896e80e300f483b897480bb25b401e897500ba48ac4b3405d92da00f44ba900112ca14244b6896312d6017496e896880bb117c1c6803d12ea400427486ab0c3a19d402e861d0cea1e84876405d881e0f7c382819880b725b413a8962809b22f44b54041807a25d44b185a500821a1c1a2896b0fee41dc4b3404181b2259409f896d12c60e1c30e84ff12c100f62d28040800b033449b84610c3210144af863d007a25b433a8387009a25bc00285ef0a6a3a8a026c345120611fc87e89610a6e044c4b4842103d6026a01ec40512be00f416785950d2248cc99b860504ee3a849aa9183040d00f68a0804512c6118430c803d0bce25bc49b852900871f9c961403d8d4202d44b5837312cd008e011806e8053051c4b040238052195a00cc4e9006a1b22009c0190026042c0118071010a11d498940298b6a049a00cc0190046) (ReplayFast.packedGroup 6 0x6667791431b3a000c1919109205600ec0248ec91c12073c4ee4011801a01e4001832311a20c84002800b014a33bc08a834f068a0d3401484651ed6040c2ff91c7041d0036006800f80060c840088004801b00640018321000a00340078eb50be1003e001832321022cb40068b6d064200140058aa9001e091c21a83df16760e1c3e187e30f4602144ee400f80060c8c554800d01622e0c5b680451af21f6c3b1800e8033000c00683230002006484088d116da02c455484fb008a35e43ed876305522e0c007c00f163100660008e89003100ee07a88b7000600041ac8721016d00660018321000a0034191824b1d6a02c49238b74801b000c1908005001a17ac001832300222e0c58c833d0016004c00c8b4b22c21aac2f28b7513ba2cb40148aa901b6019461e8b3a803300342f58003064600445c185e516ea096c0058001092a2aa458c809d067a01142ca88650972006404480a91b321bac03a40198016125400685eb00060c8c58c8011170617945ba8aa9013a01142ca84b90a8e0004432825b165a004c85a835520560b64155803d06a630f495a4011a1fa002a006c00b0022144c006401180060c8c0008011170604541a682e504e601045ba92f704a63c82008c00306462aa4005801313ba2cb40148011169601ec59d80751632117c31081ab0f3a01c4208837d07d9004600980290d56000c1918aa900ca2cec0088045109e2c62001c05f0076010c35a801b0032000c28a8c588033010c355803b000203345848019019e1dd40098afb020a2a4c278861b11661ee440b404380022c2c1a2803b800200ec021801b00fa2c2a021c6b50076316400d850d000500ee00080cd025e00ec33d801906121a7440b8001025e033c355867315261eec0fc8045187a05e201dc12f0ce6033401d80010032033c0828309011a034c34e8af5102e2064358877d0ce6000454986210f7605e40d780448077000401a80c108ca04bc3398af50d62010c5494035803600ae75a8004801b17ac35186670cca45dc2db808121560ec412491730742003480793790c95002e0158c5900320c8c4ee802b18b2006419180bb0d5e002c027803503722db41be806900522c640ba8b8300762aa43b387df027501a60dc837d16da1d5403c80b12095013e005802b18b20064191804f00423bbc0eb8b6d170601e430b8068809f00ac62c801906462d2c05d804f1706045419d8b19076e14dc8c7404f98b200a419180a68077045419d8b19016a4dd2005c02b18b20064191803b01762cec0058b4b070a013c5c181151dde0d3c01489a1038602d45f08ea9008a028c1cf404f80320c8c0158c591676002c027802116da1874034c32322c202ec2ee8b18801700ac62c8019064600040058b83009e087401081db26da195c31a86d509b242f2005c49300320c8c0158c591676000408a8691069e0cec72781c3163202d45548075001635c49ba827d04f202643b4404f80320c8c0158c590052029c05d4019805631640978069017600ac62c804f0182027c35780010ce60c24069803b0d3a205c03b8019006a2a4c0fc817880ef034c34e881f0fae000405d85e5160601dc0bc926b0a6e14ec8c7808c80ef205c3d8881501a619cc05d80010dd62bec2468ff706fa01fa034c02b18b2013c060809f000202940348309020a119403b8493006a028423f8ffb0b6a12ca03bc02b18b2013c06080a500d204142328001061202ec04f801915f617cc2468695016601dc04a837d0b6a129c3da879107ba0a2414382811e2a1cbc77e409598b217cc2c987c90e8e025404b884d088a178a04bc747000221949b49345008a2084064809702f902563a380a500020a2414080b9012a42c40e040b9888a174c79d407798b217cc05280b90f92093c69b80770502174c7b440b986fa16d42538f2b06621ed2059c0a5000211fc03792ab02f101a60158068813f033c034cc59025d013e0158c590042033c0974021843a316400980a5245e15542a8804f0f2e069c3c484d700d2008424186eb262231ec3e44021843a0004064810900420d72034c189262201da027c01318b2456c08190a922121f22015ceb50a1600ac01dc00115ee0c8c596402b89d200ec0148507009e458405d800100d20c8c57d848d0056034c2f2869d1606205c40a87b11fee0df41c2817900ff01fc2ca8343021a023203fd00500020c8c45880bb0d5e01142c786d705de01fc223808c80ff0454348834f069a0b3c2398d7b083d00ae24684e90d5e04142f984650d2a00ac055804501de01fc046402b8b2613a40008865013e023401588b2813f1494261890280d313a401d80290a0e013c05d812f1696123403485f300f2164c232809f1706045419d8b1913ba15041db409f817e1474462804480d302ec2838b4b025e13a401d8029009e17945ba8069070a2cec04f8b8313ba029e0ba8b18813f234431c4069969604bc05d80690f6a1ebc3f58763013e045419d8b19037a277204fc02917061f4c053919a809f02ec00080cf0bea17c45b68139165a23445a583890196011442f824726d20f7c04f80b3233618ac5c1403b89d200ec0678eb5165a2db4554850716960e2492c91d700d1010e1708212807702ec28685070a1613a400c80c50df62d2c24688d1025e00045b28b2d0d5e010c554804f06fa0e6c01d84fb25d2)) (q (ReplayFast.packedGroup 6 0x33c0048308800f002c003805d019e1bac00180cf000a0024011800b011a19ec34e881f0fae0174052806f02f2035c85582bd0a5e262429b85070681002e002808d0cf61a7440f87d7103a1e4440b87b1019e1654355801b000602940068023021a002c61e8179070a117c5e1918107ba088c01c871100ca27ea006c0cf0013002402e400b80062882004c50b0041001e0018a1e800b0004003801506fe0c240678007002a0dfc00290fd0d224a4434d86730006008c50d89fb011e016c172850100c6149a002c001019e002407b8005023100260678009045a4cda004c0cf0b2a002407b8605000a1a6c24f85ed00d5002606785950d2219c41d882f6800f0d14067806f24621a4487e86c711fe42ac00381e50016175400485b5059e18ac1e08003022a26ac50d8357002e040c1e3400ba1fa033c03788f9266e4a443488ad3000219cc0118179020a024c0064007a1fa033c03788f9266e4a443488673000e2b4c000800b004605e4082800d8fb21512005c3b111fe13a42498231001e172c25b400980120034117800b0002001c002869111e6005431580c9018e0bac32986ed010e03f4158934900b23424037832f0115002600682e50002004c2df85b711fe0ec4855866b0cca1764004800f00a2006400880a5078213bc23d890b18c206fc1e3810713550066063862a8023002406f864d05aa1b12006c0110b6e19940064011a152192a006c5bf0b6e19ac1b7400b89be0b9437e40098dba1b0a003c0070002005431582eb0c99001e2498005001a002c1cb92790bd60e7405785af0bca22d40048415000d003600585af072e0e540028011001a486c1aa8114801b00343724011872e0e543e78693041a0494944815680174994105800a801f015493e400d8d820452005c00d21ba00542e882a3000a45c4348862b231e124c31b81450aae49f4005400da1ba00542e8801d003e1284066400b80de001e001808a800b165499b8007000a1c7c99b839d072e0454832802d04721b641aa92fd20ea1b040d94005a66e1654002800791f216f2002c0132256174438f8041266e175445a80050ca20bac4bc922107de136a002c417004e4a7c14d40038016000c00580050022000483c859f046a39c2001c0030646003c01a8b830d56003403c803d00520014008800113ba2aa40038b1905c20cf40ba80bb092a06ac34a8e4f18ae202a005c0030646003c01a8b830d56003403c800100224da41388b75046e189c303802f004900160018321000a0004008800d014a002c86b823d04e609c4868835d0192037400e8031043a47041e0902b029e05b401585f28017000c190800d001600ac03c400b814a000c1908005001e0c8c0058b83169a316483f8515006e2dba005c0030642001400580190a96099200cc0a500060c84014803b0056000c191801880770034052802908ca000c190800500160004008936920fe268434a849b1c9e0b4c1ae8205266e15d402280ab008d00665a580ad16d90046006800306460c84000801100320cec002803f0a2601e40218b1905e200ec24a8775005202942f985f508ca1a3c2c980f71552236c02b804525ee1d5c153847f18a5010e0018321000a002c00680030642001401f85130646001c00680030642001401f851306462c645c18019000242d40d587ff22621dd401486ab00f2202c052848708ca312413e8646807f000c190800500320cec008800d064600040158079007a00a4052800b0be617d44d084650b2600fc5c1868300ce15e402285370c0e1524680403f802200340018321005617cc34a803d134202940149161064601e40038185163100f60018321000a08742858217001500ee00183210016001201bc0ad005100660018321006a001400c8011001a00dc01d85f30d2a17d42c9804b034e068428380e680770d6c01bc003064200d4002801906ba00dc10e819f20aa20ac7af89a0806f0064001809106020bfc67082891e69006601b86690cce004400c800d0bea07642f94037806e000c190800502b206fc0018321000a00ec2638d01001500ee0018323001a004408a8321000a3ad401d8b8300f202942fa800b0042126c014825108ca00f409a8f42807b000c140827905fa3c6c1b78d0e8077000c19080051d6a00041ae819321aa08740ca884d0f06268201bc0030642055400240198d3e3162008c00d0006004413e827905fa006401b804d23b23e4201bc00d002209e400182fd00320ec40088003006e003413c82fd0032391488480370022391408188bb018609f400183011cbe07fc006827905fa006412d83230002058c0cb9043014a3ec45ba83c90d2a0b447d184d3058d00de006801104f2000c17e80190602096c140832300020b54399889910c60d6417693c901c203ec0848ca518f200dc08b91a1032231645ba869505a20344005403780220a0466280030642324c01b81cf007632ec0ee8896807700441408d3b198a000c1808ca504ae01841908001023e4c1404181a910ba035426581e3086201ca00cc8b701ea3c7416a90a68023000c1908323002201b400c804d022a0014821813517050066008806d06aa3912008ccef00060c840008005228636740088c5900a6067c0ce8e551d9238240ef810f01ca073c01f90ca8023000c190800519de000400880190192031c10d810110d1) (q (ReplayFast.packedGroup 2 0x294003869d103a205436f9005008a002c515860f254233dc12a846506760b7c6ee8022801701140048005011a19ec34e881d0fd6205c00180cf0ce6002c513862d044a1fec17e87bb13f9002e02e8593242e17949328081045e42ac1d880330456164c08e81d90d2a177c04d81e509a603fa003c0070013) (ReplayFast.packedGroup 0 0x1a8003145a000400a8009000a023433d805d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33735 : (runProg 6 (evenMask 217) (s33735,get4 s33735 0) p33735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h84 h94 h96 h100 h107 h119
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s33735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5061 u84 84) u86 86) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1922,Z5773,Z1922,Z1922⟩,⟨Z2744,Z7092,Z2744,Z2744⟩⟩,⟨⟨Z178,(R Z4112 u78 78),Z178,Z178⟩,⟨(R u28 Z978 28),(R Z5177 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2078 u100 100),Z6734,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3029 57),Z7308,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4560,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1349 28),(R (R Z5321 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2267 u43 43),Z6833,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3388,(R Z7499 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z562 28),(R Z4839 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1717,(R (R Z5416 u26 26) u90 90),Z1717,Z1717⟩,⟨(R (R Z2503 u110 110) u128 128),Z6932,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3642,Z7667,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u78 78),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1972 u110 110),Z5868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z2792 62),Z7149,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,(R Z4188 u84 84),Z268,Z268⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z6759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7364,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4724,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1402 28),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2319 u46 46),Z6863,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3447,Z7540,Z3447,Z3447⟩⟩,⟨⟨(R Z593 u92 92),Z4887,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1760 u100 100),Z5502,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z6978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,Z7715,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3975 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z877,(R (R Z5114 u84 84) u93 93),Z877,Z877⟩,⟨Z1998,Z6273,Z1998,Z1998⟩,⟨(R (R Z2899 u52 52) u64 64),Z7190,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4288 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5248 u86 86) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2219 107),Z6786,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3256,Z7405,Z3256,Z3256⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4760 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1577 u32 32),(R (R Z5375 u26 26) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2415,(R Z6881 u52 52),Z2415,Z2415⟩,⟨Z3505,Z7599,Z3505,Z3505⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1814 u100 100),(R Z5669 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z7041,Z2613,Z2613⟩,⟨Z3737,Z7784,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5151 u84 84),Z940,Z940⟩,⟨Z2042,Z6579,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7259,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4356,Z334,Z334⟩,⟨Z1195,(R Z5290 u86 86),Z1195,Z1195⟩,⟨(R u107 Z2238 107),Z6809,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3337,Z7462,Z3337,Z3337⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1663 1),(R (R Z5399 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,(R Z6899 u52 52),Z2441,Z2441⟩,⟨Z3586,Z7619,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4954 u78 78) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,(R Z5707 u100 100),Z1879,Z1879⟩,⟨(R Z2664 u119 119),Z7070,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3780,(R Z7813 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,(R (R Z5066 u84 84) u86 86),Z771,Z771⟩,⟨Z1928,Z5785,Z1928,Z1928⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7105 u52 52),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 Z987 28),(R Z5188 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2082 u100 100),Z6741,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3046 121),Z7316,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R (R Z5325 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2274 107),(R Z6837 u52 52),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3415,Z7508,Z3415,Z3415⟩⟩,⟨⟨(R u28 Z566 28),(R Z4846 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1726,(R Z5446 u100 100),Z1726,Z1726⟩,⟨Z2507,Z6939,Z2507,Z2507⟩,⟨Z3649,(R Z7676 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5872,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2831,Z7160,Z2831,Z2831⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4240 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1082,(R (R (R Z5206 u26 26) u86 86) u90 90),Z1082,Z1082⟩,⟨(R Z2159 u46 46),Z6765,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7373,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R Z4740 u78 78),Z436,Z436⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z2336,(R Z6867 u52 52),Z2336,Z2336⟩,⟨Z3458,Z7553,Z3458,Z3458⟩⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4904 u78 78) u84 84) u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1764 u100 100),(R Z5549 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2581 u52 52),(R Z6990 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3690,Z7719,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3986 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5131 u84 84) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2016 71),Z6429,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2923,Z7204,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4298 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5255 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2223 107),Z6794,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7421 u52 52),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z514,(R Z4765 u84 84),Z514,Z514⟩,⟨(R u96 Z1585 96),(R (R Z5379 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2427 u43 43),Z6886,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩,⟨⟨Z653,(R (R Z4931 u78 78) u86 86),Z653,Z653⟩,⟨Z1823,(R Z5684 u100 100),Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z7049,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3754,Z7788,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,(R Z5156 u84 84),Z956,Z956⟩,⟨Z2052,Z6716,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z7272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4420 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1217 96),(R Z5301 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨Z3355,Z7474,Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R Z4791 u26 26) u90 90),Z548,Z548⟩,⟨(R u65 Z1689 65),(R (R Z5404 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6905,Z2459,Z2459⟩,⟨Z3594,Z7623,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5000 u78 78) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,Z5728,Z1897,Z1897⟩,⟨Z2697,Z7076,Z2697,Z2697⟩,⟨Z3787,(R Z7822 u119 119),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u32 32),(R (R Z5070 u84 84) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1948 u46 46),Z5834,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2777 62),Z7114,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5192 u84 84),Z1038,Z1038⟩,⟨(R u57 Z2100 57),Z6745,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7336,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1386,Z1386⟩,⟨Z2281,Z6852,Z2281,Z2281⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨Z576,Z4856,Z576,Z576⟩,⟨Z1743,(R Z5452 u100 100),Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z6953,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R Z7703 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R (R Z5088 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z7175,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4256 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1092,(R Z5214 u86 86),Z1092,Z1092⟩,⟨Z2177,Z6770,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7384,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z462,(R Z4749 u78 78),Z462,Z462⟩,⟨Z1461,(R (R Z5363 u26 26) u90 90),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z6871,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,Z7572,Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R (R Z4909 u78 78) u84 84) u100 100),Z609,Z609⟩,⟨Z1771,(R Z5655 u100 100),Z1771,Z1771⟩,⟨Z2590,Z7022,Z2590,Z2590⟩,⟨Z3708,(R Z7728 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5136 u84 84) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2030,Z6471,Z2030,Z2030⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z7221,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4308 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5262 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),Z6800,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,Z7437,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4772 u86 86) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1597,(R (R Z5391 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u107 Z2432 107),Z6890,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z7610 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4944 u26 26) u78 78) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1831,(R Z5692 u100 100),Z1831,Z1831⟩,⟨Z2648,Z7056,Z2648,Z2648⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,(R Z4064 u78 78),Z159,Z159⟩,⟨(R Z967 u84 84),(R Z5169 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2058,Z6722,Z2058,Z2058⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7293,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4487 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5310 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z6817 u119 119),Z2256,Z2256⟩,⟨Z3373,(R Z7478 u119 119),Z3373,Z3373⟩⟩,⟨⟨Z553,(R (R Z4795 u26 26) u90 90),Z553,Z553⟩,⟨(R u65 Z1698 65),(R (R Z5408 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6919,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3608,Z7635,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z733 71),(R Z5034 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,Z5740,Z1902,Z1902⟩,⟨(R (R Z2716 u84 84) u100 100),Z7082,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3805,(R Z7831 u119 119),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z794 96),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z7139,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4179 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R (R Z5197 u26 26) u86 86) u90 90),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7347,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5338 u26 26) u90 90) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,⟨Z3441,Z7533,Z3441,Z3441⟩⟩,⟨⟨Z583,Z4863,Z583,Z583⟩,⟨Z1756,Z5490,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7708,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5098 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6079,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4276 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),(R Z5219 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6776,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3231,(R Z7393 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4753 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R (R Z5370 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2403,Z6875,Z2403,Z2403⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R Z4917 u78 78) u84 84),Z621,Z621⟩,⟨(R Z1789 u43 43),(R Z5661 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7026 u119 119),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3727,Z7779,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z5145 u84 84),Z924,Z924⟩,⟨Z2035,Z6509,Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z7232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4332,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5270 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2234 107),(R Z6804 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3325,Z7456,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z526 107),(R Z4781 u86 86),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 Z1640 96),(R (R Z5395 u26 26) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,⟨Z3547,Z7615,Z3547,Z3547⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4948 u26 26) u78 78) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1842 u52 52),(R Z5702 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2660 u119 119),Z7063,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3763,(R Z7802 u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R Z4092 u78 78),Z163,Z163⟩,⟨(R u28 Z972 28),(R Z5173 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2071,(R Z6729 u52 52),Z2071,Z2071⟩,⟨Z3018,Z7300,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4516,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5316 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2260,Z6825,Z2260,Z2260⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z4799 u93 93),Z557,Z557⟩,⟨(R u65 Z1704 65),(R (R Z5412 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6925,Z2487,Z2487⟩,⟨Z3613,Z7639,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5056 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,Z5750,Z1914,Z1914⟩,⟨Z2735,Z7088,Z2735,Z2735⟩,⟨Z3823,Z7837,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z5062 u84 84) u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨Z2764,(R Z7093 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R Z188 u84 84),(R Z4120 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 Z981 28),(R Z5182 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2079 u100 100),Z6735,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3031 57),Z7309,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4568,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1350 28),(R (R Z5322 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u107 Z2269 107),Z6834,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3390,Z7504,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z563 28),(R Z4841 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1720,(R (R Z5417 u26 26) u90 90),Z1720,Z1720⟩,⟨(R (R Z2504 u110 110) u128 128),Z6933,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3644,Z7673,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R (R (R Z5081 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨(R Z1973 u118 118),Z5869,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2826,Z7152,Z2826,Z2826⟩⟩,⟨⟨Z269,(R (R (R Z4192 u26 26) u86 86) u90 90),Z269,Z269⟩,⟨Z1077,(R (R (R Z5203 u26 26) u86 86) u90 90),Z1077,Z1077⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7366,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2320 u46 46),Z6864,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3452,Z7541,Z3452,Z3452⟩⟩,⟨⟨(R Z595 u92 92),Z4891,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1761 u100 100),(R (R Z5524 u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2551 121),(R Z6980 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,(R Z7716 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u26 26),(R (R Z5127 u84 84) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2007 71),Z6325,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7195,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4292 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z5251 u86 86) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2220 107),Z6787,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7416,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4761 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1578 u32 32),(R (R Z5376 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2417,(R (R Z6883 u52 52) u119 119),Z2417,Z2417⟩,⟨Z3506,Z7600,Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4922 u78 78) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1819,(R Z5670 u100 100),Z1819,Z1819⟩,⟨Z2632,Z7045,Z2632,Z2632⟩,⟨Z3738,(R Z7785 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R Z5152 u84 84),Z941,Z941⟩,⟨Z2044,Z6673,Z2044,Z2044⟩,⟨(R u57 Z2948 57),Z7261,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u32 32),(R Z5296 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2239 107),Z6810,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩,⟨⟨Z540,(R (R (R Z4787 u26 26) u90 90) u100 100),Z540,Z540⟩,⟨(R u1 Z1666 1),(R (R Z5400 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),(R Z6900 u119 119),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3589,Z7620,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4991 u78 78) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R Z2665 u119 119),Z7071,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3782,Z7818,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z5067 u84 84) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1931,Z5788,Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),Z7107,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4136 u84 84) u93 93),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z993 u52 52),(R Z5189 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7318 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z386,Z4628,Z386,Z386⟩,⟨Z1381,(R (R Z5326 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2275 107),(R Z6838 u119 119),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3422,(R Z7510 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z568,(R Z4847 u100 100),Z568,Z568⟩,⟨Z1727,(R Z5447 u100 100),Z1727,Z1727⟩,⟨(R u57 Z2509 57),Z6940,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7677 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5953,Z1977,Z1977⟩,⟨Z2834,(R Z7168 u52 52),Z2834,Z2834⟩⟩,⟨⟨(R Z295 u78 78),(R Z4244 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1083,(R (R (R Z5207 u26 26) u86 86) u90 90),Z1083,Z1083⟩,⟨(R Z2161 u46 46),Z6766,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7377,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z440,(R Z4744 u78 78),Z440,Z440⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R (R Z5360 u26 26) u90 90) u100 100),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2339,(R Z6868 u119 119),Z2339,Z2339⟩,⟨Z3469,Z7557,Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R (R (R Z4905 u26 26) u78 78) u84 84) u90 90),Z599,Z599⟩,⟨Z1765,(R Z5564 u93 93),Z1765,Z1765⟩,⟨(R Z2582 u52 52),Z7003,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3691,Z7720,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5132 u84 84) u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6443 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),Z7209,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4299 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z5256 u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),Z6795,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7427,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4766 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 Z1586 96),(R (R Z5380 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u107 Z2428 107),Z6887,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,Z7606,Z3521,Z3521⟩⟩,⟨⟨Z654,(R (R (R Z4937 u26 26) u78 78) u90 90),Z654,Z654⟩,⟨Z1825,(R Z5685 u100 100),Z1825,Z1825⟩,⟨Z2642,Z7053,Z2642,Z2642⟩,⟨Z3756,Z7791,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5165 u84 84),Z958,Z958⟩,⟨Z2053,Z6717,Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z7278,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4469 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1228 96),(R Z5305 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2253,Z6814,Z2253,Z2253⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4792 u26 26) u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),(R (R Z5405 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6906,Z2461,Z2461⟩,⟨Z3595,(R Z7625 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z5005 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,Z5729,Z1898,Z1898⟩,⟨Z2703,Z7077,Z2703,Z2703⟩,⟨Z3789,Z7823,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u32 32),(R (R Z5071 u84 84) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1949 u46 46),Z5837,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2780 62),(R Z7117 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R (R Z5193 u26 26) u86 86) u90 90),Z1044,Z1044⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6746 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3057 121),Z7337,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4672,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1387,Z1387⟩,⟨Z2284,Z6853,Z2284,Z2284⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩,⟨⟨Z577,Z4857,Z577,Z577⟩,⟨Z1744,Z5460,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6954,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7705,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5090 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z6031,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z7176,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1098 u30 30),(R Z5215 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6772,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7385,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4750 u78 78),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1464,(R (R Z5366 u26 26) u90 90),Z1464,Z1464⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6872 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3473,(R Z7576 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z611,(R (R Z4910 u78 78) u84 84),Z611,Z611⟩,⟨Z1777,(R Z5657 u100 100),Z1777,Z1777⟩,⟨Z2596,Z7023,Z2596,Z2596⟩,⟨Z3710,(R (R Z7732 u52 52) u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5138 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2031,Z6473,Z2031,Z2031⟩,⟨(R (R Z2930 u118 118) u128 128),Z7223,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4310 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5264 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3321,Z7438,Z3321,Z3321⟩⟩,⟨⟨Z522,(R Z4777 u86 86),Z522,Z522⟩,⟨(R Z1605 u93 93),(R (R Z5392 u26 26) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2433 107),Z6892,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,Z7612,Z3534,Z3534⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4945 u26 26) u78 78) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1833,(R Z5698 u100 100),Z1833,Z1833⟩,⟨Z2649,Z7060,Z2649,Z2649⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4076 u78 78) u100 100),Z160,Z160⟩,⟨(R Z968 u84 84),(R Z5170 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2059,Z6724,Z2059,Z2059⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7294,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4488 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5312 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2257,Z6818,Z2257,Z2257⟩,⟨Z3375,Z7480,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4796 u26 26) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1700 65),(R (R Z5409 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6920,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,Z7636,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R Z5049 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1905,Z5744,Z1905,Z1905⟩,⟨(R (R Z2717 u84 84) u100 100),Z7083,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3806,Z7833,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z801 96),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7145,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5198 u26 26) u86 86) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6751,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,Z7349,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4712,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z5339 u26 26) u90 90) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,⟨Z3443,Z7534,Z3443,Z3443⟩⟩,⟨⟨Z585,Z4866,Z585,Z585⟩,⟨Z1757,Z5491,Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6965,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,Z7712,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5101 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6245,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,Z7184,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4282 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5220 u86 86),Z1129,Z1129⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6777 u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z3232 u64 64),Z7398,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4754 u84 84) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1553,(R (R Z5371 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2404,(R Z6876 u52 52),Z2404,Z2404⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R Z4918 u78 78) u84 84),Z623,Z623⟩,⟨(R Z1790 u43 43),(R Z5665 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2610 u122 122),Z7028,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3729,(R Z7780 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨Z2036,Z6511,Z2036,Z2036⟩,⟨(R u57 Z2942 57),Z7234,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4340,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5273 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2235 107),(R Z6805 u119 119),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z529 107),(R Z4782 u86 86),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5396 u26 26) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u107 Z2438 107),Z6896,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,(R Z7616 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R (R Z4949 u26 26) u78 78) u90 90),Z705,Z705⟩,⟨(R Z1843 u52 52),(R Z5703 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2661 u119 119),(R Z7067 u119 119),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3775,Z7803,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R Z4096 u78 78),Z164,Z164⟩,⟨Z973,(R Z5174 u84 84),Z973,Z973⟩,⟨Z2072,Z6731,Z2072,Z2072⟩,⟨(R u57 Z3019 57),Z7301,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4532,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1343 28),(R (R Z5317 u26 26) u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2261,Z6826,Z2261,Z2261⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z558 28),(R Z4801 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1706,(R (R Z5413 u26 26) u90 90),Z1706,Z1706⟩,⟨Z2489,Z6926,Z2489,Z2489⟩,⟨Z3620,(R Z7641 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨Z2740,Z7089,Z2740,Z2740⟩,⟨Z3824,(R Z7844 u52 52),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z5063 u84 84) u86 86),Z758,Z758⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7096,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4124 u84 84) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z982,(R Z5186 u84 84),Z982,Z982⟩,⟨Z2080,Z6737,Z2080,Z2080⟩,⟨(R u57 Z3033 57),Z7313,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4576,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5323 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z6835,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3412,Z7506,Z3412,Z3412⟩⟩,⟨⟨Z564,(R Z4842 u100 100),Z564,Z564⟩,⟨Z1723,(R Z5423 u93 93),Z1723,Z1723⟩,⟨(R Z2505 u128 128),Z6934,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3645,Z7674,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5870,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2827,Z7158,Z2827,Z2827⟩⟩,⟨⟨Z270,(R Z4224 u86 86),Z270,Z270⟩,⟨Z1079,(R (R (R Z5204 u26 26) u86 86) u90 90),Z1079,Z1079⟩,⟨Z2151,(R Z6762 u52 52),Z2151,Z2151⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7368 u52 52),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1404 28),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2332,Z6865,Z2332,Z2332⟩,⟨Z3454,Z7546,Z3454,Z3454⟩⟩,⟨⟨(R Z596 u92 92),Z4893,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1762 u100 100),(R (R Z5530 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,⟨Z3682,(R Z7717 u119 119),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,(R (R Z5128 u84 84) u100 100),Z887,Z887⟩,⟨(R u71 Z2010 71),Z6327,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7196,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4294 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5252 u86 86) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2221 107),(R Z6791 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7417,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z493,(R Z4763 u84 84),Z493,Z493⟩,⟨Z1579,(R (R Z5377 u26 26) u90 90),Z1579,Z1579⟩,⟨(R Z2423 u43 43),Z6884,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3515,Z7601,Z3515,Z3515⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4926 u78 78) u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1820,(R Z5671 u100 100),Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z7047,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z7786 u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z5154 u84 84),Z942,Z942⟩,⟨Z2047,Z6713,Z2047,Z2047⟩,⟨(R u121 Z2955 121),(R Z7263 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4364,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R Z5299 u86 86),Z1205,Z1205⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,Z7471,Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R Z4788 u26 26) u90 90),Z546,Z546⟩,⟨(R u1 Z1672 1),(R (R Z5401 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z6901,Z2451,Z2451⟩,⟨Z3591,(R Z7621 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4992 u78 78) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨Z2693,Z7074,Z2693,Z2693⟩,⟨Z3783,Z7819,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,(R (R Z5068 u84 84) u86 86),Z780,Z780⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R (R Z2771 u119 119) u125 125),Z7112,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4143 u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4636,Z387,Z387⟩,⟨Z1384,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1384,Z1384⟩,⟨(R u107 Z2278 107),Z6850,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩,⟨⟨Z573,Z4849,Z573,Z573⟩,⟨Z1729,(R Z5449 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6941,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7681 u119 119),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z6005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z7173,Z2836,Z2836⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4252 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1086,(R (R Z5210 u86 86) u100 100),Z1086,Z1086⟩,⟨(R Z2162 u46 46),Z6767,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7381 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z453,(R Z4746 u78 78),Z453,Z453⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6869,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,Z7558,Z3470,Z3470⟩⟩,⟨⟨Z602,(R (R Z4906 u78 78) u84 84),Z602,Z602⟩,⟨Z1766,(R Z5576 u93 93),Z1766,Z1766⟩,⟨(R Z2586 u52 52),Z7010,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3696,(R Z7722 u119 119),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5134 u84 84) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2021 71),Z6449,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z7216,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4300 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5258 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2225 107),Z6798,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u43 43),(R Z4767 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 Z1588 96),(R (R Z5381 u26 26) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,Z6888,Z2430,Z2430⟩,⟨Z3522,Z7607,Z3522,Z3522⟩⟩,⟨⟨Z657,(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),Z657,Z657⟩,⟨Z1827,(R Z5689 u100 100),Z1827,Z1827⟩,⟨Z2643,Z7054,Z2643,Z2643⟩,⟨Z3757,(R Z7792 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4056 u78 78) u86 86),Z141,Z141⟩,⟨(R Z964 u84 84),(R Z5166 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2054,Z6719,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z7279,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5307 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2254,Z6815,Z2254,Z2254⟩,⟨Z3359,Z7476,Z3359,Z3359⟩⟩,⟨⟨Z551,(R (R Z4793 u26 26) u90 90),Z551,Z551⟩,⟨(R u65 Z1694 65),(R (R Z5406 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6911,Z2463,Z2463⟩,⟨Z3596,(R Z7630 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5010 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨(R Z2713 u100 100),Z7078,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3801,(R Z7825 u52 52),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),(R (R Z5072 u84 84) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1950 u46 46),Z5848,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2781 62),Z7122,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7339,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4680,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1388 u92 92),(R (R (R Z5336 u26 26) u90 90) u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,(R Z6854 u52 52),Z2287,Z2287⟩,⟨Z3430,Z7518,Z3430,Z3430⟩⟩,⟨⟨Z579,Z4861,Z579,Z579⟩,⟨Z1746,Z5466,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6955,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3661,Z7706,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5091 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z6045,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z7177,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1100 u30 30),(R Z5216 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6773,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3211,(R Z7386 u52 52),Z3211,Z3211⟩⟩,⟨⟨Z470,(R (R Z4751 u84 84) u86 86),Z470,Z470⟩,⟨(R Z1469 u30 30),(R (R Z5367 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),(R Z6873 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z7579,Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z4911 u78 78) u84 84),Z615,Z615⟩,⟨(R Z1787 u43 43),(R Z5659 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2602,Z7024,Z2602,Z2602⟩,⟨Z3712,Z7770,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5142 u84 84),Z917,Z917⟩,⟨Z2032,(R Z6489 u119 119),Z2032,Z2032⟩,⟨(R u57 Z2938 57),(R Z7225 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4312 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5265 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2232 107),Z6802,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z7454,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z523 107),(R Z4778 u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5393 u26 26) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2434 107),Z6893,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,Z7613,Z3545,Z3545⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4946 u26 26) u78 78) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1836,(R Z5699 u100 100),Z1836,Z1836⟩,⟨Z2655,Z7061,Z2655,Z2655⟩,⟨Z3761,Z7800,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z161,(R Z4080 u78 78),Z161,Z161⟩,⟨Z969,(R Z5171 u84 84),Z969,Z969⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7295,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4500 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z6822,Z2258,Z2258⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨Z555,(R (R Z4797 u26 26) u90 90),Z555,Z555⟩,⟨(R u65 Z1701 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6921,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,Z7637,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R Z5052 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1909,Z5747,Z1909,Z1909⟩,⟨(R (R Z2718 u84 84) u100 100),Z7084,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3808,(R Z7835 u52 52),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z803 96),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z7147,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,(R Z4183 u84 84),Z247,Z247⟩,⟨(R Z1072 u86 86),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6753,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7351 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4716,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5352 u26 26) u90 90) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2316 u46 46),(R Z6861 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,(R Z7537 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z587,Z4877,Z587,Z587⟩,⟨Z1758,Z5492,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6969 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z7713,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R (R Z5111 u84 84) u93 93),Z859,Z859⟩,⟨(R u7 Z1996 7),Z6269,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z7185,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4284 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2216 107),Z6779,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3233 u64 64),Z7400,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4756 u84 84) u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1566,(R (R Z5372 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2405,(R Z6879 u52 52),Z2405,Z2405⟩,⟨Z3501,(R Z7586 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R Z4919 u78 78) u84 84),Z625,Z625⟩,⟨(R Z1791 u43 43),(R Z5666 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7037,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3733,Z7782,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4023,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5149 u84 84),Z935,Z935⟩,⟨Z2038,(R Z6529 u119 119),Z2038,Z2038⟩,⟨(R u57 Z2943 57),Z7242,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4344,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1177 u119 119),(R Z5275 u86 86),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u107 Z2236 107),Z6806,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3328,Z7458,Z3328,Z3328⟩⟩,⟨⟨Z531,(R Z4783 u86 86),Z531,Z531⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5397 u26 26) u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2439 107),Z6897,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3581,(R Z7617 u119 119),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u52 52),(R Z5704 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2662 u119 119),Z7068,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3776,Z7808,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z165,(R Z4100 u78 78),Z165,Z165⟩,⟨(R u28 Z975 28),(R Z5175 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2076,Z6732,Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z7302,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4540,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1346 28),(R (R Z5319 u26 26) u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2262,Z6831,Z2262,Z2262⟩,⟨Z3385,Z7497,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z560 28),(R Z4824 u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1712,(R (R Z5414 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2498,Z6927,Z2498,Z2498⟩,⟨Z3627,Z7654,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u84 84) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1920,Z5770,Z1920,Z1920⟩,⟨Z2741,Z7090,Z2741,Z2741⟩,⟨Z3825,(R Z7849 u52 52),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,(R (R Z5065 u84 84) u86 86),Z762,Z762⟩,⟨Z1925,Z5784,Z1925,Z1925⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7101,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z984 28),(R Z5187 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2081 u100 100),Z6740,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3045 121),Z7314,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4588,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,(R (R Z5324 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2272 107),Z6836,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3413,Z7507,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z565 28),(R Z4843 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1724,(R Z5444 u100 100),Z1724,Z1724⟩,⟨(R (R Z2506 u110 110) u128 128),Z6938,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3647,Z7675,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5871,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2830,Z7159,Z2830,Z2830⟩⟩,⟨⟨Z286,(R Z4232 u86 86),Z286,Z286⟩,⟨Z1080,(R (R (R Z5205 u26 26) u86 86) u90 90),Z1080,Z1080⟩,⟨(R Z2157 u46 46),Z6764,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7371,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4739 u78 78) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1414 28),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,⟨Z3456,Z7552,Z3456,Z3456⟩⟩,⟨⟨(R Z597 u92 92),Z4898,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1763,(R (R Z5531 u93 93) u100 100),Z1763,Z1763⟩,⟨Z2566,Z6988,Z2566,Z2566⟩,⟨Z3689,Z7718,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),(R (R Z5130 u84 84) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2012 71),(R Z6395 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7203,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4297 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5254 u86 86) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2222 107),Z6793,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7420,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z499,(R Z4764 u84 84),Z499,Z499⟩,⟨(R u96 Z1584 96),(R (R Z5378 u26 26) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2426 u43 43),Z6885,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,(R Z7603 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4927 u78 78) u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1822,(R Z5683 u100 100),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z7048,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3750,Z7787,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5155 u84 84),Z943,Z943⟩,⟨Z2048,Z6715,Z2048,Z2048⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4408 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R Z5300 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7473 u119 119),Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R Z4789 u26 26) u90 90),Z547,Z547⟩,⟨Z1680,(R (R Z5402 u26 26) u90 90),Z1680,Z1680⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,⟨Z3593,(R Z7622 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4996 u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,Z5715,Z1895,Z1895⟩,⟨Z2694,Z7075,Z2694,Z2694⟩,⟨Z3784,Z7820,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u32 32),(R (R Z5069 u84 84) u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1945 u46 46),Z5833,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2774 62),Z7113,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4144 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5191 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6744,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),(R Z7330 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1385,Z1385⟩,⟨Z2280,Z6851,Z2280,Z2280⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩,⟨⟨Z574,Z4852,Z574,Z574⟩,⟨Z1735,(R Z5451 u100 100),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6951,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,Z7699,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z6007,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,Z7174,Z2838,Z2838⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4254 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1088,(R Z5212 u86 86),Z1088,Z1088⟩,⟨Z2171,Z6768,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7383,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4748 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6870,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,Z7567,Z3471,Z3471⟩⟩,⟨⟨Z605,(R (R (R Z4907 u78 78) u84 84) u93 93),Z605,Z605⟩,⟨Z1768,(R Z5586 u93 93),Z1768,Z1768⟩,⟨Z2589,Z7016,Z2589,Z2589⟩,⟨Z3707,(R Z7725 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5135 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2024 u119 119),Z6469,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2927 u118 118) u119 119),Z7219,(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4306 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5260 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z6799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,Z7431,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4768 u26 26) u86 86) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1589 96),(R (R Z5390 u26 26) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2431,Z6889,Z2431,Z2431⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩,⟨⟨Z663,(R (R (R Z4942 u26 26) u78 78) u90 90),Z663,Z663⟩,⟨Z1829,(R Z5691 u100 100),Z1829,Z1829⟩,⟨Z2647,Z7055,Z2647,Z2647⟩,⟨Z3758,Z7797,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4060 u26 26) u78 78) u90 90),Z158,Z158⟩,⟨(R Z966 u84 84),(R Z5167 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2055,Z6720,Z2055,Z2055⟩,⟨(R u121 Z2963 121),(R Z7281 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4484 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5308 u86 86),Z1235,Z1235⟩,⟨Z2255,(R Z6816 u52 52),Z2255,Z2255⟩,⟨Z3372,(R Z7477 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4794 u26 26) u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1695 65),(R (R Z5407 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6918,Z2472,Z2472⟩,⟨Z3606,(R (R Z7632 u52 52) u119 119),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z5019 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,Z5739,Z1900,Z1900⟩,⟨(R (R Z2715 u84 84) u100 100),Z7079,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3803,(R Z7828 u52 52),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,(R (R (R Z5073 u26 26) u84 84) u90 90),Z791,Z791⟩,⟨Z1951,Z5849,Z1951,Z1951⟩,⟨(R u62 Z2783 62),Z7124,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7346,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4688,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z5337 u26 26) u90 90) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2294 u100 100),Z6856,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3433,(R Z7520 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z581,Z4862,Z581,Z581⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6957 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7707,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5097 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z6077,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2849,Z7181,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4274 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),(R Z5218 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2186 u122 122),Z6775,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3228,(R Z7387 u119 119),Z3228,Z3228⟩⟩,⟨⟨Z481,(R (R (R Z4752 u26 26) u84 84) u90 90),Z481,Z481⟩,⟨(R Z1470 u30 30),(R (R Z5369 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3491,Z7581,Z3491,Z3491⟩⟩,⟨⟨Z620,(R (R Z4913 u78 78) u84 84),Z620,Z620⟩,⟨Z1788,(R Z5660 u100 100),Z1788,Z1788⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7025 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3713,Z7776,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R Z5144 u84 84),Z922,Z922⟩,⟨Z2033,Z6497,Z2033,Z2033⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4324 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5266 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2233 107),Z6803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,Z7455,Z3323,Z3323⟩⟩,⟨⟨Z525,(R Z4780 u86 86),Z525,Z525⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5394 u26 26) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,⟨Z3546,Z7614,Z3546,Z3546⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4947 u26 26) u78 78) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1839 u52 52),(R Z5701 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2659,Z7062,Z2659,Z2659⟩,⟨Z3762,(R Z7801 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z162,(R Z4084 u78 78),Z162,Z162⟩,⟨Z971,(R Z5172 u84 84),Z971,Z971⟩,⟨Z2070,Z6726,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7299,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4508 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4798 u26 26) u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1703 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6924,Z2485,Z2485⟩,⟨Z3611,Z7638,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z740 71),(R Z5054 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1911,Z5748,Z1911,Z1911⟩,⟨Z2719,Z7087,Z2719,Z2719⟩,⟨Z3822,(R Z7836 u119 119),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z804 96),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5866,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2790 62),Z7148,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,(R Z4187 u84 84),Z267,Z267⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5201 u26 26) u86 86) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6758,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3105,Z7363,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),Z4720,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1393,Z1393⟩,⟨(R Z2318 u46 46),(R Z6862 u119 119),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨Z590,Z4886,Z590,Z590⟩,⟨(R Z1759 u100 100),Z5495,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7714,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3973 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5113 u84 84) u93 93),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6271,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R Z7186 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4286 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5247 u86 86) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2217 107),Z6780,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3234 u64 64),Z7404,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4757 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1574 u32 32),(R (R Z5374 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2409,(R Z6880 u119 119),Z2409,Z2409⟩,⟨Z3503,(R Z7587 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4920 u78 78) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u107 Z1805 107),(R Z5668 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7038,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3735,Z7783,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4024,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨Z2041,Z6577,Z2041,Z2041⟩,⟨(R u57 Z2945 57),(R Z7246 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4348,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5288 u86 86),Z1182,Z1182⟩,⟨(R u107 Z2237 107),Z6807,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3335,Z7461,Z3335,Z3335⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4784 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1659,(R (R Z5398 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u107 Z2440 107),Z6898,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3585,Z7618,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R Z5706 u100 100),Z1871,Z1871⟩,⟨Z2663,Z7069,Z2663,Z2663⟩,⟨Z3778,(R Z7810 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z166,(R Z4108 u78 78),Z166,Z166⟩,⟨Z976,(R Z5176 u84 84),Z976,Z976⟩,⟨(R Z2077 u100 100),Z6733,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z7304,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4552,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1347 28),(R (R Z5320 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2264 u43 43),Z6832,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3386,Z7498,Z3386,Z3386⟩⟩,⟨⟨Z561,(R Z4838 u100 100),Z561,Z561⟩,⟨Z1715,(R (R Z5415 u26 26) u90 90),Z1715,Z1715⟩,⟨(R (R Z2501 u110 110) u128 128),Z6928,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3635,Z7661,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1921,Z5772,Z1921,Z1921⟩,⟨Z2743,Z7091,Z2743,Z2743⟩,⟨Z3826,(R (R Z7851 u52 52) u119 119),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33735 ok33735)

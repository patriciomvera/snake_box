import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s40050 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408183) (lf 8191210135125922136086) (lf 155653)) (node (lf 2617548835) (lf 981896874993221643) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1116987273641721900) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 5460866824533992112136) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 79174032212100) (lf 3342687) (lf 7305703377987562766374) (lf 79174032212100)) (node (lf 10920724719606218129416) (lf 85768349745180) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478226456714) (lf 981890277923356726) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16711999717) (lf 7453232278088559411208) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456905) (lf 98965106622504) (lf 7969876249829001691198) (lf 11879456905)) (node (lf 26941189365801) (lf 981879282806915112) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901283135817486237712) (lf 954868680561950784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 98965375549492) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639541) (lf 117654187327528) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 1026932871938179148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3195205) (lf 6272631660065350516762) (lf 1335431)) (node (lf 29140078370853) (lf 1117009264881107028) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 7527136372163099492404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913024035) (lf 6124985639985762959368) (lf 6913024035) (lf 6913024035))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 7674737338654227218470) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 810733701276532764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849541) (lf 112157702848566) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407546245291) (lf 8781442887394336833544) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013756563) (lf 9328918568) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 1116991671687872552) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 1116998268758130752) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 7453313345080875483148) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 125353654517814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 126451354222632) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1026937269984690260) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 7674737328758622568468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 6494001601647080685604) (lf 4630618117)) (node (lf 1026919682631049378) (lf 125353654517856) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 918833287546896436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 195719848296484) (lf 6493929528659879837704) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385035) (lf 3391859) (lf 7969930282029413957674) (lf 385035)) (node (lf 97318390243469) (lf 85769423749148) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 136347495694390) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 8191237149027105013768) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 94567328710700) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 102262098051112) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237829) (lf 1035945568885194824) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577847519) (lf 7231799298206673846292) (lf 16577847519) (lf 16577847519))) (node (node (lf 121506572230797) (lf 1116994970222805003) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893667069982) (lf 1116987273641377836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 9150611998930776129622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 6789140491931134230550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3539285) (lf 7969786163542802956324) (lf 188423)) (node (lf 126455045701766) (lf 126451354222603) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 981883682330198068) (lf 1663051) (lf 1663051)) (node (lf 13208400242012120989734) (lf 6272631650169745866760) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433759) (lf 117656804573195) (lf 7969876246530466807864) (lf 1433759)) (node (lf 7449468971) (lf 1026906483659112476) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 981886980865081402) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 6789068428839538032652) (lf 7584210993) (lf 7584210993))) (node (node (lf 117658348609670) (lf 98965106786356) (lf 117658348609670) (lf 117658348609670)) (node (lf 65425170161703) (lf 954875276826345512) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110882003) (lf 1117018059967332424) (lf 122610110882003) (lf 122610110882003)) (node (lf 3187075) (lf 7674584206371291693076) (lf 3187075) (lf 3187075))) (node (node (lf 1826975) (lf 116557561364552) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 918828889500385324) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 1117019159478976608) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375405) (lf 6789194535126662774806) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 7969876227838769135638) (lf 155659)) (node (lf 3422904355) (lf 1053954470104891403) (lf 3422904355) (lf 3422904355)) (node (lf 97926681079912863791333380) (lf 1116987273641852972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 6272523563778688778248) (lf 14967070879) (lf 14967070879))) (node (node (lf 106507) (lf 3514795) (lf 7231952430489609371686) (lf 106507)) (node (lf 58827831861283) (lf 85769423487004) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 112155286896694) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644882660) (lf 6494019600652427411464) (lf 16644882660) (lf 16644882660))) (node (node (lf 14027202705) (lf 3624206347) (lf 7969885260326791331908) (lf 14027202705)) (node (lf 26941055115281) (lf 94565516541992) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912791199888) (lf 963875880890449984) (lf 114912791199888) (lf 114912791199888)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 9060286518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 119853210615848) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 1117004865827766348) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 7453313349478921994260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3211591) (lf 7231871359099246788634) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 117654187327499) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 864790092018352180) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 7010429355525432049672) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3506539) (lf 7453277332776530870314) (lf 112710479126669)) (node (lf 26941055131661) (lf 810733702350274588) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 117654187327542) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411765419) (lf 7453313342881852227592) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3556941843) (lf 126453166161960) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 112155286749224) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1035940071326974024) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 7674728317161321299980) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 9329049654) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 810742494550982700) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 1117009263874277460) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 7969930269934786052116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 1026919682631049348) (lf 128649974775819) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 8412670159695316156468) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 8191183127821809025072) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 7896161312436369653788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 136347495825462) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929871) (lf 7674755336560062316552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954862087049461892) (lf 963864887586111532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 963875879145439272) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 119853210615880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16510730462) (lf 7969669061156398088212) (lf 16510730462) (lf 16510730462))) (node (node (lf 121506572181645) (lf 981890277923356683) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 837764096207568940) (lf 12953575583) (lf 12953575583)) (node (lf 1558297154224209946) (lf 1026940568519573594) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 6494001593950499291158) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3490135) (lf 7969849213937586257956) (lf 1237127)) (node (lf 31338833174565) (lf 128652189499498) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385855918090) (lf 1053941275965521972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577847527) (lf 7231862342004387381256) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 85765531074571) (lf 7674737348549831868472) (lf 1187857)) (node (lf 11879702699) (lf 1116978477548699676) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 102262098362426) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 3825393673) (lf 918833289358835764) (lf 3825393673) (lf 3825393673)) (node (lf 1515577) (lf 1026932871938015272) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 136347495825480) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 9060483144) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 954857686519414828) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 1117018059967430756) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 8781442895090918227990) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 8191246163922941165590) (lf 548899)) (node (lf 15235063971) (lf 963886874261880843) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 963869282075590708) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7231754255613330292744) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 3457381) (lf 7969822193439333613606) (lf 1155211)) (node (lf 129204361732267) (lf 7822194192156302082076) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104516) (lf 6443040822) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 6789194527430081380360) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 9328721960) (lf 7674755370644922777670) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 98960878764072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1026926274868412480) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 6789149493632830849036) (lf 2007253) (lf 2007253))) (node (node (lf 87421711769747) (lf 116557292929078) (lf 87421711769747) (lf 87421711769747)) (node (lf 16644513972) (lf 125351037239336) (lf 16644513972) (lf 16644513972)) (node (lf 5973401685) (lf 1117004865827897420) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 8781478922788425629716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7305703371390492999706) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1117010364392734806) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 981883680853655604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 7674512142180183867400) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 3260783) (lf 7453313361573549899818) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 85768349859868) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 117655261069366) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 8781478916191355863048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704687637) (lf 7516520459) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 125351036895272) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 963886874261880904) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130777) (lf 8781559983183671934988) (lf 16712130777) (lf 16712130777))) (node (node (lf 156132597514252) (lf 102263910105146) (lf 156132597514252) (lf 156132597514252)) (node (lf 855786745484361882) (lf 810742497369554988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043093) (lf 1117009263874408532) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 6789095455934860443670) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 6789167521225479897124) (lf 11074117765)) (node (lf 30239724216359) (lf 9329049696) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 8043744285419708792884) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497435301) (lf 8781325793804024987656) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433745) (lf 3539321) (lf 7674737344151785357360) (lf 1433745)) (node (lf 1062946280693858444) (lf 8634031075386093895708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 102261024423994) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 8781587002582412951560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691175955) (lf 1053936877918584843) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296319124) (lf 116553870278696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 119854284357704) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135255903944894) (lf 7305604288900155785236) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 4228112411) (lf 105562176880704) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 954857684640268332) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 1026940569324912730) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 7674593214670058078230) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2751537157) (lf 3440987) (lf 7969885242734605287460) (lf 2751537157)) (node (lf 31338833174537) (lf 136347495825419) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221763) (lf 1035926877858742324) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781927) (lf 7969732104954111623176) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473609) (lf 954848888546885643) (lf 7674755362948341383224) (lf 3288473609)) (node (lf 11745452199) (lf 810742494416699432) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 1116994970223247418) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 5972860937) (lf 981883684142137396) (lf 5972860937) (lf 5972860937)) (node (lf 66524279136309) (lf 1117004865827602472) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631495) (lf 963882476886474828) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567))) (node (node (lf 12953297041) (lf 126452897726536) (lf 12953297041) (lf 12953297041)) (node (lf 14161600707) (lf 8486466138791496826924) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 1103483072902791176) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7674674279463350894614) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 7969930271034297679894) (lf 1204357)) (node (lf 12013887651) (lf 116557561462868) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1116991671687888948) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 7969624018563054534664) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3408231) (lf 8191210143922015158310) (lf 1155085)) (node (lf 129205167022243) (lf 8486276978811053899804) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920055308) (lf 136347495497782) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630361895557480490) (lf 7453277314084833198088) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 117656804573224) (lf 7969930299621600002122) (lf 14161191059)) (node (lf 106114751783085) (lf 981883680853491752) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1116998268757999680) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 9060483126) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 136347495694376) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 963886876006727764) (lf 5973401673) (lf 5973401673)) (node (lf 3227927) (lf 7453367392674450538516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 7674674281662374150170) (lf 2483101701)) (node (lf 125906229502117) (lf 119856096477274) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 7822338320538517733428) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848542276) (lf 5682272789415183171592) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 8781478934883053535274) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 954848888547246108) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 125351037239350) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 7305793433487435923464) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283283) (lf 810742494416699403) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 136347495350312) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 1053958868151468104) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 6272568606372032331796) (lf 2007277) (lf 2007277))) (node (node (lf 10537361549) (lf 954865384912748602) (lf 10537361549) (lf 10537361549)) (node (lf 34638576148527) (lf 963864884029079596) (lf 34638576148527) (lf 34638576148527)) (node (lf 16644776150) (lf 1053959967663194198) (lf 16644776150) (lf 16644776150)) (node (lf 3522845) (lf 8191048005539336503318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 6789194542823244169252) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 125351842578443) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 963869283820683316) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 3383707) (lf 8191210153817619808312) (lf 1695883)) (node (lf 4228259887) (lf 8486466129995403804700) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 954865382027067450) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 98965106638900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 125351037042728) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 128649974775880) (lf 52232641372183) (lf 52232641372183)) (node (lf 925793) (lf 6789140490831622602772) (lf 925793) (lf 925793))) (node (node (lf 6375858207) (lf 112159246352456) (lf 6375858207) (lf 6375858207)) (node (lf 12953526449) (lf 94565516771372) (lf 12953526449) (lf 12953526449)) (node (lf 999920078253867210) (lf 125351842578528) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 7305676347593705472022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899282953) (lf 3211615) (lf 6789167522324991524902) (lf 4899282953)) (node (lf 31339370061833) (lf 85765531172892) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314800843) (lf 1035930175722176566) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941383) (lf 6789149491433807593480) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187981) (lf 85771235885084) (lf 8191327247407931654200) (lf 1187981)) (node (lf 16040452263) (lf 94562832187432) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 105560633049152) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6789077436038792790028) (lf 2007267) (lf 2007267))) (node (node (lf 1261056277933637652) (lf 1026919680415924276) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120639543) (lf 1035944469373550632) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068439) (lf 9150548943038434689100) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7969759133148945661972) (lf 3227913) (lf 3227913))) (node (node (lf 105563720745104) (lf 7516782603) (lf 105563720745104) (lf 105563720745104)) (node (lf 8338874188302428700867) (lf 1026915279752134700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 1103489670912180246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 7231979443291280621590) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 7305793441184017317910) (lf 286725)) (node (lf 2885984291) (lf 981896878281670732) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1026915280557473836) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070935) (lf 5534653800828964536328) (lf 14967070935) (lf 14967070935))) (node (node (lf 9664798854) (lf 3408225) (lf 7674638259462424887334) (lf 9664798854)) (node (lf 1400875) (lf 1026906483658653724) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 105559559241782) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16644882660) (lf 7674593206973476683784) (lf 16644882660) (lf 16644882660))) (node (node (lf 14026940553) (lf 98959536488459) (lf 7969885257028256448574) (lf 14026940553)) (node (lf 62125695688745) (lf 94564442800168) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 954868681635692608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 1116991671687872523) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362543145) (lf 1053959967663112232) (lf 4362543145) (lf 4362543145)) (node (lf 9076770979996205891734) (lf 1035940071327137868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 7969786154746709934100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3227973) (lf 6493992588950267789338) (lf 1597575)) (node (lf 55528357437477) (lf 1117009263874179083) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839556) (lf 8043645206227906461748) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504023779) (lf 6272559592575707807752) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 7969885243834116915238) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 8412526031313100505116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 1117004865827602486) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900137643) (lf 7010591485112017682440) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161240211) (lf 125353386082344) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 102258474139688) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430134467) (lf 963882476215304264) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7674674273965792755724) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 126453166161974) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 128650377510952) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 1035944469373648980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 7969885233938512265236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 6789149506826970382372) (lf 2483200005)) (node (lf 1026915284114751620) (lf 126452897726560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575865442438) (lf 9150503893848021368884) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676963) (lf 6789077433839769534472) (lf 15906676963) (lf 15906676963))) (node (node (lf 385031) (lf 3424627) (lf 7010591507102250238000) (lf 385031)) (node (lf 130304007577765) (lf 1116978477548503068) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 125351842578486) (lf 5436465227) (lf 5436465227)) (node (lf 1067481769849749676) (lf 7674737322161552801800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810733704834072708) (lf 918828887084204043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 1116994970222805032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237781) (lf 1053959967663112264) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577847487) (lf 7305586274501646270484) (lf 16577847487) (lf 16577847487))) (node (node (lf 10537312397) (lf 918839882200645643) (lf 10537312397) (lf 10537312397)) (node (lf 11732412989545260630046) (lf 837764093523214380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 50033349713947) (lf 1035945569556414550) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326245) (lf 7305649325995941199894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 319495) (lf 3359063) (lf 7305739405685070168100) (lf 319495)) (node (lf 126455515504774) (lf 126453166243942) (lf 126455515504774) (lf 126455515504774)) (node (lf 58829979623499) (lf 9150566944242804670516) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911075) (lf 6493992579054663139336) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 85764591550471) (lf 8191237175415384080440) (lf 1695903)) (node (lf 4228243495) (lf 1035913683048071196) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1026922976333529146) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7010429357724455305228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675913) (lf 98960878764043) (lf 1543675913) (lf 1543675913)) (node (lf 93696104730989123407855654) (lf 963882476215304232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 126451354222664) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 117656804573256) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 128650377511008) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 7305703369191469744150) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 7453376400973216923670) (lf 286731)) (node (lf 11208532131) (lf 112157702848523) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943859833552900) (lf 98960878780468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038159) (lf 6493884492663606050824) (lf 14967038159) (lf 14967038159))) (node (node (lf 221195) (lf 3375461) (lf 7305739406784581795878) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 116553870278710) (lf 44535388921869) (lf 44535388921869)) (node (lf 2031846) (lf 6789167505832317108232) (lf 2031846) (lf 2031846))) (node (node (lf 1204243) (lf 9328574504) (lf 7674755369545411149892) (lf 1204243)) (node (lf 62125695672361) (lf 1116987273641295912) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912791199888) (lf 981890278326222912) (lf 114912791199888) (lf 114912791199888)) (node (lf 1108019663920054450) (lf 7453178237092054122508) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 4832280587) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886417588) (lf 1053962166686400552) (lf 12886417588) (lf 12886417588)) (node (lf 53332287348821) (lf 1026932872743518284) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 7674674278363839266836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3227975) (lf 7674593216869081333786) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 117657073090646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 918833285130944564) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 7231790284410349322248) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 3539307) (lf 7674638261661448142890) (lf 112711552868493)) (node (lf 24741897609229) (lf 85766739247132) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1026938369496236086) (lf 121510062301381) (lf 121510062301381)) (node (lf 129207851638955) (lf 7674674271766769500168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3557007381) (lf 128652189450280) (lf 3557007381) (lf 3557007381)) (node (lf 3959857203) (lf 116553870131240) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 1053954470104891464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 7453376395475658784780) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 136347495350283) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 6862999537914772619308) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288969) (lf 1026937270790029396) (lf 6510288969) (lf 6510288969)) (node (lf 3244315) (lf 8191327227616722354196) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 1368103) (lf 128652189450336) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8486457135990288580660) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 7453160220494521352200) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3375481) (lf 7305793455477668479024) (lf 1187979)) (node (lf 1062946280693907620) (lf 954848889352650780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 864793389479493690) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 7969903241739952013320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 981879286095626284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 105559559241768) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 1026940568519524424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16510730430) (lf 8781325800401094754324) (lf 16510730430) (lf 16510730430))) (node (node (lf 990878240020267148) (lf 105562176749632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 7527136367765052981292) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 1035947767908532314) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 6789149499130388987926) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3539287) (lf 7305793448880598712356) (lf 1368199)) (node (lf 22542605918217) (lf 1117021358502264843) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 98963563479092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 7305649318299359805448) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 837755296490422283) (lf 7969885253729721565240) (lf 1140957193)) (node (lf 11879702695) (lf 1053928082228723740) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 1116994970223116346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 5972877321) (lf 954862082686615563) (lf 5972877321) (lf 5972877321)) (node (lf 35737953558581) (lf 1035940071326973992) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 954875277631717452) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 6443040779) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 9150539918246993887276) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 1117019159479058534) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 7231952421693516349462) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7674755344256643710998) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 981901273039798283) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 98962489393204) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338129) (lf 7305541231908302716936) (lf 6510338129) (lf 6510338129))) (node (node (lf 1269899) (lf 3506533) (lf 8191183122324250886182) (lf 1269899)) (node (lf 102815948431523) (lf 7895981168451274506268) (lf 102815948431523) (lf 102815948431523)) (node (lf 12248998395249496195084) (lf 126450682888246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630363545429098570) (lf 7010555456314998652936) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 112155286634507) (lf 8191264204709729747014) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 918833285130780712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1035933474257371200) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 7231871351402665394188) (lf 2007221) (lf 2007221))) (node (node (lf 102815008792731) (lf 116553870131211) (lf 102815008792731) (lf 102815008792731)) (node (lf 16644571321) (lf 126450683084840) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348809) (lf 963886874932985940) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 7305766418486741418004) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3408201) (lf 8191147086930162090010) (lf 1089541)) (node (lf 125905692565667) (lf 1117010363385823243) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 98962489540660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442787) (lf 7969660047360073564168) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 3285391) (lf 7674674290458467172394) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 1035913683047727132) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 1117010363385823286) (lf 130305886822541) (lf 130305886822541)) (node (lf 1062978719843958954) (lf 7231979435594699227144) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 46732801187861) (lf 9329049640) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 126450682740776) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 116554675683400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130745) (lf 7969930265536739541004) (lf 16712130745) (lf 16712130745))) (node (node (lf 1279038238836817932) (lf 918836583665713163) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 810742498443296812) (lf 1564735) (lf 1564735)) (node (lf 14564376788) (lf 981902374027870294) (lf 14564376788) (lf 14564376788)) (node (lf 3375389) (lf 7305604289999667413014) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 56628540153895) (lf 136348502524000) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 963869282746941492) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074083391570215076) (lf 6125012661583527231496) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 3187075) (lf 7969885249331675054128) (lf 1695889)) (node (lf 1433647) (lf 954848890426392604) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 102262098165818) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 8781623031379431981064) (lf 16040943847) (lf 16040943847))) (node (node (lf 3691241495) (lf 94565516541963) (lf 3691241495) (lf 3691241495)) (node (lf 1098977826827436180) (lf 117653516124200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 1117012562409111624) (lf 1761367) (lf 1761367)) (node (lf 991345) (lf 6125057704176870785044) (lf 991345) (lf 991345))) (node (node (lf 6375596059) (lf 105560632983563) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 963864884029227052) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066907) (lf 1053962167089184858) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 7969741119849947774998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899020805) (lf 3473755) (lf 7969903257133114802212) (lf 4899020805)) (node (lf 31339370061861) (lf 136348770959472) (lf 31339370061861) (lf 31339370061861)) (node (lf 129206375243971) (lf 1053941276368257076) (lf 129206375243971) (lf 129206375243971)) (node (lf 15503777959) (lf 8781388844198808289288) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 963856087935844363) (lf 7969930289725995352120) (lf 5435957257)) (node (lf 12819226795) (lf 94561624227880) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 918839882200711232) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 6051207673089068548108) (lf 679987) (lf 679987))) (node (node (lf 5973155861) (lf 98965106982964) (lf 5973155861) (lf 5973155861)) (node (lf 4362543159) (lf 963886874261880872) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 8486466156383682871372) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))) (node (node (lf 105563720745104) (lf 128652189450312) (lf 105563720745104) (lf 105563720745104)) (node (lf 15235342531) (lf 9150548925446248644652) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 1103500665089097736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 7969822184643240591382) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8191291199919214952470) (lf 1335429)) (node (lf 15235113123) (lf 1026937269984591883) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 837768493180338228) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181475939) (lf 5534689829625983565832) (lf 7181475939) (lf 7181475939))) (node (node (lf 42333143965709) (lf 3424615) (lf 7305793449980110340134) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 810733698457960476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 954875276826345526) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164155175485482) (lf 7674638242969750470664) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 119856096297000) (lf 8191291228506517274698) (lf 10403111059)) (node (lf 106114751766673) (lf 98962489376808) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1026926275673751616) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073885339) (lf 6442893323) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 125351842578472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901719) (lf 9150548947436481200212) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 8191183115727181119514) (lf 4630585349)) (node (lf 125905692565637) (lf 1117012562409111563) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 7896125296833490157620) (lf 127008023109831) (lf 127008023109831)) (node (lf 195719848542244) (lf 6051207670890045292552) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7305793452179133595690) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 85768350007324) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 126450683084854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 7453367386077380771848) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626117) (lf 810742500255236140) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 954865381221548072) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 116555749425224) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 6493929535256949604372) (lf 2007261) (lf 2007261))) (node (node (lf 14832345243) (lf 102263910301754) (lf 14832345243) (lf 14832345243)) (node (lf 34638576148511) (lf 94564442882092) (lf 34638576148511) (lf 34638576148511)) (node (lf 16644776148) (lf 117655261151318) (lf 16644776148) (lf 16644776148)) (node (lf 3195173) (lf 6125057705276382412822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7010555471708161441828) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 125353654616164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 9150548929844295155764) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13208400242012121219142) (lf 7674539163777948139528) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302663) (lf 9060024331) (lf 7305793459875714990136) (lf 1302663)) (node (lf 7449485359) (lf 963856089681149980) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 954865383100809274) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 86871553228934) (lf 98965375074356) (lf 86871553228934) (lf 86871553228934)) (node (lf 31339772698647) (lf 128649974579240) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 7516979272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925761) (lf 7010501419716539875348) (lf 925761) (lf 925761))) (node (node (lf 1302683) (lf 112159514787912) (lf 1302683) (lf 1302683)) (node (lf 106115624272048) (lf 1116987273641525292) (lf 106115624272048) (lf 106115624272048)) (node (lf 999920078253867162) (lf 1117018059967332448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 7453250300183650320406) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760605864921497911300) (lf 3244383) (lf 7453250308979743342630) (lf 79791760605864921497911300)) (node (lf 10920724719606218145828) (lf 85766739132444) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314768067) (lf 102262098051126) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 1116978477548142603) (lf 8781623057767711047736) (lf 11879456909)) (node (lf 16040583343) (lf 918828887084204072) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 8043699256020504772672) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7231799293808627335180) (lf 2007251) (lf 2007251))) (node (node (lf 10330573028832359645192) (lf 1053941275965161483) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362543157) (lf 1053958868151468072) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 981896875395989580) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 6789194534027151147028) (lf 3293449) (lf 3293449))) (node (node (lf 12886196368) (lf 9329049672) (lf 12886196368) (lf 12886196368)) (node (lf 1613893) (lf 1035922479141093420) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756454942) (lf 1103483074916057126) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 7305766419586253045782) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 7453367393773962166294) (lf 548869)) (node (lf 2886000675) (lf 112156629106699) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1035922479812231212) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099679) (lf 6051162634893771505672) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9664798852) (lf 3440993) (lf 7969786164642314584102) (lf 9664798852)) (node (lf 58827831877675) (lf 1035913683047612444) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 1053947873035026486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16644882660) (lf 7969741112153366380552) (lf 16644882660) (lf 16644882660))) (node (node (lf 1450129) (lf 98965375057960) (lf 7674755366246876266558) (lf 1450129)) (node (lf 62126769446959) (lf 1035922479140667432) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027440332) (lf 8043744292016778559552) (lf 14027440332) (lf 14027440332)) (node (lf 1859795) (lf 8191029985643268849676) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1116991672963498036) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 117655261069352) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 1053954470105055308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 7231952420594004721684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3342661) (lf 7969732114849716273178) (lf 1204363)) (node (lf 55528894308389) (lf 981902372551442443) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 864790090944610356) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 6493920521460625080328) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 7674755353052736733222) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8486313007608072929308) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 116554675683382) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7231952413996934955016) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 125353654517800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 105557411676200) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 981896874993221704) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7969822179145682452492) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539944263818) (lf 128652189450294) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1117021358502264872) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 1053958868151566420) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 7674755343157132083220) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7010510435711887654948) (lf 4630683653)) (node (lf 1026919682161262724) (lf 126450683084811) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 7896161325630509187124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789637) (lf 7010438362724686807048) (lf 15369789637) (lf 15369789637))) (node (node (lf 385055) (lf 3506547) (lf 7674674293757002055728) (lf 385055)) (node (lf 130304007577741) (lf 918820092333621276) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 126451354222646) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 918828891312324652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112755220) (lf 105557948629032) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307415701) (lf 117655261069384) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577716415) (lf 7453160227091591118868) (lf 16577716415) (lf 16577716415))) (node (node (lf 14832345237) (lf 954868679756480523) (lf 14832345237) (lf 14832345237)) (node (lf 12953575611) (lf 837764095133827116) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275530) (lf 1053959968065929302) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7674584207470803320854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3408215) (lf 7674674287159932289060) (lf 581639)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1026919677798645812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007367) (lf 6789140484234552836104) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 85764591550475) (lf 8781532985775163473976) (lf 1695919)) (node (lf 7449468967) (lf 1053928081825988636) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1035930175722487866) (lf 14966972615) (lf 14966972615)) (node (lf 7583965233) (lf 7231790286609372577804) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825393685) (lf 98965375221812) (lf 3825393685) (lf 3825393685)) (node (lf 93696104730989123407855638) (lf 981896874993221672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 128650377510984) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 119852807815179) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 954857685445673004) (lf 6644392003) (lf 6644392003)) (node (lf 14832853197) (lf 1117021358502264928) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 7674638250666331865110) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 7674737329858134196246) (lf 548875)) (node (lf 11476967587) (lf 112159515082828) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 918833285130797108) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038111) (lf 6789032397843495747592) (lf 14967038111) (lf 14967038111))) (node (node (lf 352267) (lf 3391845) (lf 7453313359374526644262) (lf 352267)) (node (lf 90068884478223274941366282) (lf 6641602571436743295004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 117653516124214) (lf 42336231399437) (lf 42336231399437)) (node (lf 2031844) (lf 7674611221371986198536) (lf 2031844) (lf 2031844))) (node (node (lf 1543675923) (lf 105557411561483) (lf 7969903274725300846660) (lf 1543675923)) (node (lf 62126769446957) (lf 98959670804520) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027440272) (lf 8634058116775067467840) (lf 14027440272) (lf 14027440272)) (node (lf 2040053) (lf 7674584201973245181964) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957988797898440714) (lf 9328721974) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136352328261812) (lf 119854284357672) (lf 136352328261812) (lf 136352328261812)) (node (lf 48934106603593) (lf 1035940071998275660) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 7969822183543728963604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3260743) (lf 8191102050933888303130) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 117656804786262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687883331) (lf 954862082686779444) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 7305577260705321746440) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 3162479) (lf 7969786166841337839658) (lf 95118293049477)) (node (lf 26941055082509) (lf 954848888547098652) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1035945568885194806) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690250) (lf 7969822176946659196936) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5704491029) (lf 7516520455) (lf 5704491029) (lf 5704491029)) (node (lf 3959873587) (lf 119852807667752) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 112157702848584) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 136348770959414) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 7822230229749414133804) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967257) (lf 1035944470044786772) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 8781623037976501747732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 30239321546787) (lf 9060614240) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852103) (lf 8634031088580233429044) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 7674521149379438624776) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187975) (lf 3408249) (lf 7674728336952530599984) (lf 1187975)) (node (lf 1062946280693907596) (lf 8412670146501176623132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 918836583665827898) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666798638) (lf 7969930263337716285448) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 954862087519248516) (lf 94564442800139) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 105560632983592) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 1035947767908483144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16510599358) (lf 6051225691885624573972) (lf 16510599358) (lf 16510599358))) (node (node (lf 1302559) (lf 105559559241739) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 864785692898099244) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350219) (lf 119854284406874) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 7231871356900223533078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3359067) (lf 7674728330355460833316) (lf 1630343)) (node (lf 31339370061863) (lf 1117021359777448042) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410416455883) (lf 1116991671688233012) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 7453223270889304653832) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 864776894657298443) (lf 8191246182614638837816) (lf 3288473613)) (node (lf 12819243183) (lf 9150638988642703196188) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1035930176393625658) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 5973155863) (lf 963869285632622644) (lf 5973155863) (lf 5973155863)) (node (lf 31339772813353) (lf 1053954470104891432) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 954875278705459276) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7453232284685629177876) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 9328918600) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 963864884700430380) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 1117021358502314090) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 7305739397988488773654) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3162431) (lf 7969903249436533407766) (lf 1106053)) (node (lf 12013854883) (lf 981901276328181844) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1026919677798301748) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 7453115184498247565320) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1400971) (lf 3539301) (lf 8781478932684030279718) (lf 1400971)) (node (lf 129204227498147) (lf 774704904257503260) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104460) (lf 128649974579254) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545429098538) (lf 7231916385199915925512) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 116557292929064) (lf 7969930297422576746566) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 954862082686615592) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 1053947873035288640) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 117653515976715) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 128649974775848) (lf 1531963) (lf 1531963)) (node (lf 6510288983) (lf 8412679184486756958292) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 7969849205141493235732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3457353) (lf 7231952423892539605018) (lf 872488965)) (node (lf 125906229436579) (lf 119853210615819) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1035926877187407924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 8191020976244990836744) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 7969822195638356869162) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 85769423601692) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 119853210615862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071985919098699946) (lf 7305766411889671651336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626131) (lf 136348502523944) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 128649974431784) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1026937269984591944) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16711884985) (lf 6051207677487115059220) (lf 16711884985) (lf 16711884985))) (node (node (lf 156132597465100) (lf 918836587893719098) (lf 156132597465100) (lf 156132597465100)) (node (lf 35738356244535) (lf 94562832269356) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006221012) (lf 1026938369496318038) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440925) (lf 7453178242589612261398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 136347495694347) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 8412679166894570913844) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 6493947543058389352456) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 3219847) (lf 7969930285327948841008) (lf 1302667)) (node (lf 3288719403) (lf 963856088607408156) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 918836585008037946) (lf 7449862223) (lf 7449862223)) (node (lf 16040943823) (lf 5534689831825006821388) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838725143) (lf 94567329038380) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296204436) (lf 119852807815208) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232775720983) (lf 125351037239368) (lf 52232775720983) (lf 52232775720983)) (node (lf 991329) (lf 6272631656766815633428) (lf 991329) (lf 991329))) (node (node (lf 4228112407) (lf 105562445316160) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 981879282807144492) (lf 12953575609) (lf 12953575609)) (node (lf 122610245001371) (lf 1117012562409291866) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 6494019608349008805910) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2751602697) (lf 3490139) (lf 7969930278730879074340) (lf 2751602697)) (node (lf 26940786647049) (lf 774704900767809564) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 1116991671688364084) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526599) (lf 6272640657369000624136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 981870486713761803) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 16040452267) (lf 837764092583575592) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 981890277923422272) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 6272568601973985820684) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5973155849) (lf 98965375418420) (lf 5973155849) (lf 5973155849)) (node (lf 3825655849) (lf 116554675683368) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 8634040108973627719756) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 6494019607249497178132) (lf 3178761) (lf 3178761))) (node (node (lf 10604478608) (lf 7516782599) (lf 10604478608) (lf 10604478608)) (node (lf 14161633475) (lf 981879283209945132) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 1103463281961631756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 8191183113528157863958) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 8781587010278994346006) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1053958868151468043) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 9150422829054728552500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 5682263782215928414216) (lf 7181492323) (lf 7181492323))) (node (node (lf 42333143932933) (lf 3457383) (lf 7674728331454972461094) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301387) (lf 112156629106742) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245347) (lf 7969786148149640167432) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013723795) (lf 9060483112) (lf 8781623070961850581072) (lf 12013723795)) (node (lf 864788446912544912) (lf 1035926877187244072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 1035933474928508992) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7969786150348663422988) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 9328918582) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 1117018059967332392) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 981901273442500692) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 7969876226739257507860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 7305793443383040573466) (lf 1409392645)) (node (lf 125906229436549) (lf 125353386082400) (lf 125906229436549) (lf 125906229436549)) (node (lf 963883583311200390) (lf 918833286473154612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603336999258325028) (lf 6124994647185017716744) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7674728333653995716650) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 1026906483658915868) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 128649974775862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7674728314962298044424) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 94567060275244) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 102261024309288) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785989) (lf 1117009263874179144) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 6789077440436839301140) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 1053944576715079738) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 1026915279751790636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 1117010363385905238) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 6272631657866327261206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3473749) (lf 7305703376888051138596) (lf 1105927)) (node (lf 95668720124038) (lf 1117018059967332363) (lf 95668720124038) (lf 95668720124038)) (node (lf 12101460469257547055112) (lf 981883681256456244) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13208400242012121219110) (lf 7969687068957837836296) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433735) (lf 9060286475) (lf 7453367412465659838520) (lf 1433735)) (node (lf 3154468903) (lf 981870488190664732) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 963872581281824826) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 6272559594774731063308) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963857191810515078) (lf 837768496066019380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307680295) (lf 7516782632) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 136347495694408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 794689) (lf 7231862348601457147924) (lf 794689) (lf 794689))) (node (node (lf 1302679) (lf 116557292929096) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 918828888426643500) (lf 1597507) (lf 1597507)) (node (lf 999920078253801626) (lf 1053968763756265568) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 7674611229068567592982) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79174032212100) (lf 3277151) (lf 7674611237864660615206) (lf 79174032212100)) (node (lf 10920688686960707141640) (lf 954848888546983964) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8043708269824413548682) (lf 105557948629046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 7231871349203642138632) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 94560953106443) (lf 7305793463174249873470) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 954857684640038952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 918839883542921280) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219))) (node (node (lf 1261056277933621256) (lf 1053941278180196404) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 3825639465) (lf 116555749425192) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 981896876469731404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 7231916391796985692180) (lf 3326217) (lf 3326217))) (node (node (lf 12886179984) (lf 954875276826345483) (lf 12886179984) (lf 12886179984)) (node (lf 46734412161093) (lf 1053936877919010860) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913153249393488019486) (lf 1103490773510832196) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286727) (lf 3277113) (lf 7674728322658879438870) (lf 286727)) (node (lf 6644097059) (lf 112159514951756) (lf 6644097059) (lf 6644097059)) (node (lf 97926090784102505085681668) (lf 1053936878321745964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 6124949611188743929864) (lf 14967070927) (lf 14967070927))) (node (node (lf 1138699) (lf 3490145) (lf 7010591501604692099110) (lf 1138699)) (node (lf 58827831894059) (lf 1053928081825529884) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 105560632983606) (lf 1679437) (lf 1679437)) (node (lf 1884388) (lf 8191102041038283653128) (lf 1884388) (lf 1884388))) (node (node (lf 1712273) (lf 9060139048) (lf 7674737355146901635140) (lf 1712273)) (node (lf 35737416605737) (lf 1053936877918584872) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912791199888) (lf 963875879816708160) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 105557411676171) (lf 50031738740763) (lf 50031738740763)) (node (lf 94300641436780481776877608) (lf 1117010363385823272) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9076798001593970114710) (lf 112157703012428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7305739396888977145876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3162439) (lf 6789149501329412243482) (lf 1335435)) (node (lf 55528894341157) (lf 117656804655190) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 8633941016587685855284) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 6789068426640514777096) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3457387) (lf 7969930279830390702118) (lf 95118293082253)) (node (lf 26941055131685) (lf 8633886960198017777692) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 116555749425206) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411962027) (lf 7305739390291907379208) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 126452897726504) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 4832280616) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 112156629106760) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 8191183108030599725068) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 9060614198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 136347495825448) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 116555749523540) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 7969903248337021779988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7305658340891777351716) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 126453166162016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 954862083492184116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789605) (lf 7231799291609604079624) (lf 15369789605) (lf 15369789605))) (node (node (lf 647199) (lf 3539315) (lf 7969822198936891752496) (lf 647199)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 128650377510966) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 8191246156226359771144) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954862087519248530) (lf 954857688331354156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740197) (lf 954868679756480552) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1117010363385823304) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040845503) (lf 7674521155976508391444) (lf 16040845503) (lf 16040845503))) (node (node (lf 14832345229) (lf 963875879145439243) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 8412553061706957799468) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224275482) (lf 1117010363386036310) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 7969732112650693017622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3424599) (lf 7969822192339821985828) (lf 1122439)) (node (lf 26940786663461) (lf 128650377510923) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1035926877187604532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007335) (lf 7010501413119470108680) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600842271574581133446) (lf 810733698323546123) (lf 7453376419664914595896) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 85769423945756) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1053944574500405306) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 7305577262904345001996) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972877333) (lf 918833285130780683) (lf 5972877333) (lf 5972877333)) (node (lf 93696104703966975552176150) (lf 112156629106728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1117021358502264904) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 6789149498030877360148) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 119856096297032) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 136347495825504) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 7969786155846221561878) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 7969885235038023893014) (lf 286739)) (node (lf 12013838499) (lf 1117004865827602443) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 954862082686631988) (lf 125907840311491) (lf 125907840311491)) (node (lf 1004422578034032798) (lf 7010393326728413020168) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 614411) (lf 3424613) (lf 7674674288259443916838) (lf 614411)) (node (lf 90068884532267569981440010) (lf 774704902646890524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 119852807815222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7969759126551875895304) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 9060286504) (lf 7969930296323065118788) (lf 1812111379)) (node (lf 62126769446953) (lf 837768490630152232) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027423888) (lf 981890279399964736) (lf 14027423888) (lf 14027423888)) (node (lf 2007269) (lf 7969732107153134878732) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897410068490) (lf 112159514787894) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261812) (lf 1117012562409111592) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526426882133) (lf 1053954470507790412) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 8191183112428646236180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3293511) (lf 7453250302382673575962) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 117657073221718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 963869282075738164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 7453151213295266594824) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 3244399) (lf 7305739408983605051434) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 963856087936057372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 1053959967663112246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690218) (lf 8191183105831576469512) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3556941829) (lf 9060614184) (lf 3556941829) (lf 3556941829)) (node (lf 12550840499) (lf 6442893352) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 1117004865827602504) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264353848) (lf 7969885229540465754124) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 156132597514260) (lf 864793387331960843) (lf 156132597514260) (lf 156132597514260)) (node (lf 102816283967642) (lf 7896017206044386557996) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901705) (lf 1053958868554301524) (lf 8120901705) (lf 8120901705)) (node (lf 3293467) (lf 6493947550754970746902) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 8781397866791225835556) (lf 10000375941)) (node (lf 56627600613411) (lf 7516979211) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120453641) (lf 954862084565925940) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 7969669054559328321544) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 3449251) (lf 7969876242132420296752) (lf 1302673)) (node (lf 1062944631225090188) (lf 8486457122796149047324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 963872580610621498) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 8191291192222633558024) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 94567328907308) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 112155286896680) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 1053962166686400584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15973728446) (lf 6125012668180596998164) (lf 15973728446) (lf 15973728446))) (node (node (lf 2080595991) (lf 105562445185088) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 918828887084433452) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610379350171) (lf 1117012562409160794) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3391835) (lf 7674737337554715590692) (lf 1122313)) (node (lf 26940786663433) (lf 136348502524016) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1026919678603984948) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 7674584199774221926408) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 85771235688476) (lf 8781541992974418231352) (lf 5435957261)) (node (lf 16040468655) (lf 1116978477548830748) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1053944574903140410) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 3825377289) (lf 981883680853491723) (lf 3825377289) (lf 3825377289)) (node (lf 3825655861) (lf 112157702848552) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 8043744298613848326220) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 7674593213570546450452) (lf 3514795) (lf 3514795))) (node (node (lf 12953313437) (lf 125353386082376) (lf 12953313437) (lf 12953313437)) (node (lf 13624729795) (lf 8412679162496524402732) (lf 13624729795) (lf 13624729795)) (node (lf 995415378645057692) (lf 1103464381204840456) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244337) (lf 7453313350578433622038) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 8191264178321450680342) (lf 1138821)) (node (lf 15235080355) (lf 116557293027412) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 98963563135028) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 7674476113383164837896) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3359079) (lf 7674701309857208188966) (lf 1663115)) (node (lf 129205167038635) (lf 8412490002516081475612) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 7516782646) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545428901930) (lf 7305703361494888349704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 116557561364520) (lf 8781587036667273412678) (lf 12013707411)) (node (lf 91882494649641645356941328) (lf 963869282075574312) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6107619411) (lf 105560633245760) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8191102043237306908684) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 119852807667723) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115755) (lf 7516979240) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882121) (lf 8634040113371674230868) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 7305739400187512029210) (lf 1409359877)) (node (lf 99517413499013) (lf 119856096346202) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 98963563282484) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 8781316786604770230280) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 8191183124523274141738) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 918820090991411228) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 119854284357686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726117) (lf 7969849198544423469064) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670547) (lf 136348770959400) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 7516635176) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237843) (lf 1035944469373550664) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 6124994653782087483412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537361557) (lf 954865381221548043) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244511) (lf 954857684640120876) (lf 35738356244511) (lf 35738356244511)) (node (lf 136354006221012) (lf 1035945568885276758) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 7969687076654419230742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 7969759141945038684196) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 136348770959456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 8486466143189543338036) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 6789095448238279049224) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 3416479) (lf 7674701319752812838968) (lf 1433739)) (node (lf 3288719399) (lf 8412679153700431380508) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 9150503897146556252218) (lf 14027448523) (lf 14027448523)) (node (lf 16040943791) (lf 5682263784414951669772) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 1116987273641295883) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 6443040808) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 126450683084872) (lf 48934106488855) (lf 48934106488855)) (node (lf 991297) (lf 6493992585651732906004) (lf 991297) (lf 991297))) (node (node (lf 6375596055) (lf 1116998268757737483) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 94564443029548) (lf 12953575601) (lf 12953575601)) (node (lf 120410684874907) (lf 1053967664244621408) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 6789167513528898502678) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899086345) (lf 3539291) (lf 8781623046772594769956) (lf 4899086345)) (node (lf 31338833158153) (lf 810733698323644444) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509461699) (lf 102261024309302) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 6494001586253917896712) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 85768349646859) (lf 8781587028970692018232) (lf 9731940489)) (node (lf 12819226791) (lf 864785690750451752) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 105559559307328) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 6493929530858903093260) (lf 2023669) (lf 2023669))) (node (node (lf 1261038683465875464) (lf 1026919677798285323) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 66524279136297) (lf 1026937269984591912) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976533143) (lf 963882477960216652) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 6789167512429386874900) (lf 3211529) (lf 3211529))) (node (node (lf 12886196380) (lf 9060614216) (lf 12886196380) (lf 12886196380)) (node (lf 15235375299) (lf 981879284283686956) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001951) (lf 1103489670777962516) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 8781478923887937257494) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 8781623039076013375510) (lf 1204359)) (node (lf 1351717) (lf 116557561593940) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 864790089333997620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217805837) (lf 3539303) (lf 7969876236634862157862) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 7896017197248293535772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 1026932871938015286) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 8191147077034557440008) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 6442778635) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 98963563118632) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 1053947873438023744) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 125353386082358) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 1053968763756265512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 981901274516242516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408153) (lf 7453376399873705295892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 6272640672762163413028) (lf 2483134469)) (node (lf 810742502000967812) (lf 125351037239307) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 8486421107193269551156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603336999258325028) (lf 6272568599774962565128) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3359091) (lf 7674737340853250474026) (lf 253969)) (node (lf 130303739125901) (lf 1053928081825792028) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 7516979254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 7969876220142187741192) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 94562832187403) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 1035930175722176552) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 117654187327560) (lf 117112149942421) (lf 117112149942421)) (node (lf 16376496348) (lf 7010438369321756573716) (lf 16376496348) (lf 16376496348))) (node (node (lf 121506572230805) (lf 102263910432826) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935505438) (lf 94565516623916) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909905947) (lf 1026938370301657174) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260709) (lf 6493992586751244533782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73735) (lf 3490133) (lf 7674638258362913259556) (lf 73735)) (node (lf 1035923583015338118) (lf 126452897808486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039078920) (lf 8486484157588052852788) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400238163494748198) (lf 6125057697579801018376) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695879) (lf 112159246352395) (lf 7674728341350577111096) (lf 1695879)) (node (lf 4228243499) (lf 9150566931048665137180) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 963872582355566650) (lf 13893198023) (lf 13893198023)) (node (lf 7584211025) (lf 6493920523659648335884) (lf 7584211025) (lf 7584211025))) (node (node (lf 117657878806662) (lf 864790088797028363) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638307581975) (lf 136347495497768) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 125351842578504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))) (node (node (lf 1564831) (lf 116553870278667) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 8633995055385167888428) (lf 4765294659) (lf 4765294659)) (node (lf 990912328639266970) (lf 126451354222688) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 7969759134248457289750) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 6789194543922755797030) (lf 79174032212100)) (node (lf 10920724715757726105608) (lf 981870486713860124) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634004080183119200394) (lf 918839882200645686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187977) (lf 98959536488455) (lf 7674728344649111994430) (lf 1187977)) (node (lf 1450033) (lf 963864884028997672) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 918839884616663104) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 98963563118603) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 1117009263874179112) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 9150566957436944203852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 7305703368091958116372) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 963882479503720524) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 94565516967980) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913148743045081579550) (lf 1103496271203270726) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359031) (lf 7969849206241004863510) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p40050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499c3c152a58f8a029203fc15b003201fa042c04d01094a8e1778322a543113c94fc6e30a014a76336825ea5370f440fd5299811a47fa94bc8270ee94a5602f808f0ed249b2949c7a9105149c602f9270a52306ac0f9528f890e1422946c8c111314a2e1f1925ea5130f640fd51fda3fa03228efc2dd23bd4a1e414883b91aa20ea942c09505d2039a240c09709011e2e02f80c90f16234c3ba807b0006496a941c10503e917ee30985fa890b025c242528180d60bac073527f88aa13fa93cc1d1011649e293ec0d324f703941905279822249de1af91fea4d349a42425275806a0292939c0d3064549c6137831522f6477a936c4c300be0f8c936526f80be49b622784308f1f1e3c064526b90961402934c02301cd47968f280c88f1f1e3c3bc807a8f2b1e54064526791921d92932c2a50641498e2a285baa4c30384190525f8d2211aa92ec78b0191496e8f082569183235c46086f4a2cb01548b252598ef21fba8fed1fd04b1205e4598816a4af033c0708322a4ab0a9418e51e9802603248f48762a4a721fc3ee51ef812a47ba928c06903d615a40ae48239192208a927c20d059920c640d8830a49b0f4c191524ba39a48c23e2c7c50191492602882bb041a08fa3c6c78d019147ae1cc80c923d60622923c113117549163bc878285170e6414552438a2e17cc2e351d580d64752920c08d0515202e46b880aa47f22cc3ed523d90aa206c3c4523b819e0c8a91cc7dd10fe1e1a90cc2eb0645313604880fb05824862553cad1189a04b45534ad1825604c4568425d85d6097291bc27b246b1fe43e9c8bd0fa5475617591d490df235c43747938f26032242cc8d710b148ce195833ea2f30cac1ce47d78fae45e4188523186560cf28ecc0f923b148be26e80e6917701a445d522d869a08fa910c32b244148ae06491e90fb148a646987d6a44f012c8aa522580ce040c0415223840a196412d47c991921f223bcc8c90ef147fe03080c923fe0562910c33d23860e72404c8d91011487e08381faa43b1f6490283128f0323543c0521ba3b60c4a90cc051016948460468063040a484414687c7242f23543ec51fda3fa1f228fdc06324211f3606480a30f8b1e2c469877e8ed7011c02481ca8ed320c4064876b0f291d863e287cd0ec21da43ba882f23f548563c780c8a3f747ec03d482b919220aa909c7cd10fe20ba908c20504ad483e0e181f299db0a14676520d87c6156421a520b97460a145a0520980964522903c0a106221e04902c8d50fd9480e0249154a403025c26b80e68f3323243cc51ff8f3247f6464878e8fe31da43f851fb800a10c28ecc091038647628fcc2f723ef01ac12e51f591661eb28f9c2251b6947c646987c48f5323543d451ef841a0a8a413c8d3104d47b606491eb8f5247a646a878ca3cb47943c941a58126069203ec0f700f9479e089815a8f371e6c45987ca849302541245167812e459a8f2c25523c71da43e648a391ae228a8f0c7cd01921da43c9424985e60a7a120c241003609228efc20504a9477618891db81921fac469878aa3b3013c05a51d780d60bdc8eac20b04b922ee0f4815a8edb1db445d4805803a00bc11f41a9812606a23b8c7711009470e8e18808a3a71c442d88736a3a3085410b870aa39f06140d751cd919a1fd646b87f4a3971c6c215855aa39345ac01851c78e1a14642d8813f0a951ffe46c87fea38b216446b8882a38723643f951c18a2a14c28dfc15706c9230e46186f4a37b1ed442dc8cf10b521b643688d90f6546ee390874a8f470484385476f8ede1e8a8dcc0790b32393a3b9c77310da171243ac875111220428dbc857236b236443651b3830a0e7a8d8c85710c7236443151af82560cfa8d6c3ab075a0cd414e51aba34a1c2a8d4c33f234f1ed43fbc8cf0fed4696015802d0c69468e10d82f50539468638f859502ae15728cfc6f922654676179829aa3370bc414e51998bd21af420984b48a1f1ae42f284750969141628280d30a1d465e2c691958a2614ba8c9c019005a10728c8c20f041a0eba8c7c3ab075e025410682f3053946162729184a31b0f141d5518b8aee15c4092518983ee07d40ef83daa30f0d2c08b81428b0b0fbc2c251858ace456a8c1c09709be0fbc24251818226050a8bfc6650e1545f60a1802b048945ee3e2917991a61faa40ac8d3102945de06980e303e945d6036843f0e5610f203fc0ff00fd20b641688b30f3545ce21f91718cca19bc385516f865e0d3a8b6c0d901be00c28b5c20f04221c2a8b4c06d09be10f28b3c4e1090945961a68142a2c71cd42dd516189d2039a8afc1190a55457637f87050b01456e0f0860ea2b31ca46de515783ba07d28aac0ff229107f6089814483ef07f406781f6a2a71b0439f51518e1a1c8439b514f89b614328a6c68d0d0e1c8c39b514b80ce0404040514980ce02028a3c10507b20c8a8a2c7210e4e1a0a2c2c09709be11f22bfc5850e0215fa8a1c1e103e944f604b83e92279450603683e7087d44fe033810300fd44f624d84d708f944ee29185250e121bec1a79139847a08d401851378d8244d637d91338bda1cfa898c6a1225f0bd414f512d84260a6a895c4630d2d223646b888ca253118c2e551278246068a892c51d0a3e00c21dac32d076a0e6a132c21305e20992891c5f30a2e1712890c4f709f6362288fc42b08b5) (ReplayFast.packedGroup 6 0x7741eb81faa6e7150c2d952cf82120c8288dc633259d444e88984c709a24442889d11b098a444a9b8c6750cf21c2a9b7c6350e154db61ec810523b2070c02782c5058202dc999936b8bd24afe388873e9f4f3e9c0b192be9f4f3d140b58fa6a6d302440e553678bd61cfa9b2c0e102b54d8e1f983f10e154d8604682df22961e54008935f906210ba8f5c08d05be47aa8a5c08d05be0e648a5535d87da10729adc4d9087d4d66177874aa6af04241915355804a056a9a9c75914e54d4603481e901cd4d3e07d8322a69b00ac0a1534b83d6056a9a4c6b90d654d1e36a8748a68b07a417683d3079d4d0e1778320a45701a4915534185861cfa99bc3d7020a4cda99fc1050a114936176924ca67b07b41e7533b873207440c4533987ae0c8a99bc2ed06454cd617681ed255145860f69160a66705140a68117069d4cc631586b2a65f0f7c217532d8aa60572995c6bb059d4ca640d87cea64f044c0ae522f83d201a4917532587da10828b0c2fb22c14c8e31286b2a643139421e531f900e1f2a98ec6470e154c6e195839aa633123c05153178bd2152a98ac73507254c4e26c843ca6230d1c122530f8c9e4c3639a868c8ca3194439f530b805e107a983c8890f2a1dd44189306a61345ac121530780f6001421753058e1a1cfa981c55902b149ae444926a8deb204c37a530190fe1b32975d2eb079d4bfe2b48160a5fb0f9c22252fb872a0f3a3ecc0f105aa023415480350fb14be61ca8188a5ef45ac12352f58ef201ea979c56d02c14bc62739140a5df1d9c3f952ed879e1ca4975c2fb0e914ba61ef8430a5cf1ca43a4521d85aa487414652e58d722e8a971c64f08414b8643488bea5bf0f9c21052dd8d760b3296dc10703e94aae0e3873ea54b4a8439f43ed87da0fac38552a180a20b1c25980b8a52b074c444528b89661cfa93fc7ff0fe549e6163873e809301248a4527585ae099c938c0ed007e0ab4903526f820e141a92fc64d0e7d497639a868aa4b71f6c40b83bc8faf0b543eb52078112481a916c0892549488e031925aa3fb018c8fe517380da45ca908c0f5254148362659294a3130b5c938476180ca1d82145c08d051545f6079927e91b3023c92f48d7811e4a2a46ac2e324f1234e0329222919f133490648c98bda4622463c5eb2311231602a917c810301b404048c380da4aaa45ec4c524dd22de0449274916b0b7490848b380aa48b203dc05f00f50626045818884ab018c12a40a581120292146c08d0519062e045818a831f022c0c7443180ca10c2050c0890141119e0478466885f0194217443580ca10d2219c0650865096e031825a84af018c12b425980c609620acc06102b11196047846488d3023c23440a38112028a147c08d051d11ae047846a831b022c0c648ad919e230a44dc8cf1135219e46788668f43233c3d0488f919e223a422c8d710891d9646487648f7b23243de488991a649723afc8d30ebd20e646988ac903b234c41c4813903a204a3fec81d0ff91fa640e87e88fab20743ea47b9903a1ee23d2c81d0f49221e444888690d32224434485f9112217a424c889109120de44488368f6f22243db48a7917a229a44ec8bd1139211e45e8846906b22f441a4891917a22423b3c8d90ecd228646c88a0912f236444b481b903622da440c81b1101215640d8854904b206c412487f90fe22d23e0c87f0f8121f6459887c900f22cc403476391aa1d8a410c8d510411eee46a87ba8deb231c37a48bf918a1bd23b3c8bf0de9004e3b380128ecb1d9400947638ec6004a3afc75f00254b661cc81d105be0ef28efc06323bd0976035825ca38f17ac8e351d38e4a474a8d1c0952345466e04a919aa33b02548ce518780aa461a96bc107229d11f604b847c817b024405e40b9812202e21a9c71306a511fe04b847e8907025c241426180d6098212fc06b04bd098e035826285470254151429b812a0a6a14ec09505390a7e04a829ea25b025489642a1812a0a822a5c7110a9544c604a9130887f01b421f415b80d2056a0b0c06902c1020e0338082816f024405b40b5812202d205dc0910175057e034815e82bb01a40ae46538e1e194a2a8c7110aa11536388854c8a931c442a4454f8e22153a1a8c71306a10d563898354869f1c4c1a747378e1a1cda893c093224d068e04981a28343024c0d041a78126069a220c06d0881110e0368442887b01b421e516f8e2645ba8b4c3ef22d14b560819208809b01348aa426580d60992969c1c3255948be17d922e8faf1f5c14652d183ba479e03491e6a59f18c401852cd8d721cfa965c2b525931fe43f2c8bd0fc94b1e35e873ea55b03e40fa529180d24ab23eec6c105951f6614687d90fba235443f87ed0f0e0c4405083d12521481690287d880ff01a40ee807ea58b00648aa52c38d8212d2960c01f005a10fa3d6c08b0f594afe0b89014888b01b422252bd820e14323d6c18f0f5a0a3a91fc7350b711eb691f87ac903321fc40c52bb84da09c474c52b98e021d32420c81b10814ade3bf87a791a61e9a95ac35b04da2c92959c08901da0ab401f80a0a563024c0f392a8a55f045401852ad83ba056a94ec06b253948ae0ee80e6a29748ac147512f812a44ba3c8c4e50cfd03263c880c880fb011c033807c8097012c8a552ab8212136407352a982124a9e26d80e69adf15646b752678026)) (q (ReplayFast.packedGroup 6 0x1c2c34e86430d8540ee2a985b2a05b17b482250018e6e528c2d94fb9a1b240041ad90989e4f40ec7dc835b20593c5e06c80cb0a193c167938f0506b63c5a82dc0d720a7009c8fb504581b2032c04b80910052005c82284210a1a12da822c0d90196025c04886bd290122fe45f8f5b90be14ba25dc5ed09753c1e362874a93c318ec4dcc8910ff125e619491ae92bb0ca419f49478d9e21fc3c9417782ee521452b493b844652320bbd35501ae032c04b8091002e0254013870d071245248fb949507b20f54a53817712ba24144dc823f1276251c1118979264625f414289e10e7e17b42f3896912e2118c78c82ad215127864ba80d90196025435e89690a16260427c830b2155251e04a894693730f6404a89e1280d05de1c483d507b2032c00b91490e1a0da40bb85eb0e7e26e44f0894f0eb225524f0c017004e525c35f82449373005c01382a5047e27843ac89b9137d28562318692937324cc04a89b893c302544dd8921137308844a3cf07128e0e648228e6704de416a4a3d0531f7a0d7c81f491b8d8a245e30d82850d2905de0488025002e025401380930292072c39e85e7059a08fc0bb891b142a252c09882211e6a3d4c1af8f5a82ef0ca40bb89b9293a26ea0bbc3290196005c8a489170ff627843b7885f124228644a781310a2a08840bb853102d63cd248bd233067a04c448b8221128d27864f081310eb2287a4f0c0cb002e45243fd885f0ede05dca54891700f22782a54c5a12381529e4ce8759135152962d8870d0a321c948b98582a947025c04985e329315286a50816b06be3dc20bbc1771c520d7c71054a19c5205ac7ca51bf8e3e46faa4fc5130b2214c2a4ec5150b4204c4a4dc53120470cfc810c7fd10c13c1e048809501263c1c81082a92045526628d85dea92f024404a83d90591525606580d503e94d5606a9354a92717c43a654918cc61c2a9cbc091002e0254013873f272e0b3a9a9c8a7101d295e9a98a56a91f224431c548d8c3618eaa45c0d701960c82a44c0970126521e29086030bc152163aa875314a1520e389873ea903143425d547f8a42177aa3ec7250e6d51ee1759472a8f3014c05c46e996ee2d841ff8b508ab71ba4377855a8437086410d870aa8ef1c2c10d83aea8eb023416a8792a8e7082c12f547189960f8c21a928708d551be26783e30cb210d2a36c659086551ae23f848528d317949fd5467811e1334444546585c6076490a546384d6080411445fd8c2217f2a30c10528bf077c073545d820a516e0f080e6a8b3438422a90f2a8af139c221545585d20adca29c20d053551460ef82ed07ae0f3aa1ec0692879513e29093caa89b186c31f544b80b24c92a24c48b09123b92a23c85b11493eb60ef81fa9f4f3e9c7d6816302e2407c3488fde9f5b3eb40b58f390d223d2a7d6cf790d223eb2a22ceed02d63b52a21c6b50d7211f2a20c1671c7d50fe7208e2502ce3a72a1ec06d0afd50ee2738748a873041c07c8eeaa86f159c1f987490cea10faa1ac69126f550ce01a848b014550c62e08464a4730aa491c542f88b21154804542d80aa052291cc0a12472490233dc67b04bd50ae17683cea853025417980e6a84f1ae43575425807200ec79a92a11e81508e09081a8a8430164018541f86361b0405582cca40b0b5418892052481507632986bd0d7e02f2a0dc2d504060a9c14654198dc60c52a0bc56d282b078c08d815ca827159ca08c4e508854fd626f93f4a81f07941d282f3079d50361d2919ca8170b14192c0fb01710c7e19280d1063d50260e2873ea80f0b2c1669405838e49e2a01c6190c755006289858b0a614ffe44b888aa7fb223431d53fb8a42176a0a6c1150341051e0a68019028d4fe628d8548a7ef16c49f753f587de10fa9e6c639111e2292211d3cd092d106e20d801d08454fce3fe833ca7e31c1c32953ef8bc6146c2a553ed865e0eba9f5c859111a18e4377852ea7d3146c2a753e784720d4a9f2c32f06a54f8e0cd81caa7c3104c2a753df8a3215329eec5190a954f6e2098652a7b3470c91953d7852e0eba9eac85b10194f4e31286aca7a3179423a85d8a79f179c9e553cd9142210a9e5c19b0bb54f26045808f275a1454438885b0a614f1e410884ca78b04f42a753c38c52189c01853c18a361762530c13f06a529165308a44a77f04cc0d953bd8fd20ad23d9c8090f654eee14b86aea7730cac1cf4a618eb229829dbc20d05394ec6047808927614ed6047808d275d4ece1e2874d0e960ea417a84e90db94ec627c84948e8b1d141d553af8c361a629d6c5150b954eae3948750a753018c417882b23c648540058256a74f023c2678888a74b024407c80e6a747006411f53a18bca177a9cfc3e708794a36946865ca73b014c05b43c387320f0a9cdc34d00aa09129ccc78110514a5e218929700f54a9e0f08107254d20b60308559119e20b40ac53978e261c3c12253958c561ab2798cf3121a6115c8654f31889611448674f2b9e6219647954047808e02da9c9c11b2521180630093918a4217629c7c1e3023606829c6c6c109794e2e2e99126a7131ca43a55387820202129c2c64f083d4e0e08a81db036e06829c0c24104860cc41a8537f81de010424780a4a6fb43c41ad9012a6471adc991537b854e080c90e53798642039428451e58116018c17181d123c94dde0808082a6eb) (q (ReplayFast.packedGroup 6 0x1c3406f80dd01b60334035806900ce143487a8ff1211e3aac30785e321ae09bc13590c520ca4d0419050d79232055c48343598b660d6486b505984de09ac82c49f19312094c4f850d781be0334035806900ce143487a8ff1211e3aac4c890e521ae0d7c4838079131143960338eab00d6423c03690e900d23fc42a980db003e1d1c87b82e50cb2134c87290390116073c1eb90c501e209bca599223002210d24c8c0db124f03340fd435981b603344c881fb212e037c066850d0d021c3406e80db0046005480e841d297a0c841ed83c503ea0d64a5f873f0d6e249aa5fc0210046005420e94bd01ba0a6c06f80cd0a1a1a042f3847d2646249e36e892713321d644d3435980d6019c1ac8e82a97b1afc11c94bba7e20d3a80ec0dd019a007c00a86bd203a520c19085ed047205141aa5097a12e0dbc1ba8900a12f241c1be8958a03b2324a4149918046005421080df019a01ac03480670a1a0d647268e831d7a0d6c4c489910802267a1acc06d00d601a40b4901b1fa24034803844b1312249c3a383589ffb1c6c97091ca924f01b40348067004600541ad8e4d201a40741388659124e1084803844b121d249e340892686b301ac7fe835906b6425a7fec06b00d23f441ab8ffca973037ca5bc0cd0a1946c628994b723624682a5bc131280152d600d91f6a9670b5c9d454b185ae488aa57c76104ad52b6382870904394ade2b6815ca35f03bc0e981ad0b824c6495b91aea9570f7c224842ea94f0804a4bc2e504ad52260a481430bd61522a03c4ff25eb4bd442753f3803a008c014802f224a15329e6c82310794df6273843ea66318ac35a528d81c6034c0fd523985e20ae41905237894a47161f4847ca35f043c0d6818aa1df174c0d450e5878a180c0d450c3a3a247da000c399055243940c48001001e430a872c7af23ea494c3c2828b00060282864c5c1031d430e16a9238a16f073c0888158a16301840eb8792a1570f541d450a981f206e405a507d8a4641ee1fb870aa0b7045c00d83310285411616e825aa05b07540ac46018bca11b43004fdd883201543294fdb89c61a941fb847e9f73229c4394f2791421fca789c7191e0b1d543a98cbe98931ff4468872e959b3124095813115993126551812d18913bee035825f004e039a536c5c7036321b40d84a658e4e1d22531c4010a6a217443088910ffa18fc378834094af1004525c61b0c711bb637586ed2935291e29085d927ea161a51cc3ff0c7128de11283410ff21fec448885f0c761bbc2984a1f88ea12f250cc4911092224a4d6c61b279a1a4a4d2c33302720d4a4d1c6c70c3a1a4a4c6c6c101660b324aac053017924de04b8095266124962849006921705dc49b890b1252255428589ad01b2035c0658097012200a400b809512b6249499186bf137e1b7449582cf120a452421f89110d8e193c1b78a1892b718dc34349378a1625544d689370d0e142c4d189a502ee036406b80970122025499186bf137e1b74167895b01b2032c014864f2412263421f837d143126763ac899c94334394758844b21dd24de2858955135a24dc3ac8a46926f255419681770a1624dc4d6870d01ae009c8fb80d90196025c0488029004a025438e82530d0e4c8c35f89bf14320b3c19c864f2412191c21f870b0a22287c363861d2519287e4be89f306da39e4844844b211528663908936935b26a44998a6304a61a1c04880950d7e26fc16682cf13020bfc10f836d246e48c249bc0d7004e47dc285817701b2025c04a8685264626fc36e8937135224cc5318a7314d20ddc1298985a0f242343489094926f035c01391f70ea629944d6893714da261412986c706da42524d2c097012a1b1436389a50d761ac2506c61b140f18ec501d3f3112926fe048809513771afc11c82ce92db3f8483f835f2185142e285895593761d644df494b90ae218c2ae4949825a527a4a2c62b0da61ad2285d4850a16295a34ec3b30e95142ea53817726aa036406580910052005c82d869d0a1652544a4894b28fa52242c4902d0a0e10744aa8a1913da28dc503851507fa14bc4a28857236a17142458f17213a0d6c86f495582ee4d54a53905b0d3a142ca4a89490eb2287c0bb894b26aa529c82d869d0a1652544a4947d205a1624a44875913f61d6451c8a0d0a2a13d41fe852f238a18524a7c2230c81252e34e90a89293036406a8091012a024ca5185eb23a6072c4a4860f027e3c14793896d06de42dc1cc82a91f720f5c86449459df63c7c1ad8f128a1717c428590012929142ea4a817720b6529c9aa80d90196025482285ed2156142c5258945129628dc51c8a03050a13e47ee907d06b642ca4a2c0d90196142c04b8fdb129e25544a284f908c64df48524fdb812e025414291af1fb642c41ad907aa35f118c50387591419292e525875914d14366129928ca157411439e81770d3a4d5404b80950d661c842f880d921521c1439b94370b0d411639085f1012e024404a80930396411499187490da61a1a854ca2b0eb228ba822c70d0e7e05dc06c80d70e6e411484cc6dd0e91411606c80cb012e024434086c30a1a41142a284b6a003025c04985e70bb93c5e78b8f0109123bea78bc48b091a401a34ed4950aa605dc06c80d50e421cdc800860f0e9240ec38680970122009401380930bd6072c39f8f170a76151409f84b70672) (ReplayFast.packedGroup 6 0x150c3888fcd00425394225925f01be0334036850d20dd5396487859306b2498c7e694e7121e164c1ac94df0b76150c38894e4a9cf037c066850d20d95396010925fa4be4e6a2c9c7550b2524d641d87c68b27164c228844b121e537c7e6835901be033403580210a1a429c88794b320ea09ac49a54e380d6429c16b826b01b603340fa81fb0356070c1e892711e6552ce327939a8b270d64a5985a90b3a164c5108a3d146152ce7e680df019a01b42869114a1fb1fd41a2490f9f9a037c066806d121e14347d04df78bd24f72487cfcd00460054010844b08a237dca5c8f9b1f52538c2a090fd083e52cc4878f60a96701ac7b7826b296543f60358f6f06b2193c87e54e3889652e47cd806b1ede0d6497190fd9ec209ac87e4df780460054388870f084237daa6fcfcd01be0334a6f850d1f15537e7e685ab29be52e487954df86b201b42dd854529a752e487494c58896437a971c023002a4b8aa59c35921fb1d5449a503da1fa235481e54a18c961cfa9f0c5190bd24f8294bc4750d5947a636080b3097d3f3627d835913e1297e1ea81fa94870f8c2324a3d8e52534a4fbc2270c8127c63aa8a6e91bf019c044808f11be38342528ea893df24f475348dd91ba26624f1c2531f9527760088003252d27663fb833c9313186431c496188aa400a49ec44f08aa436a487d0f70e7d241e2f29482920301a40338ea502ca391a202c06d080a113c22a8f96880b01b40338e2d088e38aa1acc9010e6a0d640368069080a241c487844f08aa24f40b781691e861514801493d80da01a47f690db02c615147c3490f920e240420285b10e6a0d6438680df01b601a44f4898913c6055c4878a4313de297c7fa860f0bc61cfca59893d13b213e44fb493d92c201a4a6286c11f82089c49e492381b603340fa4915850a3f5a487c0db019a01ac0348fcb02de0dbc79b8961027e07d2483c901080a16c448389e91312243c4f14907920210142d8873506b2241c27d8a2d134e243e0ab89010e6a0d6403480671c860dd4a6f49079332289c8f4891c880b240439a835900d2019c011801513e2290c7e68421080a26644f48a1713ba28f2202c9010b66154c011801506b2290c2108735080a243c0348067120e245449189dd88023a941ad8e46880b290c3438655080a262446ec4fb134d10160118015084201b4034806700ba0dd41268e431d4a3a9c0a884c507be111c21988dd13ba27bc41484050ec547a6034806702ae0dd47214fcd86b227c452189010e6a008c00a84211f9a425e4f4875913ed40760a9815123d13f36036844f08aa3f3486d4a439486538a7e6d01d1f9a425a80ec16900da01a4801844f14bd3f3601180150842407420e49f192021cd41ac870d00d601a4011801f002a27c42a994a129ca539c0b781691e6e3f340a2841d21ae44caa73c06b00d2008c00f80151f9642240b18421083a3d9c80e8148a9cb03cc06d80cd00da01ac034845500762624a728fcb2116058c26283df1ece10bc0fa81c3105206ac78887812631539601d845501e601b4035806902d20dd47e7807b098a0f7ca70c775104e10baa50c06b00ce01b4034801f002a39fc73c8e3d098a05947108149028a070c0d581c51c0e520c07790d71cfa111c1ef8041091e10bc881d3990145435e01180150c96108252fc98906ea243a4f8c5b31201267e35f873e9203267c4c889012206297c1ac806b00d2019c00f8015131245444f883890e66290c7e983d502c6055ca5094e113c527c64cf89911202297c0358015004245441c4824513e241341ec8275210927c6135826f07b241824cfd103121d256609885349203440c52f80db019a454439081fb00d2019c727801f002a0e244ac90d71202534c0a48915026238ca4acc38900d6019c74280691c9e005401089f1048a39c41338e9d07a63adc1af8959044a267a881c06714be0d6438680cd00da01ac0118015004245444c8838922063b1474284471d7e538c52182450842107c73885e904ce3a741e991bb0e7e1b049a154e3a9be2472881c06d00d601a4227900f21460f54881807906be241aa70d4d30291537e48784fb125d53461c4915094bf5344399915094871a044f88a4309f6269c1298a5e9f77155c7dd508180da01ac0338e7f208f411c13a9080a9bb1c94a6954db80da01ac033844d08b239faa6cc225140527c634089f0a9af099c1358e9c9407280ca015259a4b20c4a1acc0db06b2249aa67c26f02e23d5aa66ce4102ce38921acc721299a0d640358389299e535ca5c90a6a9af007c00a94d529a60524035806900ce535c71e81711e6d535e035806702d6059c71054cf86b21c84a6794d1a9a2534ca6ad4d5144e16ac4f154d58b2a16644f454d380da01a428c8582a9a353442d285a113d1534650b85ab13b9290e4cc82531485533e1ac80df019a019ca67850d1d99533ea66838906b201b4034801f002a52e480c94cf0e4a160c28c814902c63ea2a67c0692032435c13783d921a953361ac9150a997096c3cd8158a99305bc0b18ff0a98f1cfca62c01500421af4360824686b31cd41ac54c389561cfa18ec2b7063953062f3873ea97f04c491987fb10be527a872d02124650d661ac90e50e1a425ca59c0db019a008c00a81f50bd604fc39f835506a2193438493810a9e1b0420f50f78d82090a872c35923a6)))) (q (q (ReplayFast.packedGroup 6 0x49c451683d10f061ef4a31833b07190376034806d00d63f3c16b94b9201a033402e8015124606e406e8fb30f5e47d404581d10fe2032427884c30626402c15284a501710376034806d00d63f3c16b80df01ba017401081ab03723ecc04581d12676062c0c48fd90b7a0e5491b829b20160a9426191dd07a226421c7d30f0e6a0e3a518c4b3083d28b615680a0871f037406d83d5079e4f941c749618b261014a5c816300da01a44b0900c9443150420e4a17aa1201b4840888584d641722c9c06d00ce10147538593110927fe04682050ec52216036806700d2392408688851322019c03680691c920f5475a81d500d639fc1ec8e9705ae0d7c49180f513fe47fc46a80891cb206e470949ff89de13c452649f18bd64f722d4ca170b522882470c045235d164e033806d0b263a9a3ecc7050a9d164e2a9806700da535491f8ec4880b037c066850d0fb227c40368067080a3a9c75284471d5510164f887d9080a238439a85930be201b403485b90b7614ec3948586921f0b5c487492580d2019c7238919888e3932202c067080a38c2487c2dd1d111f66036806b124a27fc22a87d9297242823ecc0df296e1f644ff8455124a27c40368fa11bfa246439f47d993fe115449288e100da00844878f290fb208141008a2d217e28c48374f2980da3e84516c7351e51243e4ff845513e228b23ecc8e113fe115449285930be2037c036806900461cd44878f29201a43440eb80f104de1f6446d868d0caa52c435e86b7099a11fc8894f2981be0334a7b4dff855a02923ecc0df01ba036c066806d0046005401086830d7a1adc35f850908fe1b7414e80b92222445c85f87d91e5927fe49289f111c2164c03690db1f2e52e44ff4a31857a22ca3ecc6910fb127fe03691070e6a131c07985b90aa601b4035909b00d2400c06d80cd03f607d41ea81b720792496492844f089627c451689ff29f252e4794906d12320d34a634a2d80da534a4ffd4b91f3524964f8844b089e037c0668069124a01e44ff95110b2527fe227844b13e227fc06f80cd0a123e6a4ffc5930be2113c22589f111c201b403494eb21be1cd42dd853b0b0e1cac92e49f191c237fc39a8023002a3d4420e85450b2627c406f80cd00d23dfc4ff844f0a123d1c2ac8a310ea628b24ffc8e11efe00540118f5100ce10742a289f10b2601a470d855913fe037c06680670a1228b427b8e309eff23846ff87350722164c2f8806d00d2238401180151ea2107429c85870e06151420f864f06a53d7e258928a9ea337fc4708f510826458a7a8cdff261a23824f8cdff11c2164c0368fcd21ae3e8439a8f5109f627c27a8c06d00ce38b47bf873500d23d0c0eb84c701e601ac7b5805d1ea250f490a87bd0f921a3431b864f1ebe00e41358201045a095419d835f071e0f547c94f518b7a01b40338e2d1efe1cd40348f4303ae131c079805d1ea21e5444085f90aa616e27a8c0cd00da0054044808f01163b9c7cf8f510372129405b4f7f80d601b47b582d705c63dfc7c983d329cd50f606f806d0112023c77392371f3d435e470854529d93f3606f80cd0a0e53f4a7d94c29f0f21843fe83449bff52e4470806d00ce37fc2a28e271f0e113c7c54dff91c23f346ff8f8a9f9b3f34033844f29da389a7e6c8e100da3e1c6ffc023002a435c20e4a279e261cba48cc0db019a07140fa48e18b2617c4a1e806b00d2019c0109507297237fc7e68919144e1344a6d8e9d1d9a393c74280f505ae111c2ac8ebf11c252cc8588e7123c60804133825506be3adc06d80cd14bd536e2f8943d29a9289e03680670be250f40348ec31d8a39243088555144d24666ff85f1287a01b403494e329b653bc22c900d21a2155448c54ef80da536c010911521a6115488494b329e253baa71cdff0042112c228844f221e4354a5994e320e924661378918aa270f649ab4fcd80da3f34a898fa308b23e82a89c451089e3ea27e6c06d00ce3f3471655118ab22462a83c0df019a4a242868dff80da541c6ff8451089e43ca6ffd0eb08b243a26fecdff08aa37f2944c0db019a4a22a87c2052445543611383452a1726e432051fb85ba47eaa7dc0df019a53eaa84c2ff04de4202a83c06d00ce3a9c756844d1d5554163dd87ecaa071f2412b550184ce52c2a7fc6d30e9553f601180150e221c3c21054fb895a142286bc54521ad539e06e80cd0645435ea73854521ad53e600f80150e261c440a44ec99d92123470b54f78a121af434654ed80460054a7654f5828a53ce38786bd226553b6210841d0d7a539a2c9c59306b253b452954f181b6033403681f503f606ac0e183d124ea3cbaa6dc06d00d6428ca6d90a0a9df41c422c906ea9db1d4c52654eb81be03342844fcd9c6611347184885a9723b0a3d0c7f90fa609fa2c9c5931f9a16ac30a88850f4205f2a74c7050dfe160aa73c01f002a05240a294e58e2644caa6fc5ab1d99498e487873ea4bf1a3434586230ca5243e06e80cd0d1a1afc19045939f9a537c487859324be539c225835924c65392794c0db019a01ac84e899103ea0f640e183d10356433493a8f28a9cb037c06e80db019a01ac286909d228e26440fa81c304d643341e881ab29ca3ca2a73c0df01ba036c066806d00d61434850826b228e26440fa81c321a20f440d58f2d29cb0b5c938525f921e164c1ac94df0b76) (q (ReplayFast.packedGroup 6 0x28fe240847f0a360fa42a74a0b890211fc01783f527960a82504c01b003a0a74072847e940b1cf43a4874f0e020e942ed49eb8cb23dfa4e1c73d1367066c4bfc5db0e120eba4bdc08b011a4ee24a1c0d101a60a74017847e90870acc53382b10566210a454c4e905ea039a421c4231152121c361808f011a24fc53889431086228434c861d0d0229124bbc4e50ace4e7a4a1c08f0112125452784f513f124fe3aa8a4e9153023c04486bf14b24ed445488b99092125c1ff89f885670ac415987591171244e38183a891fb089c15a48b98846023c044808d14921aec35b894d147e089c15a87e71092125c1ff89ea8fc3066c6f842b388460acc04787e1276a268c522897b0d7e1a044bb48ab841647da3f0c423011e02244548849092a13dc15987e1115221249d888a5111e28fc30d8939123d1f8635f893e8567023c044808d0fc21a5c45588a90fd2212445c82b28fc3022404687e10dc20aca3f0c08f01121f9c42486df0929108e045808f0112023447e86b70d7e1af45048a0b1286244c34b89a30d321b1452286f10e4e1d2c37082b30fc220241cf875b0846270a489c089011a22ac3f482b30616244a47ec8fd14b225ee3ac8a3e91fb022404688fd12f6282c35c8a6712a64ed411393bd115525ee3608a0a92ef1d4c4ab49518262527a49cc2250c7523f649c88fd0d761ae44a148fd927223f43608a09276a186c452888f0c76089448948fd92a24ed430d88a5111e18ec11288fc927302240468227056a1f8445093b50eb2281435c8a4888470f144d942b1856225fc49c8963011e022435f86bb0d8225dc4bd896707fe108c9da493992720c2c4814fd9911e18ea45cc6e509291f8e3ac897e856325fc48182b112f61aec35b86b9202224e44bb89670fc6088c4478fd90c810ac67f188ab0fd222e41588a4491733f8c45188b90112023436386e7056624e4360896709ee258a158cfe3114a223c15889390d7e1b044bb89670c3618e47ecc3ff12c50ac63a989831206022404682b104463f627f1c7531fc6260a808c089011a1aec35b893912ee088c1584ffb878a1d2a7f1c08f13464ed45228fd98d0225da7e8c2eb04c53f3e44687d09f9b00ac00c82449f8b044c00c802d084237dc20f4fc3841609827d9d4430d5d3eb60788f7e9f3f0f547d64f97865e0eaa7c9c4e305ea1aa436e4f7f93ba52ba7a8c20520893cb639485210c0615f2794c60327f53c0602a814a9dfb100ca26417382e6386a767c10106453ad61d782b7231d39662018401169d37f609190ee9bf308041718254808f03dc0234df38c9e08341214df18a36176a6f7c1e702992a8e38583ed152f18bc0184a8387c212242324a538cd64df251ec21323352216823826f110928c607f8082945b077407c920e944319b413149618d7218c423986ac924b24944b08a8d044a2a5a4b0c22104462a8a492ca751506089c53b48df852e0b2a3ddc7bb0f8d141e71981691e911016229848f008203bc26283df080a52ac414882b1042213c20385a109fd1016229848f008203bc2c88595080e4f1c27f410d8b22165406ec59b1b51036e1ef84c5091e01049bf922d0f060554415842e80bb020c8aa80d3003a10f2021c659292d0056034840501ba017400a804308a2113ca5c9018808701a403381271c9e11240868e46802b01a4033805d0086037406d80cd00d6008c00a85071bde38f4a5c899103ea24941e883d9035639048b1930f0a8238ec39f92750c9628c4701450781be0334011801508962584510850711be2492510c0df019a14342258a3d144228b251ec0db019a17b40fa4a2d81be0334286844b12c2113c03480db019a01ac4928fd11e024c3c4c881f50e6a498c7e283d1035649d47f24a2192c24a2c492496180d253f46fc492580d22494225844f200d16a62f4854e80bb16a402e840512c2010a50bc4471d9d258639a85b9024e036c06687350b7614642a785eb03e9248e28a852e92030804a8048df883a107c2a094a091bb1f1c12b45a980ba010c8b1854129fa1cfc325930c8b2716f4307438f8baa068a1c6c52b0e150176202816300b90436a6a8023002a043451e841c80bb10140b3805c821b01b4034857f1bee17c41ac85a90b3a168c529405d80ce037402e8ebf088e52e4766405d80ce01ac742804301b6033402e8ecd03f60f5475b835f11b901760338df329f6037c066859280871014033804300ba058c0b38eac80bb010c06e806900ce390c2288ff28087101403380dd00d2010c721844f29725322021c40502c6010c033840501ba240422394b91d55010e0358067080a058c73c94b91d560e3c73282010086008c00a805d083a107c2a0864b071901762028163090e237c08680dd01b60334033805d03ea06ac2f6838d0966128c7068ea901de028c1f192668b27530c283438f802a008c327841f25c6150401090f7071b019c20281631be21cfa021c067080a058c6f880cd007a01140218e0d1d4a39949528023002a12c451040dd8b261014034806d01ba058c7f640dd81ba10142c9816300da01a40b8900e81bb25842028593251201b4093806929721cd49878a1702c601dc8068fe31f860e3c7fd838d1dfa248c06e81b9021e3eca1c6c06900da01ac0b18fcf006e033402e8089055a0e340d5812b2286518c80887bd098e51921c6c2ad05ae) (ReplayFast.packedGroup 6 0x46d44d185c51bc21bbc3938f070d25562e38a85eb22b215242a78127026e4944a79928b0eae56242d88329067e1fcc3ff958b2a7646eaac5c505076607b4ac8860f09c25632aaed1bb0b6254ee274915aa40f079caae51598e2a0cec28e851f0a3253ccabd848303da0f14307815d09b6562c9454715ab0617acac785490a9e049c09b94f30e2a5624a7b953a8e2b0f14ab9919b12261d3c38a872722b2373c6f28cc11b120a0c36292071bc154ee94587572b12466ca8d85b106520ecc0af8505067e1fcc3ff95912a765632ac8d1bf1b75563e19d87010a3a147c28c9573251653cc241815f0a0a562eac4958d1a2e0dacac5558d8eb6342c67e8cf71a0e118c27b81572025562e28f851902be361c6e68dbb08c6055c1c58feeab1332fc3ad8c82a9ef0daca7b558786de32f2ac2c38b0e6d560e3968757290a0f14ac1819b231a46b41d687032af9560e2f5872d0eae1d4c7898de329e6361cac185f1078a3734231957b0a9e049c1c08cbf06520cfc3fc87f3114e46d42e285c90dde05fc34c8283075955ee28c957aab070f143f0957312261d3c6e687290e4e32fc14186c51b76377c903c3292256145c30e9206ab030f14abfd1ad075a55f617a874aaaf71c2438083ab03ce55e6307957789d21d2aabac0e50c1d210e1d488430e1555ce1e2874caae3104c1f4847eaadf1c3c19a86290e1555b627c84f51aa155ae27c84f51ac955a627a8bd8aacf05fc1d554db8bd61c14314862729b6153aab2c2210679558e28c85b10a91558610f8344aabf139c21e555d81c207b48d6555ba2d608faaacc17f0b952a8e3938aa2aaaf00c419a8aa2aaab1fd4432555390e2219c8d054658a325192a94c86710e146be8d795289ffb18741948ffcaa13089ca8454658b625192aa8c02d003a050aaa7c62f0e15553603c817caa970ebc1d582f3053955261378eaaaa8f1c1c1d451a9865204ac1b791a9036555162f1851b0a924fbc1f4954380ae107aaa0c72b0e1527864f08344a57f178c95f553f864e0cfaa9ec5e30a36016402a854ea61f4c3c14e4a05844e2814a464f5b8a2a100452b8f5b112554ee2718480aa7304c4298530f8c524c3aa9bc36d067954d602c8420a7d7100c9f555338806545ea8b885d0a5d54c600e9148aa5f03e405a552d8e4a1c2a505cefd140b26e4a8c49c38e7a270c50584e3140954ae0ad8586a75f0a0c9d75529878a244aa93c5a514c5408e8118534a9f353e444952b9880618e20cec19d079a4ae42ed55258ff22244a01552386521c743b3550786520cf2054c0a92a0d54868118950aa3f21843d2817caa3b055c43087a502f1546e3908748aa330ca41b5833caa2f224452555158d8a1a4a4d9c5e7136541ee1fa907aaa230db47c35509844a2c0aa83c149039554062888530a9fb014405b54fb912622543fe885f06861bcc29954f990be14d2a7bc36d169553c6381918ca32b100c8ca54ef87de137c23f491392261d32a76c3a903ca068a436c86d275953ae8de9400a9cf1ca438554e38e4619faa6ec72b0cfd536e09b8030a9ab121426b84bea9a716b42d78d54a55f025c2a4854b07d24aba9e2c5e9082a4f12a64c875073d531e5ab875d1689530e69087590ea636a2690cda70eaa36c268cc0e302b51d5e68c875b0eae1d746f34d199a321d543a98d169a3334843ac8d18a9730ba415154b7805a52be00e8148a957007412254978a4600c2a36c3f709095196392857ca8c71c9c311867ea8c3470c98d545990be224aa23c4e305ea511aa27c7270cfd511e151802f0909167e2cf85a31ab5078e0f1811b0345510e46687f510b20cfca1ec6f30a6146be1e291aea86f511c29854258e3a481aa0cc61b1271501e7c886e31f154fee0ab91b8a3d347a42c68c52a7a700c419b93cb8a4a1c2a8dbc515275a46dc29753c781ea49aa9ded4591d594ee63fb887090db21b49df538b8dee1cfa9c2c31b05a14dd607081faa6334ee48e192308cb710ac32d530f841a194a614cc2925c71d6c3ae8c6a985330943ac8c28a54b10f433f528ba5161d743ad8de2a51734543ac8d1ea51310ac7d1526786d62572931c417242308ec329520f95de04cc6d8520d8fee0cfa903c8ad114947ae0ed80e69f0f3e1c29a51e98b3a162c61751af8e9e1d343938f92a3471d643ae8c28a3371c843a651898b3a167c2c58d4683f3076c0fc5163841a09128a5c7591b5d44b6079940680030b6400051178ad650da889c0372849444602c9384a1ef07448f550ef83a2452a86bc0ed240d1f5e04687d6a19303d4a0c50bf80c651922fec4c70bf920b60eb882c87870b7c1e150bd89924842840c0f3241941be078918891bf1aec46f5059820a4dd26ffc03f1bfd411e138905893ff018c4ff504583a6432250fc5e5143d40f601c9462a023134ca364fe381de4c62746c2ed28c10a2e16f828a91b3133c46c48d78996235a469c2e111a5233e03288ce8fc3178c3f04dfd842a0982541c4c3150528861758a20871f079c1c74a678bda47a252cc2ef228d19ee17c867a949f179ca2748b781d622da524c32f0751282635b93d292a7079c6fe49438b62537245cc1e72715210e35391a28fcf0bc489642b38d4612a415f82b2884742fc85e844b1d190ace4a18a0901710ac642182b30d6e296415884230112023c04686bb12a6089c15a88b90fcd))) (q (ReplayFast.packedGroup 6 0x66c0cb81932376566c903815b0a0a34ec6cf8d6d1b5e329c27a84630b564414809911906be158485282f92185347e4a5875d0eb219446814cf59902308c67a8329184304c48114c1f983e55ec610494b92961a5c38a87210eb253cc68f901b078a481cab981932376182c2d086810dba571417783a907b60c9c1b4930f18e652746e9530f8eb2572c987949d1af94c3e3ac949d17ee35445c6813107fa08847c34d1f8eba1d6468f494b8e1e1a5c3ae875929e6066c2f3901b1e521cfc6438d091852270c2f891b08d2f1d743ac87550ca21a5c6d881bf1a051a5e32894f31296575c0bf87590eaa4c3c3ab83c514920a0c6ea86971bd94c3ea79894b0eba1d640df8d1f9a3e33fc9878d0eabaf1d743ac901b1a3e33fc6878d03261f55ec67c494b865e56cc3ae875929e61944387819b0bce4c3c39f901b1e52049c4e18c871a0634242f8871f02ae527c2c58513129557562d585951a61574e2d285911a7d3fa618f8d17179a320c6838d132b46055c3638fe89387179c0cd89c30bb957462d58d3cab9f0f1452495c5053957362d28c32ab973184620957b186d572636285f12a35571e1fa8482ab8b039417a93890c1e1d3aae1c11f02bd570627d95bf80f23b3234bcd9108c61a5c6d88fb923111a5e34c86970c3a1b146f587270e9556f629194e6ab7754a489155b989c21202adbd18f069d06fe1978389069e0d448c7864d037e520aadad1b50b8d56ce09d95b1847a0d4aad7c149261d55a627c9568ab5b21c442d8922aa6f0ca4110953692cb066c2f38964ab5717c41d9919aab53014c0e555a78a2e17cc8d055a58d8a546aa90c1312a41259638485292a96006c4b255a3861a0c2c5a547158e2a066c3ab901b878a406aad0c4e108fd366e1d783ab05e6366a38ac7152b42565eacb8c6cab431c54ac9c7552b25567e36287488e2b1c54ac78dcf0eb23752ac7c7550ea6373238ac65129e6563c38a87590eae37b4a618d910a2a118cac1959d90e2216c906c13129511c563288da91b121c546f28cc108c60ca43ab958310e20dbc098920c93b32764438558f8eaa1d4c6f194f32b1e14543ab8d8708c6560c43887f7197e2ffc1948371067a08845cb475f8ebe207c2045481a902194aa8ad515271156563949572ab071714ac185caab1f1944a61496992d20cf2abdc51508c616741fe84f50a5e1244ab7c84710b9520639e930ea6d314542e3530f839603e405c51898a2a44a26cdd30f053a33ee00d802f083933d667a83fd19f5293e3018a4e9303103c329497da30615f24b9c5a10b4a35724b8c30b055d25a65ba822117c925960a4958c8e2b373c28a8da8821b024404b80cb01b2520206ec0dd231216b40868d9a81bb03744b2871481bb03746c949658b1e168c69f49278126009caa547e19fe63ab40b18f8c8e2b35742c68dbc8ca317acabd84110832194438a832f027e0d4468e8353071208d48c793690326249a38ad57b0826194428284110fc2120c20c87152b1e14642d889430e4a55bc9b48973130225f44b4896512e256042d584632231563e328957b0fc25672328d57b0bd61c3caca832f027e19441a9497392ea25cc9b447e18bd6146c3f0819b0bbe1384ab8558189f213ec615557b8bd655ecac7957b0e421c54acf94a303365602acfc5eb2af6558cacec7151852481e39083c52ae646ec274860f01aa481aacdc4812b331384271951aaaf717acaca832f027e0d442a7851b2af60e4aac0d5811851565638a95950eaa565e3ac8c74ab2b31b4ac9c75318d5560e0bf9582ab2318743638694aaf71c041e2957b2ae5563e197813f06a2153c68e83530712147428f899122715636a7b81df0755562e1d583ad012a3ff2ac1c5f129e15576049809507591c5638a94a18bd61c3ca5054db819603540fd53699ffa00c40cb954a8b37166c2d78d3ea64f034c3074ffd866a0cdc0184d1d81264da238ac5eb0e2a3ff428d94a30fc2066c30386090c06153c2ef932729e611fca77802f2a961c0cac087570d0214143ae8759190e33e46848cff1a3a10ac27a81572019405e1b7837d16493ff62f58ffd0a32558c2a787570e520f140db83ad012a56027fed0170be2557439083591ffa55bc8ad85eb0a9e04f409b80d909c213948b694db07f13ff6aae90170e4217c438a833b0a2255ec1e286812b0a16243ae87592516321c67c8d091ffa3472aaed0172aba55ecabfc3c50ead55762f5854f0eae0f140db901b875a0eac04a87032b01405e38a85eb2afe15242a7813729e6405c39085b12ae6406a80bd01729e21d5a68cd183090234642c354f1a9e255ca80bd0170e52557280bc5eb2afe153c09b819302b653cc38a87570eaa1d648d78dd51bda36446648dc70be6055c2319016aaff1c54380851f0a3255cca79901b82be14143ae87591a1e321c67c8d0919fe055c2f984f520355576ab98756a9ef072c07c81faa9ab535425e5159897a03f428647158bd61c5428d94a30fc2066c30386030a9e177c093846129e611fc017954b064e1c0cac08f07067e1fe43f9928b114e1ffcabf95890eae0eccac886810eb6268c68947158bd645642a7871506d23c1c1e283db036e46341d6833505d20a72783d4f72b111c56ac187150bd645642a4854f024e53cc2f8958b078a55746e78de51bce33046c4846306520cfc3fc87f3114e) (q (ReplayFast.packedGroup 6 0x1a5e09885a52935162e0df80210eb21d7468d40218d2e293c3b980210b1606fca3289c328ca27443ad8bff28ca347c4e88c29044e1d6c6d38a0b2b11274630d8bcd19fa30946808c831a16089c20183291dfa281c449858910be248a34bc0210e1a06fcac28696939726e4a2646978ee600842c5869713872ff468a8da51b0a31a465e8403044e54643fc889113ed1a5e34b87730b16186c4e1875b25de2ffa34bc77300421a5a4e1cbcd184a341c6808c83044e2742493d5290b8d00862c5928b2b121dcc61489270eb62ffc11395190ff22244a2680212bc2369c2008a3c80431dcc614858b124e1d6c5ff822714a21c34ac4928b0c361c844e5910525de27440108da6924f162c3b9928b179a2f2c52795e1140a249c4e14bcb8ee630a42c58bcd044e273c38695890e42272c9458d0713a2340401095f8940f1c8439b8369140d2746194861b0a261c7cafb47738b16562419787730eb62ffc4e891c7027e4414af38351147a055c2cc8b97063e0c1caf649d18b161dcc4e889c30eb64a2c6d385152bf628f24ead459289927462c5875b17fe0cbcac4819b149e463c88295e7172e0c7c0ab8223060e3efa3b9c32f0b162f343b98d01238e04fcaf38351063e57d23b9c58b0ee6270c94589278a2a57ec67b47738b16345c5e6832f2b12066c527918f1a0e579c5a595a3063e575a2c5c70d037e162c2f5873f0d86162c3ae87590e1a274494589d50e42186c64387732bc230a468483290e3e008468785f30a2e51da010c5eb0336146c01085df278a578a3b9d5f1238e05fc0cd8d091296343a3b3c7731115162e67f89270ece1d742c58c85184e56bc686458b99fe249c3b3858b0eba16846118c1f179655ecad78c7c98473204611836f19e933fe49387670b160cbc945875d0eb233fc9878d0e924f162caff47678eb21d74681458b8eb21d7468185a10b164a2c0df8f5a8b171d642f6875d0e1a321c945861b0e4227540cd8a4f1a12405c2c5871f0a26049ca4f885710c61d9c8d083270be256944935555867e55542ae55ff8e1a06fc2f395529b3b317465a8d491b3a089c1b795278262549aafecc4718661454afd55e18e1a17b439285190b62558c4a194db278a152c20695e11ffa4e4c2c085830c1645ca502cd01188e281465255fb88021694a8b52ef997e37346358dbb044e0ca428b871f25de5462afcc61b1906342c6838c250a2e1c7c11383292bef1d9c445948cabeb320c6838d1719ee568c0ab85992bd957ce8cd80a90c1d57c62f5832f027e5632af7c4e52a3549a604b9268abdb1cd47f34d9b86520dbc6cd4a37865204c451b54658e4a17ac28c85b12ac6152c02b841f026e0f9ca32934b0b0557ae41b8892abd316c49ee4a378b4228da328c32f071219440db8350abcf50540af802b066e552aa3bd2e1234150de2f59562a61f16849874927924e405c1d79477024e0a0c28894372bc9578639285ed0e1a1464ab18943027a5784a3b51ad82c63f9a80bd4f701c2077c8d6437b86f6405aaf2c61b0d2951dea3b954aabc711c47fe55578e1a17b439085192ac64f1420695570d0d57862068ffcabbf0ca41b795dd844e28327e7cfcf0501576e1ba8c0aa95f1004a574f5b9a3633e47ad8d0eabb31fd43cf55d78446055c7df55cf8c3a1c7436395cb84a61972054d1bb09d2466a010c5ed0bba249caa583af0756006c010802b05e6086c1e680e70a3602a22eec60708da1772adbc01b00560522921c1570e3e145c2f992432a5354a42ae55b389c2183a295c02f0a5556be194836f293956b638695858bd6554e361873ea95f56b49b454998bd6066ca4c53b988c6124263fc2272a0d2f2e6798bcb18fe25a62ce840102620dbc4b453af912620dc22f530f88c6100c49191b710ba05fc45393af075d3e1e1f6841e92cb1c84ac246978336179c4b28697279e177caa586070c120cdc23f94af29ed25a61138f869297145c2f9955324851c569b184448d2f006c01595ae8ca30cbc1c495b6837f06fc38a832f0ca2406c1e2819b03262924ae7820d036e0d4a328c757037f1a5ca7986510e42252c6d28d6b194a4c3c80d81bf2ae605fc0cd8c470be2367419484630b9221c41b787f712d14c3e34b894b0ca2462668089d98eb6369a4a5c7210d2e53cc4a5901b078a06fcab9817f033646ec2f884e913b230f46bd8c9d221704c41b783290a2a171c9dc833e93b346ec88585150b8e21c442d86810dba0bbc1ed836913b20ff42d28922a21732d462e8d4906de169488549d99ab22f5c5ab8c9118664624110832913b1443619485152935442e65a8c5d1a924296194813107fa408a526c4f70921252e34b8a4d1296270ca798d1f214a28f2882cd070eb636ea852d58918520ca41fe87212b0a3c1c2c4892310c21ff46cdc131067d29364a5869729e6194419795b322aa566c94589c31a3e141451e83fd08c629340bf85a5236d2936197918f1b3645bc325873522163aec22c910c939729343ad89ca9fd3013c0a44d1f9b0e1d6c67e49c39a161d6c6e6494b8ca2066c2f38f291296270a51eccf70eb6356a4e1c7210b6656124a5d4f30e1e179c39f89c30c121a5cac4928b03363ca41978f97075e058418f8747147a1a047f4875b1b762ffc5cb8ddf02ae0c1c1298fc88d2f1a5c38a875929e6194438787211296347c80d83c52ae6) (ReplayFast.packedGroup 6 0x1adcb2849ff89aa1b4246ec9ff11b959be17c8262acdb07a40b0566b82662572b34c5e31e514966078925900f5599e2618500848f01641235665a726161ab31d51f0a695986301965f89c211f2b2ec7090e061602b1ec13f27dd4c7e35c9304a4b70d5cb1e931f070d0e5e292858284130e5c104925b2481596e404839c92fb459c4be55f180b257c2b2cc6032899171e43a85c6acaf01a4ac5811b00613eb616b8faca53f076c0d047df8d820c7a146c0f5253d001e37180f50d220b84261808b000e206c36640078fbe1e54003828cacab15d42b8821a8f1f017c3c75653a3a20982981c673228140ce26583e3085d40c60eb93029f5f40c47d785592065594631286ae9be3178c6f8564f90b220caa00d23320425002a49c3b329255936078807aac9708944e556498c564eeab23c19b0e120eaa3a2c7030e02066c3a293ceac8b1aa423f564382ae04c47a456418a4226663018586923b266448e49e9852e29224ccc9e906ea26624f4c01513d158fe9dd82972a8d4eee35d93baa1930b6c86443c383a20f0a9c6c0b327193ee62f38fb88bbb17942ee52638d82498aa23c6a9288d4f6e35e93da9bff03b46ff4a1f8d72287a4bfc5e712fd4fe62f193f8a99f044c0af40db80c2036a80ec06120394d860e89360897309aca6744b789721cf425b563d86ae37e2909c65928de484c12c563b86360c64073563980ae464c0a256378e421d2417d919aac6b223432056338e4e1b6c3a55631826648cab17c057083958b61998350a39f473c8d39232ac571d2c17a8c27075a04840d1562988da17628dec515025a14c48de91ceac4f58843a5874d2c4b0f6cb11c2ef28b958861e483c701cd1f8628387e0ac3f0b441678319054558760539384ac371abc3f3867eac03580419056198122025c25e56178126025c2ef5615a7ea4d6c25a400181da0002abdc4192af5584e28d851f03514dd60689374ac23076c0d4560f80ae0522b06c52307f156d611e95b4855f0a14157560b80aa08fa793cf270d29582620984beac0f104428e854ea7971cac9e55605812602541d755f1812e57c2856c1ed07553c6e78d90ad1e3a0aac8304f1bac0a0a9c1568f1aac0b3c3c154905692ff06644bf560385d20a7ab00c2e905de1abaaffc2e9053557ee142839a9fc701047f155f9841a0a8260cc37506fa3062afbc32f06a1141e283816f02ca393aafac1e503514e8e01593a2abe30fa401855ed96ea094c6d155e785e60a8aaf1c691051957861fa847cabbf01a40f4811f292e0572aebcead218e09bc84845bf901623042df839cabab139421f41918322077409250d19d36433422590d0aba356842ef5519832a176a7cad5191f2956d689c9589026a0d42a4fc3e72b11411ea4f8e65208e410a2cdc5ad0b3509ee110827aab5b088491855a3823e1c2aacfc135006122fe19588beab130cc41998030aaf71044abd558781c610faaa9c56f0aca1c2aa26c5212899527eaa9949eab0b0be412f557d8b4e16b4699557b827e555a4b9c9732ba236a2aabc9a506a60cc4018555384ea099c73c5529827e0d5225dc0b309755466a8c8ffea23f13dc88f551982c63adaa57c5a12ba9527e83f90471d21526e2f381950bbd51de08b81190e15516635d873ea71b17b49c6544d8bce1762987c32b065231da977c11d0b0549a639a90dea2530814877507789ea44a24bfc5290bb5008e31286bb052e1abc011819b0bce25fc3a383ac8047189435d82970d5e1acc27194f308fa008c04b9077014e04141665207988213d461b518f89f655b4692512987fa1674887510b8e5a1d5a83bc6d701ce0f3483b51058e1e530283bc1930759350e6a190769a2f009468b4d438b4a16446a150779b2e166469c5073aa160cf2801d0071c8e113c80150178b064d2c2be4fd98e5a1a327dcc19b0bbd3d6e82b90730d2241da77ec3e70881367630d86929b0b138c9344d1f88c60ffc75d4d1982ae3fca68bc01702923472531c13114c5196e363865a9a2b30241138c7493ab27544914d0d907621322c5c5170b1533fe1e68193075533d63899552929f10044a74c8587fe253a614c7351fd5309e1e5957d0751308e2f5854a983f3ee489449cb93960cf25e6d5b91a312f2e1c883da952f0df45cc4a518e561c2c527c62d152d28f6206854e940b00bc12149438be2567a493c30b050106fe91e84fe804300840df868c911f182c3a4465181ea1b8c16d921a8b171c7c4934021837e00842c589430042162c0df86510e4a223c80d9573149e05fc2f88a0519723684632910b1b9128163ac8dab198631bcad78dd0911f00840df8a05111d250e2f5894292d34084299488f8042162c328872512d2223c5fe8da518d232f4ac3901b2ae6293c1138d9d0a2a0ca419e817f0be2282eada87f2911f00844b4858b0ca2186c5278a0b0e4a406cab9817f0be257f451e85150b8e21c44478fd9044e295c5eb4a3d97ca577c6524a0b9b3a2fd2493c157124d25a601081bf12d228162f5858b128716c44a193dd203604dc04995572b5927460f880e69387100c2008d2c92d3008480d858b0e4a55cc2f8817f149e19443ac89c312d22744ace936893a336bc5f495df194d25a66cf8cb717ee25a46a849c3989e318461b85a1295d1dce194836f2a41162e010901b0336481a010c1bf0042162c688875b1bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x49b4219800d1dd217dc9358eee87eb13841fa574587c20214772431d81a60bcc18e550f811a543aba1d40f1dad5d06133826f1db2380496ad73f25aa3baab9fd7392e7b489c700573b8cb2134c41587c908620044021573981ea0b94137958d889e27aa9bdc49b1dc94ca616b806324461e4c90d81ff040a21fc1528edd0d9650348ce868f0742552a935c4c5265222bc41c882b109610c414683dd00220f7c243926b1dc94ca616d86e3098a1b3a935c4e1012e0b6c37184c52d3256842ea868f1dae44440e881cf1db23b8c76a926b1db6196413386cb2652095a935c069039a0b6c37180f5098a0bdc073818d01fe3b84700827926f659e476e400d801a0b6c37180f5098a01943ca926b10aa206c28186cd090e0f8c77483dd0d1e56843098eee831b0734948802d0216047408d973902c23b5c76f855303a607447778ee3231615a41ea8f9f1dce3bb43a380d101a603fca1c844d1de20f3c70086e30c060e540fb81ab2b1a17b423e8ee9206620a4417882b0f5221fc427818d0d9a118c85e5739a7263b5c0e88ee3020a3e7a77bc6e31ded5cde17384c9087a10fc2a985770ada19547778eed03b21b3c2fe887d11615cd632c83df09a610d29ecd3d922f152463349490ae671afc92f56f5adea3afc227910eadeb111c2258ecc92e725ccabec5af2af9510602a8144a43b1464b7a51d18ad6158c38545758ae215d48e84ef781ea4872779d4411c452eb65d682ab054e3bda5d6cef305523efa548c57b0e152a365d68a9102622a325d6c12b025a2eb2a8cc5e72a31599ea248f9a9f4b599c7d2848d1dd5599e24784891dd14bd601d80f325ea599ab98c01d087d5cbe24496670d22213441d84668297015c0a556678912599ab96d23d0a0151ee132947b059d5cae1d781e507512b3eb8a870a954b2b3c0988aa4ae5304840d04a158c3a2852b93c5192a815c9609f85eb1a39163e289858f0a615c8635e9720ae4714540968530937b0a1404b8091012a024c04f8f191e12118c0c289bcae4317a42099618ae3f0caca4e571d802e009c122571b85560aa47ab53318d8244ca964c097012a4cc286bc03521ad40760488095059a024400b8095004e1afc12282c89c17036406a94a30b62183a704d5ad25920aba467c14f06c90a2670482891c0a0a9c705428985520aac731428781ae035428583ce813b1514210409b839e04441f184cb0ab2170441688cf28e220a43d4883b208a062c23282870512026c04e901ca7db025404993eca527233c94990449c13382473082ad1d115c6629085e0ae2f1e841a05715805e00b419c47d98bd2104c3ec93daaa9f1c9caa75713805a149c9d096850bb15c4604a80972645484635f84192421237e14b88df2e1f0b3cb86c0fb016d5c2e314823327b5267e387899eae13180c9734299a2de57dc02a8298ae0f1c3c386868c985f316427d8c2eae0b2c6c632822317615c0ea848bf904422e428f9d1f317015c06378833ca4430894910489f8ee2227ab7fcd3b0ea634f240fc827103d5bf607790330916440ab7dc1ad014536a657481331b515be63ac8d5cadef056c015825ea19303d486456f5a6fa161ab79c32b050a0e7ab78c6bb0c561aba14cc2970532090ab77c5e9263d572e38e95caaddb0e24b1256eba46a09eab74c1e103b653c2b12c3c50152466cb1291ba90870e9c45c8842adcf0ca438e825306da559432e96e5912e1fcab71c62b2dc31b4c35756df8cc619ac38592ef202d4d9e3889366adbb08941b696db86522832b6cd6cb0cfd5b5e17b91d723ee08541a756d58ace45a21fac3f50ba21212b69c3c507b537be6f785d8ada30ecc1cd56cf84360a7234ec6c50d394c2e00d930aad9b013c018813701795b2e17b90c2ad930cc41a756c781fe07d2b62c455219d5b0e2f484130a91588e2749622ad831b4ca8d56bf8e5218343a656bd89d213849ca50ad83ce42b2b5dc5212bc15ae6129832d06c55ade38792ab09661afca3c550580be01840328e48845303c416a820300720a9c13a83112a0a08a29e6c73d05992f7e1f08467279a10225e3c48d05562f7a5d5cbc71756089457a47678a324f742a48057230118e628a861b080618e42318766ad6b015c2a456b380ae050a1c7c6bb052e0eb41d4870702420e3c35956b18bd6153ab57c35705c609624f5c4d313d55ab6075807aad571b74274874cad530bd415156a789b2110ab52d6210e9930562f48550977b1d4c5cd4ba9975230541108bbc975308941118ba88f0f1f043c35053a0a6039ab51c34d11895a869d18142ad3f00a420f569da8ee050ab4dd16b27351c5e088818a8b2f086c14d437f8b2e1c5c1bf872f239a5592b4cc4e123895a5e109929cad2b16f40d1569385520b54188569184364672b47c6670e1548e691c873ead1b107c0168142ad171c6438b8c8cad13033c07185089e87113c7a1568783425a0600c9680873b0cb41ce568583ce0682b41c1eb02c12c165b5809f1609091e02c80310822091a8edc08d01163c22864c2db23b64322902c203054e481246ec2dd11b95a06016841eacff00bc016833907d9194626482ad0ca159f604682d5054e4772b3dc8250f112b8e5588a8104a62b8ab3cc21305e247da9b2d65304c6047c9b254f783ba53dab3bc0ff03f559d626f83ef088959ce0068011244559c628c8580aca3) (q (ReplayFast.packedGroup 6 0x3b5c0e887651db6018c04580c10ea21f6c064921510fa20ac8c585532f323b9c32c9735202210d477280112446013403c8e00af33154c08d8ed703a200b42bb856d1dde3bb42fe935b1dd5462e0f581608fb7047408d84d509a6133c7778ee71dd2462cb3a475183d61d4439581608ea33bc408d8ed703a20ecc3b28edb00c6022c08f811d0182042c016802b1bea1c2c315867d1dba08141cc87db051e1a447749799019247d40c785bd22ce1d42bccc11d023600b426a84c909a63bbc7758ee723164c4a3edc08b0182042c3ed921723ea1e340c784d3099e16f477391831dd119f61d582a28cef19dc33e870aaeb711ac1ca975aad1f37d40f581610e565a3a060c0c105a61d9601591f68183007c0128edb05c60b5c7718edf01823a3215bcdf52921030e3a38eee81833b6c1728ef109c63ba42738ee707c613a477782dd1dba0b5c76f82e31dc6030c06082d3021600ac36a829d05460adc1ca83a51db23b5c10090450f561d9401c977aaf2f1d0c353870aaf271d2437f86acae9f546c1c9457589c61a94a354217818a063210ad74f1bea15d47778215042e47447768213005e006c21f8ef11dba034c26f8ee90d6a1a44bb3861108b23562ba7c02f088142de17285590cb242da8f2c4c905ce485285fc063040a0234a24827106ae47948ef8ed70f9242fcbac8eef03aa3b5408d974eaf233b8c0ea818d1da94b3e17492ceac9b09bcb26577d8ad25a0a94ed29d03b24cdc771529d89a60b8404697912efa196494e577d811a0b84269806528921e54418844f03d65df2bc8c06528921e54418844f03d61954bbed77d08663b54bc6c55302c15e0626284e121de3ba4936882f10fe59e476e82e12bc71a4436855139dba07fc986c2e12bc543be32a90ef253b3f4476d50ef9462380432a84c5289201940f586591de213a417786dd0e8e1a3c7718a59250a039c76e8093040a43bc76b4a5980d23b540b48a591dc11e2e8f18f5083d75e043c5978b1dd65e3477380e308aa3b948a0866b03d63bc23c5d78b1dd61e2c26381e11ddd1e2ebc58eeb28924c3494e8edb039a28c40ee81db03be380476a8ed71dc6022c171878b02d209bc77081eb1dbe2964778544981e65dea986c655261a3804bc68ee701c6033ca98843ea61b1954bc68ee72f163bac94e8edb00c607340719791087e4fd41ee83e71dd23b9404794490076544c90a878f104609c42048ee10c6e4c32bc8d29d1db60b8cbc8578daf265e32bcac03b1dc94cbe223932eaf275e2c77584c5253a3b6c51881db03c2077c7008ed71dde3b8c079855911a95e3e268978f1dcd5e06bc08e00af23077c771578f89aa13347788ee907de294abc6c1dd1da95e2e07180cf0a194b3e15b92ceaf13086c151578781e25dee5188e00a53b5e0494e532b8ce6097a94ed29d1de207ac700529da53a082c1098edd042a5dec0ed81df1dae0ec4771839926565e1676e8ed91dbe0b241538af4aef7033c07091f70036082c8a48e0103d65dec778578383ce1d32bc0c0cf01054a76070929caef73b6413a932b1dbd5dbe8fb8edaaa270774a2241eb83d6017c07081dd03b607840ef8ed51dae3bbc77181692ede3b8476d977b2a260b9c04581cd01c61e5446a881b0aa615643678ee70caa110a0f5c4d52efe3bbc0f59444aeff134c26a84cf1dce3bbcb6a8ee8aedf05a4770806101c25dbca89c0f101e63b7ca898eeaaefb1564219576f83be3b8c17381e11dde13540ed8ed701160734070879510365decbb786ceaef7038c06780e1228e3b7c37197798a1a3baa995c0e3019e038433693430dba09949955777acf2023476e5775856e0c82bb9c0f30f1d5dc62738444aedf1954131522b820a48aabb6c4c307c2119abb5d363087d251e32a89471dd60bc476e82eb1dbe0be4778806105a6039406894752eb221fc41586d10d223ba43398ee7086a0f7c9bdd37b0a11251e1788edd011a0bac76f82f91de2018416980f509921b8c4a357378732063aa65cef10dc6132407a865505a603942a997371daa01840ea917b1db60bc476e947510fe1b3a8bdc1d500c20d7c004921523fe1f24007825a8013002400594ca915f1b8c07a82d305ee0bcc76d8edd2e7e5d0476c91fb22f622bab9bc4392e6d48260468205120252c476c826f24123802bb4c2d305d60bb476d8ee3040a0d7c85bc25b0f3642da9e3c6e3278d5d9e8a48e00ab470474ad1576584060b741358256aec7056c76a57618aa61564ba4575f83ae074c76a93931dad5d762bb8eeeaeb71a3c1515759811a0b7c90a5757a8725d5626284c309923b9c7748ef12ea719acb3a542187da5082ba7c17524a23bb2b7bc7471de15a5e16982d505ae0b6c76e8edb2d2e3bc2a33d26b00ca3b7c07a8275007201ec3ba88272dee3b6c16b97391de213a42718eef1dd2519c81981d703a6154c76a94151dad5bde9358edf01ea09d401c807b0efa21543bd87f10eea209cba786552ea23bc427484e31dde3ba481985592dee3b52ba8cedf04ea03d416d86e304ca0c4c1538edcae9f130407a926d1dd2138c77886e3001b0034281574d81fe50e4700926b04ea00e4ba3574b820a4ce2ba4c15d1da95d1e079807aa4d7113c2238e01009a3b92457c2a704ce0c4a41cd73f1db6082c07a8839109622bc41584d3089e140c006865504c1003622784d3117a) (ReplayFast.packedGroup 6 0x13543e3835d01023b7c1758edb00c6046c76b82e91dba08141e1808b01821f6c3c6857b1dce010c9bb80751c0115ee1ae80e52581135608d8ed706ba020476f82ed1dc60ba476e839905d63b6c10283c301ca0304085802d242e1ea4147818f0d1e1a44222c5bd090a3ba2040c0811db6047408f802b2d1e0982040c35d01a20064222826f2e8238040408ee6888b5e1c2228eef09aa15ea2fdd7870cb2240496a8ed88af70f0c031811b1dae022c060921510561e4c8f181eb0af63b9c32c804300225e3421a457b86ba039408f811d005a37d48b94445805a111426484d31dd61b2c7734445af0e5dec1e1806302363b5c04580c1242a0d74072802d03d61114773973b08a24bfc77644458aee10f21e1c35d01ca034408d8ed7023e0474060802d003e009405f81d303a23bbc771916114623a3417b8ef11c023b7c76d826f07863b9c4f584512efa3bb21e1cdf508890d7608d8ed7023e04740168df5078619f4773835d03a63bbc222c57708890d76012801f03d60f0c07394390bf63bc49158edf0dc613242bd80e906ba3b8c3b28edb02363b5c04586a726511b2e2bb93128d4f19f477383c3005a195421f467d8bf63bc42bd8025003e07ac1e180e70eca3b6c06080e9146250e493589eb1c0111168b884448bf715ec012801f03d60f0c07380e906ba3b8c3b28edb00c6046c76b808b023e0474060810b005a00ac6fa87430e8e1c2c77781d30bf63ba426685c101921e548fa887d108241142ff83950aa619f41518edd2a1e195436e467d8d1e18ac235977107c63b9a2bdc3c3023e04740168df50af645cc773457b804a007c1e1835d1dc61d9476d857b1de25d047468ede8af700b408d811d023e0f0c012801f03d6039c6fa87651db6524454880e906ba3b8c0318ed7011603043a1870b0e8e3bbc0e98795108215ec77485fb8d4a5e722bdc3e30b8211ac34786dc87870d7477187651db6018c08d8ed701160474060802501a61304353857b078619f477386cb1de248bc27484e30bf63baa365d7411dbe4ddc70082711dc20ebc9a2467d87861d9476d86a70af63b7410284c101a60d74771806302363b5c04580c10216139426f84e71dde3ba477881d30b821a443ca87ad10820e5446c97451c0209c41378ee1268a3b7a1e1c7651db61a9c2bd8edd02363b5c08f867d1dce139426f84e71dde17847748ef103a6170434883c3171519f63658eeb0eca3b6c353857b1dba1304031811b1dae022c060867d1de213a427185fb9dde3ba40e985c1019221f42fd467d840a130408d8ed70182006402186590f9e543c41881d30cfa3bbc1f184e11dd11b2e353857b1dba1304069835d1dc61d9476d811b1dae030401284d9245e136c7738ef11dde19640e9950e8d4f0d7477181eb28923bac5188e0101e23b7c1eb921e8af713043b28edb02363b5c060857b03a63bbc27484e509b628c47788ee71dd6380432c926b1efe09c40c6c18d1dc115ee26080d306ba3b8c3b28edb00c6046c76b808b018200640648793242a1e548fa91e3105621041b08ef10af6137c26b8ee71dd6196433e801100865d0499c8ede8cfb034c45e97668af7046c76b808b018213043b28edb00c603248fa879510820d8477892151056034c085801900563ba41e182a3072a411477784e509b63b9c775865924da5d9a1e1cee91de2130404580c100c61e54420921510561e4c43f868f14120f0c2e08eef09ca136c7738eeb0cb20f8c365843109ee119a1e1c4c1005a0064235846907c2121c20f8ee486c31304085802b09ce13a42718ee71dde3ba42e0904507c65d6a1aec7651db6018c08d8ed701160474060810b00560ecc0e88751107e22c48fa835d0982139c27484e30f2a3b9c7778ee91082170482283e307325e64235435d8ea2047c08e8df5292222c48fa8751107e046c76b81d107661d9476d811f023a042c016802b152215ec1ae8ee926e219f48b38edd0b7a5cda1aec02d0ea215ec41f811b1dae07443b28edb00c6047408f8a911162205c8fa83b3021600ac6fa86a70cfa3b743a0839921ee0f0c385818f06c20d7430b85c3115a1ed40da46a780c637d434787410e161a9c894457b8ea220fc08d8ed7011603040e887651db6018c016811d023e2a443ca8841116247d41d9810b005637d4777979f1dd2170482283991dba19f4353868f0e1611ac1f18ee70af65dc2bcfced726e25e76242847f0bca176a9b8c0630d1e1aa4894d1291db92a466fa93711dde13442668ee71dd215d6bb8857515214dc66fa89ff1dce5e742658ee893ff15dcbb848b18ea220fc08d8ed703a21d9476d80630116047c08e80c1005a37d406489ff1dde22c426284c31dce3ba42bb93712ce922c6016811d023e1d4408d8ed703a2022c06087651db6018c41f80c9004a007c0f584c101ce27fc77787cb076600ac6fa8eeb2552040c76f8e0104de22c477384cb1dd25e7432a91fb1dba1aa433e579d8dba5e6e35290118e821c2a458cdf5116127fe6fa84d11dce22c69b8937c907f007c01281eb01d2512407384dd1dd51d4608d8ed703a20ecc3b28edb023a0304085801f004a00ac0f58ef10ea203a4a2480e71dd6136426d84d71dce3bbc77486590b824044458883f13fe235cbccc68f0cfa3b72808d4491dd6136c77784d71dd217048fa818b035645da3a8cef10236))) (q (ReplayFast.packedGroup 6 0x1d476a85fb1de23b7c0c483c31db60d7c77187471dde1564bc381cf0182022c030818f0f2a220401685ff0b7a170477486a90909063e03a8ed507863b6c0c4835f1dc617ec778831d1dce134406141899dbe020418e8ee7003e00940f5818f1dbe062477197870bf63bc403a8ed5039e022c18e8ee70182042c8ff85590185062604097870bf63bc41e18edb00ea3b540e7808b063a3b9c03080c1005607ac33c878d11aa15e40c487a91076154c2ac8edd072a3bbc1b082a30d1e1aa477483e30b2611aa33cc31d1dce007c01281eb031f1304262943901cd0206bc385fb1de20f0c76d80751daa073c18e8ee70182042c01680e505f60bd47718edd06be0e640408579031e132c2de8ee90dae12122fdc3c31db601d476a81cf01160c7477380c10cb2134c35386cb1dbe5e1c2fd86791c020d7c33d8ee28d971a9c072831d1dce0f0c76d865900ea3b540e7810b03d60ba41768edd1dc60814bb4839906be42dc2a988d31dde1f1c3d48593031d1a9e18e8ee707863b6c32c80751daa042c00f802503d61a9c07494492f0e19d40738eeb1dbe0d7c1ad84db09ae3b8c7708eef1dd20f4c97d92928d4f0c7477384d307863b6c32c80751daa073c045806101821e4c3ca91e3106219e43538edf2e82010c008815708691a9e03a8ed507863b6c33c835b1dc20d7c771831d1dce134c0e780c1011601843ca88310f2621fc3c687a90cb2042c01681eb07a60f3c1ca86d1031e1a3c2de8ecf1c020c8c9ab80d31dd6121433ed26d1dd119e618e8ee709a601d476a81cf0182022c030879510621e4c8f183c31db619648fe825b2e8200441008edf08623b6403c86778096380233ac31d1dce01d476a810b003e00940f580e92892039c77584db09ae3bbc4168ee887870f0c26ac02b04c10f0e01591f90caa3b8c33686670785062603a8ed50116073c08580c100c21e4c40c878d0f520ef426a81888af301d476a808b039e042c06080610f2620643c687a926764b6426ac1ab07a207da1e1c31d1dce3bc426980751daa073c04580610182042c016802b05163b7cbc391f72cf21e343c980e51dba1ea443f8399031e16f47d984852bc63ba218ec3c300ea3b540a980751daa0f0c33b8edb06b63b841af8ee3258a38042bc84d50caa0184060802d0032007c01281eb1bea19ec33a8edf11860f4c77583cf28921c9c7fe831d04d63b64332866b0e163bc40918ed701161e4c43f86d10d1e3ad218ec02d004a007c00c80751daa0f0c1af8ee30182135432a8579258a380433d81eb06b63b8433a8edf07a60f3c7fe88c31dd65124a878edd281e3b5c092808b0a4a488c1008ed9063a10f233ac0751daa0f0c1ad8ee106be3b8c1ea84d50cfa19d433c84e7018215e432a92c51c0201d476a83c306be3b8c33d802d0032007c012802b03d637d41e793d3087919f606097870af2135432a92c51c0209bca878edd00ea3b541e1835f1dc619ec77886a7265219f404583d12e851a9e26a866f0cca3bc40168019003e00940158df50dc63bac989852527a65a4415186bb0e7e141424e93948cfb5e1c99483150016540c3f7467b85da0bcc76f8edd2f0e09bca8746778ce613522bcc0190af215ee8aa8e008af3130426a83c300ea3b540168019003e009401581eb1bea51140b4977f1dc23bc433d86790cea3b6c1af8ee305f60f5407383cf27a65d5a2bacee328523b722aac0751daa007c01281eb266a0424771928106be3b6a26ac02d087e0f0c03a8ed500560394069825f1db60d7c1ad8ee31f3e3b821e1c3c309ca3bbc03a8ed50982075c26c8eeb2892042c06084df1dd2023c8ff85551dda154c0698019229238040b4923f1dc10f0e1e18eeb287214321e1c02d087a13547778a310786380226ad449005a10fc32a843d0a4a154c03a8ed50182042c6fa81d7098e47fc04580091dae3b6c0908676885310a403d44cd84de5934214c00304a90f0e03a83b18ace51121aec79b1ea10ade08280e685170bac3b240818f5e206492987ab0f9208141af828b04aa0c1c96c40758182042c0168df50236047408f8ed701160d741e180751de20bbc17d82f505f23b7c7718edd1db65e1c1cc806301020adc77389ff1dde15d47749045099a47b215bc1eb02c20d7403a8ef105f23b6c17a8edd040a030400c80d105de3b7c222806302363b5c17d8ee307325e1c08e83b10786022c08f810b005637d4bc282b7031e1ebc8fa925301920a2c26882a51dde090c2bc931c856f00641ae80d100ea3bc417c8edb05de3b7c22282f51dba0adc10280c104ae452470080632f0e0f0c08d8ed7011616f426a87770f1a132c26284291dd23bacb26913d2f2913562de835d00ea3bc417782fb023a046c17a83b11dae3b8c76e83990032034476f82f91db61114bc282050182452470080e5005a00ac90b882105160a3c152868f0486121431b864f1dd23b941f18463089600ec204444584de5d9a15bc35d00ea3bc417c8edb00c6046c76b82fb1dc60bd476e8399040a0bbc76f97870786039404580c1021600b43e387c9242e1ea490a828f031e132c3478444810301d4778811f023a0ada03ac3c306ba046c76b808b023e04740608df501023b7c17682e905d63b8c76e8edb09aa1f1c03a86551ea20d5c770857b22e23b9a2bdcedb00c607ac269878d28923bac1ec921e80eb) (q (ReplayFast.packedGroup 6 0x10fa18ec6551fa10adebae8ed485170a9c189425b801207ac0ad424f898a111c97442159dce3b6c10a824f1db1085616b80652892130400481eb2e7e3bc427184e91dd23bbc04783e324d6085212cc1d72ec5093e17f80e503d628c4a338e00849b3bc42718ee909d23bbc93583e3011e0194a2484c1001207ac1098edd05aa0856baf921510565d8421741f383e6139c0fcc215265507ce08281eb1df5063e00488bb288903063128652817f041c03a408187ce294a03ac4dd0a19007e00481eb265900460d48ed6801337d4016831d1dce020476b81210246002426084d309a2132c7788eef1dd21754bcd84848013007c01281eb00123bbc05f81f91de213a40739439063a3b9c93581f91de20024777824d1462380403a8ed50182018400880bf03e60d8498381d5031d09360fc8ef1056e3b6c0048eef003e009451896231c0209bc76f41f9817e002477781f91dbe004403a8ed5056e3b6c0f980c1063a3b9c32c917b2e963b8a0fcc31d1dce0adc76d80091dde02fc00f802514624a9c70097391dd502fe00882b71db60c7477380751daa03040fc80bf049a3bc432c917b1dc60bb41798edf1dba5d0445791fb1dd61f3c418946f2e6a3ba489e8ee4817f039400882b71db60024777831d1dce01d476a810b017e5124bc38eeb1dbe155417782e902b23bc476e879d0cb21e2a126c011056e3b6c03a8ed50182042c17d82f51dc63b740ea835f253107e600882b71db6002477780811dae01d476a80c102161754774808f03f2093477882fb1dc6075493b424d83f2020476b80091dde175477485bd00220adc76d831d1dce01d476a80c10cb245eca388ee30d220bcc76e41f981ca00440048eef00ea3b5408580bf28925e1c7758edf0aaa0bbc17481591de23b743cb883b0515004615b8edb00123bbc18e8ee703d6154c00894492f0e07cc7758edf01ca155417782e90c1e3bc476e86591ea224d41454011863a3b9c03a8ed50aa60adc76d80091dde020476b801f004a00440ea8ee314621d1c7008ef103f24a9c77597391dbe51741eb928c83f30344072915b078e06640fc4011856e3b6c18e8ee700223b8c12682ed05e60bec76f8edd1de2023410286592e8252c2126c24d06c20d74778424d80ea3b5415b8edb049e0d6c77080111dc60c7477380091dde020476b8061018207ac3c6921704b210a4126825b1dbe0f4ca0783cf1dba0e5492082a5063d096e480826f04b510a615b8edb01023b5c03a8ed500c20304015950f24463b7410083a5281a503c76c9455054a0f448ee8ede84b31964b7b424f80223b8c0048eef088a5bda008c31d1dce01d476a82b71db60184060835f04b211147788361242a1e343bc87c9002210ac216824f1bf210a412dd73d1db1093e15b8edb00ea3b54030810b0032093c3b180710af5004603a8ed50182018490a87c910560adc76d831d1dce47f412d8011040210c476c80792e79111612c82b71db6002477780811dae0c7477380751daa0184060801f0cb20d7490a91fd10561f24ba0825b1dbe004410092b108623b64775844f0ced0d7618e8ee7056e3b6c32c86c500123bbc0408ed7005a02340478a451dba3ba427085d5090a1aaca274259856e3b6c0048eef01023b5c18e8ee7005a039412c808d011e3b7477482f50baa121477886ab0cb2513c522425986ba3b7c06882b71db601d476a80610182006490a87c904b23bc417a8edd088a477a12cc31d1dce030432c974104b10d7615b8edb063a3b9c03a8ed500c2030417782e91de23b7432c808d23c23d4215bc0091dde01d476a8061018207ac3b280e505e20bdc17582f91dba3b8c76f8ef1011a0754bc3879510820a2c15b85530c1d0ade26a80751daa1d941758edf2f0e0bdc77181d5128d0a2e0408ed7063a3b9c2de85d511ae3ba20f9c01f004a07ac074944901ce136c77540098056002476d91f91dc6002476d828b1dbe5e1c03a8ed503ae0c747738559005609844a391f6801301d476a800906be11ac7714009856e3b7c18e8ee703e63bc432c835d00ea3b540eb85590182042c33a800923fd11ae15b8edf03e617c403a8ed506b63b841e9974e86bb0c7477380751daa042c17482ed1dba3b8c1af835d206107ce15b8edf00ea3b540eb831d1dce15640408ed70182042c0f582ef107e0d848ff835f1dc60f5c08283cf032e07ca1b0c0811dae00b4015808d011e3b741b08ee8856f006415b857a87871aa4b5441898cb25d040c442b7af0e01d476a81d7063a3b9c2ac80811dae0304016802b04de062432c8ef1056e02340478edd1dd20bd41b0c4e30d520a8c0cf8484856f01d476a80c103ae05a4770831d1dce156408591ff288a0d7c77183d5262906269d49673086902060c48080831f1d1c77141898bf63bc400f802503d60bbc41f82b70bf63bc403a8ed5039e022c18e8ee700c2030426084e309d213743ca8ee91dde3bac4188188810317ec77880751daa073c045831d1dce01840608edf2f0e063c3ca88310102138c27484dd1dd23bbc775818987c61564935842e81033b7cbc380751daa073c060808b00c2063c3ca88810f1a485c1e18edb03120d6c770835f1dc602042fd8ef10e8e3bbc1b08edd07863b6c102831d1dce01d476a8559039e030401681eb0bfe16f42e08ee9090a1a3c147839507aa0f3a1b0c31d1dce) (ReplayFast.packedGroup 6 0x9d4153820300f61dd43bd92290fe2506c92081f306220edc3648888849b0034072850c842f3f0c76c404380b2193c9889420801b01ac00f8a311c0207ac0068eeb24023ba410b8ee7008609d44558ed8842f0034775806b03d6136407380290ce64d6a021c00d1dd6010c0fcd14f1ddd010e0068eeb003e00240f580bf1de2096416d83e30996023cbc38a311c02017c00481eb242a20ac02197610869010e16d9787011e28c4700805f0f2a21049d387eb03d600ce16d921f07a20c543638505090e119a006c01f146238040218ee7098a07e432a866d1de20b6c371800d006609d476c88390d9d00cebc38a311c0213540198005007600e445e8ee51db220bc327820b0fe2090c1528312801b1b8c2628a311c02113cbc387750efa209c42a800c83f3010c773801f05fe28c470081eb28e63b6401c827509aa1dec3f8975104be093477d41f385aa0a2a021c67303f219cc0f584e71df5007e76f801f06463bac0218edb05d619cc0f9404386463bac76f801f00da07ac10b80430992130c7788ee905de025c0734043842e28c4700835d04e23b8476f801f00da07ac0218ef105de4a8c073817707a65572021cedf063a010c76e82dd06463baca248a311c02017c216808d242a1f247a88217003e01b400481eb088a3ba404b80e705da13ae771849b86be5d8a222cedf063a010c76e82dd06463baca248a311c02017c216808d0f2a206caf1442d80863b7416e8a311c020d741388ee11dbe031c9269790842f010c76e820505ba28c4700835d04e23b841918eeb28923b7c00f805f01ca130427284df09ce3bbc7748ef1085a085c0eb8ed4885b02343c9925324ca4c32021ca311c020d7413580431db10d761918eeb28923b7c00f806d063a07ac1ae8ee1085a4a1402184c109ca137c2738ed91dde3ba47788201011e529c17291e30936488a216c35d1dc20c8c77594491dbe007c036831d1462380402f81eb1dba023416e91fb0f92478c216844501ce130427287931dde126e10b90b11da9111676e809712521114774442d9dba0234a248a311c02017c17782ed1de23b8c264979123c90d761918eeb1dbe007c036831d146238040f5835d1db2010c76e91fb0f8e485c216849b1dd2025c07382ef05da3bc477184c9217d126e1ae8ed900863b7476f831d23f61f1c90b842d06463bac00f806d146238040f58461098642fc77182ed01ce24a4222c6650cd61ad47788691125510b610283231dd63b7c00f8a311c02039426084df09ce42fc7748ef11dc64c341eb92548087010c76f435d86463bac76f801f00da0c745188e0103d60d743ba91f12eca529c76e8ef109ce4a121aeca311c0200e400481eb2e8e11640b4835d1dd90c8e76f846b003f007c28683228783126c2844323803e3b9c18e81eb1dd60c8c77483c11dba025494292811db611140348ed514623804275908105c610b2275c1d508590f06773831d1462380477583231dd249b441791e3098a0f042bc8edb05ba47ec275908104e2063476a4579803e07ac03582eb20a50f061918ee91dce3bac1e092191db50f0618e8a311c0249b441791e31052485c262820505ba47ec840827125463b847789791261a0bb492a43239dce3bac2628a311c02113ca24801f063a017c00481eb012e4a0476d83c1088a3b7416e8f7f04e20c8c9518ee105da3bc477197912eb220ac3e4843311a6154c2aac35f2e910f0600f81eb012e4a0476d8ee7146238041e08ef105de296407344eb898a28c4700844f2892017c16e8f7f04e23b841e98ee32f220d7cbac87c91ea10f065188e0105ca155413883d91dc1010e1749774803f3b9c072804306460c7400f8edb07a2039406f80d9146238040f583d907ae3b84771827105c60d5cb5787cb0f9e205c41884eb1de2155477592a91dde07641e0455594623804a24958c89d728c470080bf09c619f4775401fa4f61cf4a3d866d1de249ec152831d1462380400f8eeb2f02299200fc4c101ca037c06c81eb2552135c777801f1dd1010e0728043064203945188e0109d60b0c76c8277228e3b82275cdf50e7d010e18e8ee7146238046fa85551dd6010c9a184e31dd249b4418877d09aa00e49a08ed8808713047738a311c020c742aa8eeb2892113c3b089dd1bea3bc40218edb09d63ba42708eef253a48e476e44eb89823b9c18e8a311c021554775844f289227743b08ef100863b6c230978109d5155618e84c101ca037c06c8a311c0207ac05f92a909ae3bc41908eef1dd2155401d80391dca3b6432782c3260a1a322aac2a5003e3b6c2aa8ed9259e3b7434888b48aab529c3dd8554803f0f8c00f84351052485c12e96792a25007e2ac801e8aab0a94a5382010f8e08ac90b86370d1a4c3498282b91db9007e00f8ed489ab113cba3442d87ae3b8a1aed2b71da90c7618e8edb06ba4a8c77886591dce10b4775846b89b21432216c35d085a11161748322885b0d749518ef1063a3b6c32c8ee70caa4fd47748a311c023b741b08ee52282039419143618d2213b4267803b08aa3e944ad8bde86bb19541ae934306420bb48dd868a86bb0c7476d831906c23bac32a868b06ba3b9c87783d7233510a6135820100725d1c11587c10ef50d7632a868b03d60d7427295a509ce3bc21aec06d06ba039a1b0c65503d602fc77886591dce1364461835d8052)))) (q (q (ReplayFast.packedGroup 6 0x104420c85472aad063e199813527cd063635f865283131aec14b86b2830f08dc0a0835282e703f405a416d8d8212ea061c34f06aa045c02781c9016e17a40a2401f8a0e05b40ba81728023131c0ec8888801f0beca2f4005898e03bc24585c103161ec48fa88410f0a119400280a2801b17046b7400b896e1b048c185e5097d002635c93948007002400181052d2e3b7a004c0090022131c777800b1dce096c5188e0107625d52005c003098a50e2004c25b1daa28c4700800902d23b841ea931528890026001801f14623804004827504de062476c820b1db5002600180e91462380402f825b1daa3b8c0ea8009242a1f243cc88890eea034c0c38ee500163b6c1af91fd099a0634008865500e6003c26a902d1dce154c97e400b84b63b5477181d51462380402f800301d200244448775030e3b9406888ab001a3b62004cee304b63b5400180d1019a0024046808f00163b7477480c31db20834af88ee50312061c3ba91f1031a22ac76d418d86be09520c4c00301a228c4700826f2edd061e0018a311c0200cca1c40c384b63b547718a311c0209d4bbb8edb06be2422006c00301a6003200fc1051dbd0046a1c8002801b5d349818ee6800700240f580031dce030c00684e51dde075c76a818702b9003606180111dd6000c773806d001a3b6c00f8a311c0207ac0c48ed503aa073c0eb8ee31dae3bbca14809322c23b7477886e303e64a6c8374189a316061e06180031dce28c470081871daa075c1d88eee830f061c77180031dce28c4700856d031d061e06180031dce07540ec82b68187004477580c300063b9c036801f001a3b6c16b8a311c0209bcbc3800903d6061c76e81891dca00ec22a80330f1e1dd4047800b23e23ba412a84df285213aa0c4c0031dce0f9c0c38edd012a004477580031dce01b400f81eb031210fca1480e7087a3b8c17a94ca8313004477580c300063b9c5188e01003e003476d826f2f0e139c26f8ef11dd21b8c0478189088219540fc93291dc506262a9801f001a3b6c16b97871462380402f80c300063b9c26f8ee9011e1e5440d888104de004477584e71de21b8c90d82a509ca3bbc07281871dba37d42fe86cd1dda1a3c2b1856b2d9d061e0088eeb0186000c773801f001a3b6c16b8a311c0209bcbc3805f011a543ca3a92150caa21fc3bc80331dca0f9c9fa937d1dd23bc434886e30d9900ce01d84552e8d004605f80031dce13640368a311c02007c0068edb04de07ac019818d28523b74008883d0f9207cc8ef401180063b9c26c80110caa10fc1ee81891dd23bc40f5806d00660634a148edd0d22030c9478466802306247748ef100063b9c26c81eb00da00cc0c694291dba1a440068edb040a030c00f82d714623804137800923f61f1c90b883b051e0e54284848708d216f40c3801080670624774808f00063b9c26c80c300da007c0068edb05ae28c4700826f2f0e07ac019950f03f215d2019c01f001a3b6c16b978703123ba40478a311c02017c061879510823bc49d387eb00063b9c26c826f03d6195421f83dd006507e6061801f001a3b6c16b8a311c0209bcbc3800903d6126c8fe418d9dc6076496b8eee8313000c77393f50caa062477180031dce45a4061801f2f0e003476d82d70aa645ec12d8ed48313000c77383ef09b2030c0368a311c02007c0068edb04de5e1c0f594291dba4c4c9fa8655078247ec9048ee523e200ec3ba964d08ae3bb42b696d51daa075c77740c39462380406194450982062477784c72ef10626bbf8ef100063b9c2b380c78cd6515a061c0031dce00240f5815d0aee5e3c7774003801207ac00180c70185000e00481eb2ec60624001818d1dc6003476d81eb06b6297c77041f3801207ac0a99762800706240018eeb1462380400f9787001a3b6c16b826f03e602fc7788f7f08963b940fc92131dd2135c1e041f9801207ac2a981552e91062600481eb0187030c996818883e719640f941898312132c2688ee903f23bba0c4c0031dd6007c0068edb05ae5e1c0c481f283f3000c77584db146238040fc844b26f507e60018eeb003e003476d82d714623804137978713d607ca061c0031dd6030c0f9c0bf1de1030e00f800d1db63b540018eeb05ae5e1c26981890ab207e2001c425003e003476d82d714623804137978703d65ce410a844f098a3bc40618edd012a0bd407380691daa07cc46d805f242a1e3c98387c90006055c12a41f383aa085c77140c3801a3b6c5188e01003e5ce47788425042a07cc77182fb0406085c76a935101263b5c0e980c2842f075c0614203801a3b6c102808d098a28c4700844f003e0b5c137978700be00240f59215260e1f242a9825502ae5d220f9c00d1db6081404684c514623804227801f05ae09bcbc3805f001207ac0f99215260e1f242a9855504a907ce2628a311c02113c00f800d1db60b5c137800903d6075476a818d04aa1f3c8f887752c9a00140ae855326bd06360ea8ed5003e003476d82d706ae0632006c01f2f0e28c4700800d05a60be417882f71de23b74771824d1dd6132437182031dce113c0f98ed91072085c32a86ce842f28c4700801f2f0e003416982f91de20bc476e82f71dc6093477582031dce113c0f9821684070934775800d05e23b7417c8ef101ca28c470093030ce63b949fa83611dd107ce046805f0072) (q (ReplayFast.packedGroup 6 0x4b728fec4e32c8947ee72c939926fd22a604a88a8a3f3022c94a51f183ca0e8cb944fad889e3eb24f5c0eb13d5417e6488cbb085632a282ad0551e1a0aa482f515da4961cba1d4c3c507513bee77d915ca3db2c0c3ac8b08a3c30dbca5f51df96061d5458551db89924f1a8e4d71b000546f63a596230e9946ae9138258a317463c8c58258a31f489c1aa518b86a20ccc9485161821214328a3c5530b3616546ae513d97ca1d645f45129844e280a521ca43250e40ca887d2350501441e20194f92571440e2cd8d470b5636f2349c517030a1a4a2c6c58d232e593c22d50ef8c3228e2872c6cf0cfd42feb61870527b540b61be902ca16f16848de5081a102573462350818b5616846164d039a021d6468150738eb632fa837c75b19d141163408c64a0631d6c635502d825648ccaec90218b565532802c2830da65bc27eac72907ce3b6421f4fbd87ce57527cfc6d327293dfe0ef96be9ea3005cb4f4eef81de3bba7a3c61d2b953cfe271847c9e7b06149104f2d88ae112471648d589862352714ce2902d63cfa77dd5d529d124aeb1891a71255171e0c285150b8d3bd611287968b8f171c1ce465980b2193c96f40f181e21962778c1d1039e3ffa777c48b098648b2776d0e523813baeb2d88569dd35ca48d581a09dcf0cac16b4ee39bce16846d84edf9dc63b7a772c2e305be41e2771cfdb0bb13b86810882c9dbf14843018f290e521d34a7381e52e513b7629086032e1259a43948df5271e161c52386d329dd3b6e38186fd0e125e2276cc60b28751d963b285de834f04840d34ed78eb236426bdc4fb09ee35ea46dc62b11b5003e083800e95531f2c5544ed58712536a767c7112e4d11c623897129d8703b4b494ebba7da5bb275cc1e103f50a36264828c98d30384634400183a20002521c4cb14853ad6244976c80eb042403a4e59898a4cba189c141062538063608906947b17a451e4df9806a5ab26fac5e32781137e0e184de834706dc0d14def8112476a6c9c3cb2c55036e22380da9adf01949b04c738e464a92634c3c72b890676304819c87e30f9c1f8854e8bab03e49ce42558baa0952617c0552391307e0a1814700ae4fe25efc05307d2129420f4bad8baa459a5c5c2f50d524eda126c24d2dea114422684491d7909361268b8b08ae114c7614b8ba20e116475c424d849a44224f7c9ef21d12da609e8137149d0bde17b826295a716c43e74aa9a6620082552c7090e0255cc2e9918c8ebf1864310875e9523055c80c4a5f98d21d646394a598e3a5ae24ffca3907fe4eba45cc8b90b052786901804d0aa1277619691be93871b049b349618c464f6a007c4dd001d256e3d2886a928f100c8ca948f10b909361269114926b146ca9e9308925704cc0d749298c7626e441649099202039c30496a49203181c9a346058c0a546246ec221044631ba46dc6d3272a1ad435d87e691b318ac31782a291af047419c48d3a95e574c69985991b25230e2f485488ea315143a8409d80ae02723a1c743175a3bd245ed3a31e0122d63119540916304140fd48afae2a4d8a456c3d52375227e2c18113202d21fe796970901024fe2420c25302ae0d9a41fc15709a120e61e286d3237520be02b854523260522416c32b0685209e8a892512335206ea928344902f16cc3f04205840a23723f7c64b0d0d1f861c4834f0e061cda060c6b70e12147428f9139018214fc1a9469388c6307c34947db97ae1d645ec47758eea1d323e7c51927ba152402b841f005a0f9c80b47cb8d7244ca3e4c3c50eea55ca3e3c6b701811f0613c8e8285e34e2435783b305e11eee30187b18a424f423d7c4250b051eb6113888d0fea5c0431d479d82622f9a3cdc9c31a760ffc6b64797865641ca3c9c66d2cdd1e2e36c87488eeb0f6cb11874a80db01b4a4f47658342069c0f385d88ec33af42458eba8d933c5c802467b8cf61b245b4475180ae52dc210474381322eb47de82ad1fa91d060778035220649b2374c38306ea31f2368c035007e010473446cfa6c610f2366c01b00560512365c2f726791b26374867b07fa2d62355c13b026a293a353c057264919f61a6942c8cf739643744679954a04b40958c4a817703e405d46778e4e1d3233ad2eb0e9919661cc92048c7b135426294e08bff015402881ca8bfb0a14ac845fb8232525a2bdc4d90afd15e6b5c889f2b9515d634a93530735155635d93048a0f37bca3f44eba78608e40c641a3822a076c0d144df81f2013c05b44d38e6a57da268c12b06de05e4aec895c899b4d8c22044bb844a278224dc23903d71cf40f593f106a511a638995890e1511168c7956d1af910d66178c52885b1acc16784e3246d0f0635c9296876f00bc14d82a105ea258216ec22505ba0d121d8c02b0032090a1b0c6bb052e0b3a1aed269221d0c8e1e280a8863b100cb254315ab120d4a189c7092b610bee20a85a885e30a0c1cd42dd937218f216bc22514190ade36082d0854f04b40988aa0851f0a3c096813115510a3e569812b189d0a2e04b84e128b5096e577812b18e9096612c8f471fe205bc726425984b238c40b48f8a84b305940b18eaa84ab079cad9401f8fc2007c12a8f3d02e2390a12ac16b02ce389a126d6f508aa3b1210bc62b0c4a1a0a10ac2dd2a1d080e19582272de60a1447e81ad068507e628c96c283e704cc872853483d7) (ReplayFast.packedGroup 6 0x1d2a2ffc0b3271a072c230955887ef18acb0d42a7a28a1bec34683f7054e17fc6af473b8bda4c7a2ffcd5119a61cec5ec85ff186e0cac098822706861fcc3fd89291012217c30b861b0c3225446b28d631a8a1ae436982f08bff00546698d510e762f6428a89fb0e420e248a88775192e16241d9832d1dd62b042f6931f0b6617fc6b2473b8e1a4cc456090b71ab50a9e55583f726a61cec50c82a718622f541958131044e0d0c3fc88910fca500c6a68b55283224e44b88d4f0c2e0a0c4c8c6b92dc10a9e3468aab26a61cec50c82a722a2162428a89911aaa3b863ac8c329aab04c41b78eec93232ed4605822702623b84a9c42a787ee1a3455593530e7628641b48241246e051c6a58d55030a1d646199509054e401440d8f4d1322355a91bc3690bda4c7c6aa8759200b30cc5ab96dd1ab13556605971f19212afe60594bf19191cee1fb868d0df62aac9a98a190e760e246aa8abf1a953bae0c2972327aa0e726aac0150a2a0e24390850b0eea0ecc8a885890bda4c7c2d98abd065a1d645eb8d590bff0a14a8b839b07f620342ff885b25492af63ac8c908bff0054a7285ed0eea0f241a883550e0e0cc419994230bfe00c40f881cb2c4212a476c960c95571bec346870d07ee4cc49a98aab157a1cec38693311a962afc6a5818506d21d646198b5719220894b6e8687263240146ac4d4b8eb22aea555c3f70d1a1bec9a9870d26622af439d8aab07122afe00a818522a21624390875913da32443ba832d2e460ecc7754aab802a0e24390870d266223bc3ba83c9155645442c486c10b661a1c53d96d706ea352c09386cd2406470442e8891157e087c1a7904726661c1cb1d804f2b321b6491b4abfa91a18ec55f86172d821b4c2b394dc9a9700543ba83c906a20d54384870706620ccc11b803102b610e495b8586957b352c55e90b71aa94d4e3ac8cd0a45348a4a4653519aca5b046b146fb8df633e49a3c75d1ab51bee3ac86faa45348a444a43f787ee4d1669687591a4d4d0600a81f12c4d0fde1fb93398e7635424a1c11d11750fde6a9894307ee18e48a2d1451a750fde1fb8d651ac31d646ac4d539abe28663ac8d548c73100c23186392b9226b24a1d3392dfe0fdc34187271ac228646a88d6508c6100c4a14a199aa60fdc6b0840319ee118c52589ad0dbe286267bc7531acd250e31c894313592646390870d2d8218ac4a981e728461c2a37dc75b19ed0fde1fb86fb0e021c14384868d0d421a1cb6086d31f3e236c997894513221aec8ce93632caa1394639452b805614aa350c7012bc217449a343f787ee1cf435086870c563e7c2c2933a8e771d646a446a187ee1cec39e86830e4e18ac3698f9f0e961614b6c43f78d421614346959908fa0fdc99d8686a67b089c0998928a6771c3439086d329c65b2c8dd51458eb234ca350c6a1128a1a1a350d14526761c348dd86a10e7d4cee8a28683265f1c9ca7f4cf39a5a1d6c679514585e64cbc39c86bb228a165a99ccd2f0ea634b26a9c7531aa54cd63a98d3a9ac335843a98d5ea65f4c1439f86f90d5a1b4c341532d8e0e1d1c357532b852e551c0c45329802a066ca4c847b2b154c4605e8955009e153a986c0bd12aa01443e35307ac8e3ee2981d1bb0d420eb2352c7210a361c44a8d919b1be237d435291f10e154b66322870aa237005488d52a38da659228a3c5e52599440e1e590838dae1d2a7f2d147220526ce8d785d889e713ccbb94293802a26cc9e782931e2d3d5e3698a649d6f17946934a6f881a230a530c3a5034927ae00a813b2b3d269ead1815c932318ac35d86b50fce538a3b0c7611c2124be27d8258923b112c84e465b8c3a196a172c2e513d50ee61ef840686b308e41684251a5b20d4a06fc13f14c21c24b5840cd827e2984384854a80d70cb412883b906c501a67b28e2504d63d5a033ce4f06be3ada00ac991123a1d543ac8a6f06b217c48cd83d7123a1d6400a89a70eaa29bc1ac861301be0334286806b00d224bc033908306b63f92033c06b00ce09e4951509782ae0ca4aaa49e382ae278a00ac015212d4bfe2f193e8a35b46b47c152fd9c7a099c71d52fb82e205ac79d4fc984d63f22975c2891e3605ac3a152e98b7a11f27dac08f01163ed296cc7090a9d4b5635f9366a59f04fc92552c5911a1fd4b808938a58302cc15b52b78e8e5372958c13f2d624aa63848350a54b049c8e052a384da3a0a94ec26d1cc54a6e34392998e461cda94bc62b0da6513a3afc61f0ebd4a5613a8e848fd3015cad442039116225440487e90ffa080a949c70b074e165a3e4c3c52aba1f22947c7551ab54a1e3038df0a50b138c3a452818ea61d545cb527b80b24e0293bc6ad0d660bd42cb526b85e63b6a934c75915dd49963ac8cf0a4ab0cb41958c12a4a35df4926d66d2335492e2f58550a4831c44a3b853f185d48fe24588b6a47b07b45325239ae065c128f5c09323d548de356961ea46b1324864522f8dc603d4a1a52298fd20aba40fc48f0082111c1ef824f103e1022785c089011e3c2a2e8c5d109c25782911c6e301ea5cba910c7551bb1486e261848b09fe48f40525219a24a153a809c70b1e2f14a429380309dff43ec37190c68d933c5c3648eff091e404a8afc4c90dc6140a780c53f22bd052e780814b0ca5484e258939ca413062427193baa40b0ffc52651ff852e))) (q (ReplayFast.packedGroup 6 0xdbc84b4bdf8d921d840b481ff83fe2f7c24584891e3d2f7e86e848f1e411fa626f872107aa0f64b4d91bb015222a407382c90dae1b0a3ebc6fb0d1a0a9c2f5800709be07c409e813f0e221cfca8d919b07aa0f5c8a8853b0fae1b0c36a82868faf0a9cb1b87210e221554bc482c922d609123b0c7611d9212242478e1483ff3c8c878848d21bd001e15386fb0d1a17ac5ef851f0a364ebc03e87e90a72147438285051a3a1c8456987110e7e0f440f881ef02be5844af983c707aa0f5c95292b12b3209648f587470fae0a9416382bf03fe3ce477b80071e77058c7ac82751ef53ce61be95da9def3f847e082751c851f5e36180b90d6a006c14d41ff854a02b416382bf006207fc79c87d702d205947118e371c4a38bc3488ef68faf1f5c003ceb11cae3aa47458e91039e001a3ebc0f302c63e247bb8f7b0fae3e4279ccfef1e7239047258e3b1ca248bc71f4f3981e605bc7a28f391e763d2c3ebc6910fad3fbe7f78fe11fee3f049178fd6a3d7546c36c868697bf5ac4b40930b0bd634743908ad30e2207c45ef81cb0f461c84b08860723d64a949a3963323760e2436b967f06724dba3d1c7210e22546c95b95990daa1b649d291a50f452f7e0f781f10e421cfc5ef8053254206e42ef841f2be60fb41ea83552e294e969d2874c850f0a1c95253c19e362f6c3a98bd8a7771b743a7478b8e52182c3c553afac22072a3f4c5eb27de152c2a8851f0a3a58443f453a98e9a54ec3a553a7abea5afc0d453a59bea57d29cecb5d0ea62d7a5e9cbd317aa2f5c4a58bb4a7335514a4c4b51865e04fc5a893e49ffb3ff4385537b827e57da9b8cd5729b22d5a9b0c5eb0e22152c2a4813d26bf59fc20f50e5ae4a04fc3889331278a28f4984913a8fd31fa420f4f8783d2161a6a9d39329ed34e6b8a86ce9a6f1c1438490e49a6b0ab457c4b51ae4a04fc2f58711266208dc1188f8724310a9e34686fb054e0f14aae934506d23aec6a98d35185a2d4464582250652280cb6e8d37107234e26a9c2a70df60f14346919b2aba4d1475d86871072354c9af85f106d24d8464b8d5b23620ca46a2949d0c0635429b0c759157d4d7e6198759186d4d463668352a4830f14abc957293672a944d94015802a490290cc015243122a600a88a8a3d700548f55347802a589a809c01520253c5e00a8f168f9300543e44c2f802a30ba8dec0152379030600a80c0a68b0054b124b69802a2da2007c015001d242600a89088eeb00543ba449b802a126a18ac015062913ae00a84ea8517005414545fb802a17ea527c015149d294600a8a508d57005435541eb802a07aa234c01508d1480600a920080870054021533d802a57c24e8c01513a14cee00a93c2a57300549e952b7802a5a9275dc0151d754abe00a96cc848f00541235053802a414a953c0152c754a9600a9620a3c30054b115195802a56d28bcc0152b11451600a957aa2770054aab4ffd802a3ff289cc0152b152a8e00a8aa2a24b0054957511b802a5172883c01528513a3600a8e8ca07700549d25015802a4a9a802c01522713d3600a913a81cf00540734031802a00c2794c01522493ba645188989aab355480a4edf8eb64d1a75bc6312b79355639a8fee9a5b1b04a414aaba2364eea480d1530f96008245fc587005a056a37ac1e5034214a4774455b8c064782287d1690cfd0a9e8a282a70ab617946a6872118621bec5aa8d2d1abe356c5ec85a10a1e359430d82851aaa00542f28b5517b2359414289fb0e421dd464b83b3078e0cb4555839b0dea3512287c4750f761ae44808f9f1a8a241c2878d630a2630dc1fd86190e3622fa696c2a71a9a156c37d8d2d186228643ac8eb68a1f1ae423a85e522b2143a75bc5e516aa2f5c55d857508ea1ae47cf89071aae30cc30c933c9a5b00541538d4d0ab61bec2f28b550e4230c439d8d2d13f62f646b282851aaa45443ba83c7155640ec6a24d5586d20e245ae8c3711ba52fc98c8d4502fe3ca237ac5130e3e1bd2696cd4d054e156c2f286fb16aa1cec6188a190eb215d2555c5e50e422aaa2bac0150e4227b45eb8d590c360a1455f877507663244196839b0aea203c37087e5055e088c5ab4abf87124012555c5210c061804b848f290dba19acb3246178ffe27722add1450df6353461882a71a5a180c3048d53155645442c493450be2100c9f588651aaa351428991952a6621746b288912572262430b855b1ac6109436994e3157e4cea6aad3eb10ca100c2f887210e1a1d646aa8d3f10ba144c4489533257226246ac86170ab6355c36984252376538cb6c8abf8ba2236a555c41b06d20e2455f88d30b660584555917908064d4480481571a8934b637d8d4d054e4a948f08edf1e9a3adc3ac8d2c9e9b0a9c6a686fb254a47846a9840326be45442c492b70eb22b0409691070a6a1bbc7a652b7957604b4883861b0c324ada9afcd4d0df64d5e1ea919aa00b4014648535188063bd47704edf8a42546c3868edea3c314848cd83c92a361c842f3897f23c25962952c6fb254a353295bcd572d823562952d19b0b6648de1ea9150a2f345e469151e1a60a056c34f94ef0b0d45e61b48389297e30aa7a6c85d112254cc4c493509aab46546a7c7591a7d35366a696f91ad135363a9928e98634d4c6694b558d824c12555cb1123c22d4a494c3b322f10bce15196a905e6) (q (ReplayFast.packedGroup 6 0x3bda2ffc3fb0bfd503ea80870aa7331c9c8094325846a4d4206fc13f01be5ac411e939885830b0419245a78b4e329aa06c4db09ba2992977d2ef0e153d063a98f40a7e31d5463553eb865231ea0cbc19700614fa609591cea7ab5b4cb74928296db2a1c583809f16d94f4e8f881e5029a0d421bcc38106f22c324bfc6050a4225fca9553d18a46405a9e3c7090666405a9e2c34f06aa04ec8bc49eb93d645e41a853c3869e0d441d89440a6a30cc49a8463f8dde18fa889d11305954e9607c82cca73308d479453918bd604fcb0380cd0a96147c802538f87221f229b8c32d07394dbe7f793eea6c31b049b5535388220cc479e4e518e223942483c6bd120d4bde2929004883b59fc20e52f587fa362a892c0e12ae91926387864922494b4eb2893230daa11f293fd4770289291e30185e3148d490e30193908b5b169c2d68da6a417482c584522f8232583a1acc6bf06b1488e31386291e7948865ef8b4ea3d70994ac286aea24b14e43855113a9fa0b32881c6271df54396017801d0485432628c8586a12f37c42708fee8c0b1484302500ba5fe5a1c6f84fef8a36178c3b2c765022a177a7e0cf290e153e46a26938f2e313e26388870a9f0b1c4428d870a9eb33d2c8924f3d82823cf24fdc2cb13f60b327a5d6b50a953d1614290b49e831d545734a0b941648ca79ec13900613cee27489d08db71b6c79cc6d901cd3bfe16c80109dc3087c9184d5f8ea648826acc5fb2a81352e2918a50957f04540a24abd9dfe43ca50cc4f91a51280e11192288bff17b42ff450f8a1e4e524fdc051048927b610d82a0907f4d8c8b946f5ad02486236fc60f0ce9080e30d82028d4b178c2ef4203840618ea2bac32914050e762318517030a53242e542a780b23ca20d8c1b10b95001e55e82a70df61a3400385751abe2b046ad839d186e04ac1b789790ff61edc0d786171a8a16c443f86871aa22d740c296dd19a620e46b246178b2a20fa1cec2a70df61a342ba80071582356c4fd8abd0e423aec1c48cd322a2474c3ba858924a235141d98f211aa21a943039347073a0dd45ae439d82ae0cb48df8801100603e4405876f1df20e740d681788aeb0a9c34685750dea286439087110c2e4d4c36f85b10a32474c43f868706d227b41d996df237527b63ac8c331a923cf45ab46df8aea1bec3468abd0dea185c50c86df06de3b8236fd353065a1c8436f83b323761d644f6877518662afc36993708dbf1d646198d3f12f249fc4ee46178df61a3455e857514321d6439087c906d230cc55f832910724dc22bacabd054e1bec3468721000e1c4475d838922a2474c9288a190dea352c79c851b2946178c3ba86a50c0e1d1c3ac83890e421dd41e383c907663aec69f81570c2e15d498f85051c963fdc36f8ff08c2f155495397891ab240ec164821f291a2d5c44583750c2d3ce61c491d322a2494475d87590e4227b469f8d490eea055c0c283c9034a3ec4725c37516ad352e34686fb1d764d4a37ac0071a951a9628d87210e22546c3528df11c961bd2790c18524852af655e8c9693ef0fec4fb4a0b830a282a78fc379070a2c9a77bd6ab0e95228644588a12bc93b2639387c89d171ae49b54e518a322942725d1f12921361609282fb006130a62a782510a3e147411b8231006124060ee8160800f0a9c37d800712021c446148aa9273130a61e285eb03e207bc61481b729e246341d6870311521d2a614d3dd0a961c0492049018df6001c1e282a712020c8c8dd919b0b62290a5e9c193254d290e0f881ef22b622a40cd83ac9203001c15385eb0e22240437d8007054e17ac388873f14861b0c1e2955d03e207bc2dc87292b2a440c5a8c60b01cd290e37d82a7000e16e439487c916a20e4203dc3c5057e06e41d640078df60a9c2f5868d000e2d5403d868722a2142c410c1f103de0f5405487e9ac66039a3d1c5eb27de152c28f93ae80f701ec34686fb054e17ac0038b550e42151439d81f103de4e0c96987a325ae382c25b95990e6a4d1a3d1d51b2c6e466c6f88d85050e0b8626e84b680f70a9c37d868d0e42001c3f485eb1a3a16c45aa873b090e1c4439f83d10a5a07c40f78b590f461c1428d851f0a72584c4d395f3275e0f541248287015e12a4257807d0982096441091850e8e541403d8f3927023bdc79d8e571d163a44758808b039e0b848ed407baa0a01ec5218c2902ca38747128bd31c6d30a672b8e911d622f4e04581cf2191290e0b181691f223dec7c28f890dc64bd203dc07b1c8e39247208e4b1ca238fc1f1922290430a9c37d868d000e17ac5aa85b10f4607bc28d95f303e247ac14344078b82290a03dd11301e601ec3bb8821080e30a40b78f40880f101c1dc83e120151e8e37d868d0e420a9c2f58d1d0f462d661eb91bc8f470a9c37d868d0bd634740f880070e221cfcb5884b303961e8c2d8941502fe0fec9e291550e421fa45aa92f703de1cec39a8775268e092430393af28462f4c38582890e8646943338b5902d2411a5accb5916222c9c0b1836f2a191fa61c492a921c91f5e5ae875916ad001e1538007027e1a3439085eb0df62b4c0f787d722a24d841ea851b2be51f5e3eb85f10df614143468721054e17ac5698007299e480c26f81ef03e204fc09387110e7e16242a2853b1c161fa49a395990c0e2f7c6918d25191230ac28b8e158e3e) (ReplayFast.packedGroup 6 0x196c2158a2f11323a9c0ab88a300f22bcc2fe8b2280e7060c0398ab31532055c48a418398f2523c59f4073935a3fb47d88fd71c863f2c213818300e601e41024d31a2ee1b7266fc3f922f131ee85c8c7b19871d6466e4c7b850a1d645f64bbf8eb236da517cfed1f623fdc21586dd0e8e566494384dd1fea35547f885c109f6372a4d6c1570eb232ea4d4c3890e423aec56189a91b7628bc6588cdf15b62e143ba807927a65b5c73c8e5704a606145ac950f1b8636cc82384f50d02178c49a8d2d1aed26a61c48ac30e423aec3898bbf0d0234c40ab8ab51352330c59b8c7b0eea346403c83c927a65b5c3528e570d8a1d1c0c289ad196d34c61c4940d28be1c8475d87131c863fc403c844f12663fb43ba8d190cd619cc1e493d30d492efe1c4945f0e423aec4858ced0d0e1dd4a848249177d1a96390951b289e45a42728d370d4a183a68cc7070c5a18bc602cf3d06a12efe5df81571fae3fb42158c04977f31ec6628bbf08560a148574ceda822515ca8d4c0599da3012667cd4728be346464c4c8dacda5a0c3a64b8f96e2118c5c744f19916055c69842158caa390c7eb8fb11fe23fd403b807909e2113c0e982151fda19cc7e54b539656055c5b94a038616280a2bccb53199e32342bc8d409a7b106c7f58e4300f219ea52bc40129f2295a561d203231d05ee863838902f6234c6a38ac31a7a32644a4812d2a3905ee1c48db111a6530c87c83890eb22ba45cc8fad129204b403c88610f4a05ea87cc7591b7936c64698ba71ad22bbc6e38db100f204b4a8f8948a18f234c2d99469157a0f5c8bb810503ea03840f0867727753eb60ab8cc0957b0f6c86383c7079245dc0fa92bd01fe43cc55e8ead0e8e1b7487c86550cda19ac26395d721223eb48755469a2a2371ca2f8d1919915036a0692bca51713d46c8493d927a111c75245798c3a1b1c2bc4ded8e8e5b626f2c231069d07f61a7835100aa07f26c7c2ef0db9359e2c491509a87453c663c0bf0e9129a69458a69198e359c2d58de499df193ca514cc78b120e243f0947d0e6e350ca2f87230d0e1cdc381835102821c8c380947d0c9a193c11c96c3244e4afc28280bd22ee110c240824d180f2f7c6954a69a5161b9445fcded0eb23792372c6e5117e0e24a3e945f198e34646e248bf8e6229a445f4aeb8c9a1a1a534c38923a637146f18a6928be331c0ab9177257a3fc4ab58d8f0bd22d5460393d50eea2d649a382491fc203e47eb82a91df122fe3988a6915d6378c1c485b31b5e4f543ba8cef07924f4c85b8dd30a42180cb8485e128d253bc27188bf28d5532e8bb92bc9ac3193cb6192270a0a4ef2372cd610712532c8e9945f0eb232f45ca8db902ae01e4a898e430dca4ddc7f0551380f2543e8bb8a31257a3aaaa84d4bd0a8a126aa82c713065e45bcafb86472a0314ec38554cbaa023584a8287591bae2b945ca8401025a532aa82c389064a1a04130875915ca32f46ee8b95025a01e41298f67240639e2a81d4bd0472519ea338354aa031d646d254ff9fee3fc43718fe0a9ef28c4721548f80f2523aa65c0792cc516361fe842b0b1948663ec9721082617a435e960729aa014490c970b016a034c07e8485233126b66fa8df108c20534a6589aca9e3146ca5783e90bbd470637785328bff470449181270bfd260604a8091059d0c5611c86c106a60c543838980862b08e44df8353062a1c1c93154e1abbe15fa882c6bf22094e663119398a9bb1c0cb54926b0e950946b038251083244ea9c3c07d270e0b42a65c3fb25fd532620992fe8937126c4df8239030e4f9cb03841922f152e635f9482a9631af492f42fb85f60d42a57c51b2ba237c2a53c2252a0d3b3e3118ecea9474d4c1a7549f887252662dd9016a92f16ec9e3548f82ae390aa3fd2b12e4a10448ca547b859e52e41684abf864a0cbc8b795f72a9608f455f547584c2006c8aa4a49a3ae59e4524527baa5204fc93d92b09db73b6c16554738c0617ba5eec4fb17b94f8e38193c6a44713ec6c04b518c1a2d428afc12d02622a720c8c15f02c204740c85117a7b65c8491187d8830f2694275818d0e0e061a881ced9222d0bee38482faa003188c8814287878a0a1a149d001052503d607a915e9fab3f5477e5145a28a037eb9280dea7235c949c8522f8a7e48ba4bcc36f12f129860f28a609e03179c9f140cd8bd603321f5c3eb1e013b663948ed888e317942384eb9820e3ae2785c08b1e1549ae1d0926a947b147451e5471838a150c0a3442d885a1aba2bcc71d0af12b4e3928ad2a3b70b6c8ed409b811e026a6c9c0e11b25036e07780da926b1c4449a463d889e18f23a0c48b0e81141e2908506a2f70b8c8bd400583a6001246fc6bb11bd4abe07c96b685bf0244957420985be082292dc26924b551beaae965681835c44060449b937e126a275c9bf09d5196e38d865aa32b46549e2546780ae4ccaa2fd4cf2c5a057a4f8c13f13e14516b929144a8731c0469b50978e561c1ca1c91789fdf3fbc23f80e3029a425a7e0c7271f81517636c9346a8b71c2c1f6853f2c5d51362008c9aa89302bc02d4fc1949e3f02a22d3ed065e57dc09c8e50a88318b4ade5439887219fa9e8c709147a0bea7cbc02d08724f4217dc3311e7a0bec8bc48438e4e1c4c5248f970cee210c3a55435879a42b433b5429a712182c9525421878a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c10b86b70f8e3b1ca338e3507b2520c25083530e060c5436983f6862b0c542ea8358894336c4b1c866909421ab271ac71327ca36c4b1c86690d5a128439f48178b6e205a12ed4e32db209741ed4843a116113c84745b78b6e3b0411c8e3507121a2c1ea88429d8b3afc7668ec5103e3862763d1690cd62822760c5b7001e1c4c3468687071218ac39195f700aa49fa50bcec1142e3b1a64fd44d193d3aee08296009c470bd414d45b7801e3aec346868b046a08e42db83d51c0658cc14d4e038da659422dbcebb0b6e1a34326823d047208d400782170d16380c389945f1c461abc8ce83da9c4719a47114e03801e0f6408294551e861a3470186869e8708e49a196509e633cc4a6b8e7104de4182798d085252a41326d8c05724fd2f6e7389075089e41c25c7c05708412a6654c826f23592a667b881631fa527ce20d824c93cf5b1486a49bd95323a124d8cf1b23bd0036245800c928301548b5870b185e189c12148ef93e6276c4d8894111de26f44f34a99a13e11548534a058c9e2812226ca991d06113473f4a9988a211648504279abae09e413682711d3909e67428279210928ae5ed8e84923b3a14851844f214d0d5e1ad83571ff23914138867a8fdb24746d841659bde2acc5178a9901de1fb43f88b8f0f024cf40b28a2b1c593b6e3a987551bc538d671a8ebb8b66534267bccf71ac92afe1118e68940b28142104677a3aa475c1ed400f9462003a2e7c02d003a0512007cebb157e0da4007872d0d163f6419280dd0b6e173c1ea83d922ee398414e8a270cee23340f0885920763c6ca618755152a25245f64ed38e26049c1a4940e8b9f188c1928713031a1afc393873f1da60cbcab9918d286a173c9204ed3ac3e014c25892132e1a4d740688eda9d873e9c6964ebb801e3f6411e8abf068e278c396868b064a1c4c1ea91771d4319dc9cc915a9d1319bc3674e259e6209bc5edd09f0896428a55fc00f1fb21cb419285b701ba540c55f82a11c4a0d54999801d00ae013c1a787030e121c4c71f8f1b07b65b2c5ed8f1f2bae2be2730c0d11cc138960078fd9047a1cb434586230b6e517c3898e249cc303840fa4e398ea6482c5c28b8d15122d049b88b6e9a8313648b04bdba2ee532c0bdc43d0499003e0bd8369001e2f6c901835497b7489c007cd410d1a1a2c0bd83690e2638e41a7916f06aa1c24381800f2666540c02b89ed29620d54999804f00ae03742db8bdb1c7f04145f5d26103e92f8e604875918012f6e78d8bdb17d6300483b8be2801f0d3c381870906aa188c38993332a06005c00e8057262652c408483db001e5b6271ccd4102f60da471ac7130d161a342db862328be08f4712c7271c4749fc00f4e1d8cde385e9b1916d0d9d384e13c827704e24102708ce6d1ce61a447304e0f9cd639bc2238e689b6336c47414e0784ee09c4827903f0d224122701c7230b661cda6f2c3d7042936c673e84471cfd359e6d587591b41358675086911d11355606c945d14ca1394b6c4d4182f60da42d991509a6f09c448ec91d08aa113c84d491d923a4282698ce111c2e111c7094d2d9d1e3b4c3488eca99873a542238e9698f705a45df900298f33814703925b1c1d2efe22a844b20192a6654c8a2e971f0da45598a2f04b203bc54c87ed10761e040b28e2f09862e3a0b2c165007a5bec71c4b8f9c5e38d4a188e1c95332a640b28e3f1d8639025c3c16f02d23d0a55ec05700b20d52559c36902de05a47a182589533388c7618e24945f380c0b280029457111c262900321623b024f7c599170d24f649e868c93c74fb40bb49ada03644ba084c10926f109ae0bd807304d524f63259482922b27bc49e94c51d550bee2a2840d05f509ae13585798b5616646de453f94ca1d2c1e483c50a7d0c4e89d93e502ed09ae2dc85790cb61a2c48a83130db21a34336866b13521414890824d214e3b34325864f2ae24afc83a911904d62e3a4d4c6bd26d50c4e39385b90cb629943a583c707920f140bb853f06261a3229fd16909ca4dbc30743138c461c9c38994631bda22ac28e83132276445c29f899d8a0a093248acdc719922e9c352c157120246e232dd203244e01341a987090a9915e62dc946927aa2af4345940d21e6448427d85e919d634b4b018f45180101ce1c48d6700e60e2475d8007042a517c34083b3078e098c21391770dba15e410a8389000e1a04a2f83c704c6109c561951b07ae45dc96b915b29fe4afc0ab864d208e2c9a213cd63192e35144f18b5c80e70e2438980730fc21cdc3808d61229908168ea825d069e416c1aa41838e264fb419795f71a325402039c3891d7626a4039940d0d0208541e493d32dae08140c1865b084e1a943ac8a2a8d4b1b6439083890e265174953941f01f20b2411882371e5252441a5918b09ee13ec6b8465b99861d646da8b8114062fb210ac38923360f6c0829142840b0e240398681281a2b0c4d4945f1d760f1c1e493d32dae060c3a38205042a109eb54926b1bc908561c4940d042a055c4ce86d90e420e24389945d254e507c81d82c9046208dc79494910696462c27b84fb19390816124821502ae08143ac8c76840b1d645978cb914062eea0c1c7132a361a947058d1880e70e2456189a928be1c8475d890b19da1a1c3ba9509078e4f4cb6b824900e62efc3638d3118f501ce12480730d8e) (ReplayFast.packedGroup 6 0x1a2c34f868d046a003c00d86d08137003434f8389013608d4346409b801e003434f802f00360c4c04d8547071224f204dc69f066200bc00d800d0712003c346868b24be5ccc88b87c70e7a02f413587bf27f21524241853f042619cc3c9824d2d12042489383af013616bc03c8ebf1d1e34b47658e19178e39c204dc09b1e362c1c71c8af28a7f00341c4925f0e7a003c3df85490e021a7c017868d222e1f1c9fc868b2e66190c198821d0f86557c29f47c38e02093433f9689224e26b23dfc00d0712003c34f801b0d161b46017831306621c4c29d954e8d3f0034007869f13c60e2434684190c9e104479e83128d3f003c34f89a5001a278c1c487130d1a1a2c92f873d04a205041a48fc084d700341b4826a8d3f00341a689e30712003c346823d1e5216e42a6400d958600320b2cabd012e0fa40b241a78eb23322060c459089e3cba006c0c1001a0d5400781a70d1a5c4467787c6834f003c1aa8141069e0cc438387030e1245bc3f084710a8a150c3e38555260a1a1c0b48165034e45a433586b51cc20a6a0d3c7070e120fe434f94e282eb45a4a2b8a088183003400780c10c9e1a3434392990f7e15042aa40c1801e517c00686d102d2069c34682170d16030411a823d1d8e05941fc8473261a109c346868b1d8e195435b80c10c6e085c38985b90af214146d8824d1d8a0d2ca488ebb04f205d2213d6790f2659420d3d151001a003c36887bf0d0e189406086b7260a45dc22196ef0a0a4afc33b945f0e26162439885430e1654140d38ebb22b61f0c8c58915084e201c27c8b57157634fc6688d4917ae0c2c0c28fae900f32246938ccd156e348c7908d248f8714143e18259100e207c27c8b5d06ea325a40fce4b1921201e6448375169d1f0e1c387ed16c60d6c5978b2909ea09623dfc6770c561a0487291770da631ca368c00d0d7608e434686870c561c8c33b86d30a1d08b6703822d04e6243a238c713040a5b2c1ed440d908639e2061cf1f01862d7a205c35b070f400c5df8918845b358474c4169a7da142a061cf1f06ea3262039cbdf1651003600780c3069e0cc41aa8141001a45bc285816500e64d4c2a3840d19e901ce061834f0e12003c03987e10a921cf492f407381860d3c3848707001e0cc41aa8141001a45bc28581650b721c4c2a1873f103e01cc39683dd0542517c29683d1067645dc23886c3017a18dc340844304c208b43ed8e3f0e8605a4144422d8fda31ec7078d3104d20804368822d0f7e1f0c4038825070e0d6c8018e4d091e102a238c0c3069e1c24383800f06620d540a0800d22de142c0b287130a861cfc40f847122d2476425b44718186003c2dc91170d0e45bc1a7833106aa0504006850b02ca11c438487070e26150c39f881f00e60a84381945f07f209742548793042a001c3a38c7b0fda383c50b826907ae0a2457f8b030be62c0248cc9191c91207e28292bd093e13641fc43b180b2107a061c3b101861a2a1d8d1510762030c007881f0b7124469f6890a903f45dc398864d257e39848ad909887631a1c061c0c30762193c71a45798af23f921d8c0c3001a0ec471a8235001e36c40a0834b02724a6438994cb103e38741268fe504f224447e048ef91865c84794481f8c464fe438986730ce209343858f2927da5c8447743b181864a64006800f29160ec402c868d046a10440b243b18186003c00692991b62050434682350c460d2c09c871323aa3874393867f0e164d0c0658f288187003400787130b721c8c3408073076224d44f78a6907b6077c73091772996057c307903b000e19dc3a480c30cd61b0c240873f0a862d8c5598761103e285a5b1c7ed04da34dc74b90d1088e3a52534c00d1c7d28be2a1930493df01642a29380818717a43898ef9028214ec984400d801e00341aa834f01861afc3608a2f13de0f6c26f926b059128be3f0868c93df37942dc40738e5a003c0398a68921f381c708481f96ce2d8c2f98b6481870d3c19887030e1245bc389961f01860b2c730978881870d3c1aa81410e0e0c6cb8680c327b6060e5aa868c813716bc4f7400d801a08e4343400d801a003c1188237012e05941f4809a82cb45e4602409b846208dc04b8f2901364bfc2a685a9090256642dc409b846208dc04b871302720d2c7e0400d847238d440f8c2903061b04282800f046e08e4b4082311ea23ca433b841f07ce0f741ed81df02ba346416382bd0caa0f4438985b90a8a1cb439195f71bda402c9e9800704d609645c38a2f0136243c006816509ea13dc5cb400d84da4aec74b8e9f1c82003472a409b9d0e39d471e8e531d02026c73f4c29903e003c760873d07b6077c6144ef9a552153a614c23704621c4c0fa80cb1a3230a4794834b0a921c2c39185b89d83207c0c1c231030608e471ad2990d19060e00785b90e460f6c730917703be40ec16681832bcd15e62cd85789b634aa42a6481f84723794346426b84d629a2172cebf1c32123c7664175902e05d440f816b1fda3be41728ff6903f3c9487582e521f505d60ba8169201e407c1728f02902f205c848816b1f95205e0ba81691fa519a673f84491cf916debb9878f01d63c8a03ac5052f1601d49008008862b0c54741845721390c5622c84531cf9003e18a800f244e2b0c02683890f8e1a32250cf1d219e207c8694315902e16dc00787130d1a)) (q (ReplayFast.packedGroup 6 0x11fc10280c30211081618a93bd040a09a41388e70840b10dc88e8f33218244643488b6c82731a2c00f8279040a04e41a88355001a1a3424d823d29160bee84b8141820a4d0a09cc01f04f200340a0944502720d2c767868c8273007c346834f0662003409c84391e7a26fc2854139869e04e40a0800d0e56081428c90172a12522c214877484f31a2c00f827906a20d5417d833306621c24381848089e32d8c48a4481803e00342dd90170d1a10e4a81823d02d200c213cc68b001a1cac17d801f0e2616ec4b996390d1a52f4311816928ee49fc7a68055009e405c385916f24be1f1c33994ef0e7a0f6c93582790a0e0ecc78d84f0885345e4199842885f745dc00f82fb06aa1b440b4868b003e0d441998355001a1a3411e900507b619dc214d29108510beea4a82fb06960cc409c801f001a1c4c79e868b0e0e1c0c28c8439202e1514346960d0f8e0f6c2408ded23e237c217dc01f069e0bec368c2390d190bee09c8141001a05a417d45098e56293c33f406d957a01b218ac31513791286968962d02b503060608f3284d709ac250845708b24332250ce9b08a63a52135c9e71d39007e135801f29e61282135c3d904d50bf626d850884d709ac250864f04d6128400f89e3071200348a291930b760bf41a98703278e0f9c948965d2baa00341c4801f094245142dd89e304d60bf41a98703278e07c41ea81ef08761fa217ed14519f6464c389813b06924cec6ac868a84d712844f18389001a1c4c13583470da109ae250801f01be0e242dd826b13c6003438987c727ca0d4c34587090e060ccc1989733278e27b4339843b0872294c018805b07aa0bf40f7903a84d7007c25080df13c60e240068713026a04ec1a6834926761a2c3c38d4b0b7607bc1ea81f1252209ac529938884d71a2c395857f04d61e4c9c4493d8d864d9a49ad183202e00b44be4919979a00b4241490f8a8a58e2175c2eb2185007e1ec801e90873b3c34548258cca474240fc72b028a17ec93f81130cca161a403c72b22fe227a3f0c71329ce56f497b47c38c561a7a3dfc2350f0f188c34f401f803e0d1c4f18389001a1c4c25086d1847a08d4323868b0d3f4f2c6a580308cb74fd49be8a088c87115422790ca8b1f3e94b338f988af7387c1338e208a7f1cac6f6858688470a242118455089e432c85d822920d5108e14490d1084608a482a44f196022bf453a8af31dd62bd21f5d2d70af6142200fc9e30712003400f84a1222e16ec9a887132962103c20b917900620d4c089900127961a2a128c0e323cd07ae0168420803f0e2400f89e307d616ec25081eb04a112861c4868c886f10dc27a84fb16dd10de5cb84f716cd10a6381909708721d1c86443eb803e0d4c198833327ca0e2400683eb12e610a47309177252202f4b2e8f3103c240ec1ac829b136110a64b9841b017a3cc4948867b1d7e3e740b1900887d7007c1a9870913c60e242a581eb0d19007e4f18389001a0d2400f85bb134a050417dce510d15007e8bb926f09be4b4473083d50712007c4b993512c7202f479882fb06b21f1c14e8f1b15fa2c0c57d907715f10bee798867b2202402484f835f165e1d5459c401f93c6003428c89a50282007c99d82ab0c96003428c801f134a278c0a0933b0556151ca4142ab8a921cf4329401f82822694006834913c60e247288688801b007c006816583e2020a00fc00d003e0aac1c481650b665c9417d92b082cb00341558389003e16cc2f5813f256254a4a3f937b0a725a04985873102ca520c0f892a1275e37d42f58389027e0d44a4192b1157a5c94036870728fe54a4389927b0d0e0b0c6f683da855716e400fc00d003e0e243f087370e060d44155864d0627071498242ab803e0e2494d42a7a03250bc727421d801e106c7a8930b027e0334153854a803f0874006801f0d1a193c1aa864b0e26502210ec00d0d1a53cc10e422f9d3a435422790d2807f00fc15692b30f0e08ba10ec01f0d1a192c00693910c9e1a2c8c9800d13c6520c29f85e70e2604ec1a483eb1545007e006868d29e60c4c00f41099d5a43cc83390b51e4a42441558428803f030c00692cf02120874a2f80dd21c23ab47f98ccf21e613c40b1968b0e5e007c46684df10b23c942c7848f1a450c4e346800d043a52f40b4919502120934345866f086e4d0210ec00d0d1a53cc346868b0c46278c00692cf02121c4c10e83130e7e1934250853f86a61c0c0f783d503e258cc79c874a8943037434594cf0a7e1c9c250453f9a8e326404d8a9089430da4b45872f119a2164769933486271a2c4f1868d0e261cf492f823d046a0d1c1ea87270e961b64750421d8d160424126866b0cde0f543a542138d9e385c072829f0439042600685050bda1a3435e9482813735a469784f91ab9003e2f585ed08350036007800d0712026c2dc865a817b39848fb409b81361a7c017801b001a0e2400787130d1a08d432583130a8e1cfa04dc09b001a0e242bc409b8d3e00341c4868d0c5208d4329873d001e02f42a48701005e445c3e393f901361a2cb99801b283a0cc425093132d120424893853f04264f0229fc21d135a19fa250c69f005e003c00683890d1a08d488b87c7017a4fe4241809b0c521a2c67b801b283a18dc9ce83d90caa3cc410986730f263d6c696827509424352135c21d115219fa05ec00d0712) (q (ReplayFast.packedGroup 6 0x106c0b480950122025c06580d501ae03649f6890b26aa414c0fe8075279a0b240398d1d0696209203ac01f001a1a3400580c30e264cc428291c7083605a49aa81fd0196035406c80d720a60244a3e858907a20cec1eb8109043e0b0ca048271046210940a089a11482296c27d80748463032c06a80d901ae414c04b8091083624543f68c7b06ae1d844c741fd812e02445ef89da8213106c2c4810882d3002c006868d238e030c38993310836007c392810d005e00b400e85230d0e293c21c825d2c1a138c9a0410da78a08c411b89ea8187030c0b4800b003e4654313800d1e9a1c4c0fe87250e1607c412183550c9e0432121c1690016007c061919503fa07c400687131e9a1c94313870b038a4c14325810c842b13ec65041fd82d2002c00f80c3232a00347a6947f0d1600b4395949e8187002c00f80c306a204ec09f8135069e05a400687130d1a1c94a3e932503e207140e18d43260a07f461786870cee158ca2e850883fb148c83e870b096e18c436140c38e0e1c0c38480c30016007c389868707b607c46aa82868283085432095eb059d043638387030e124d1cacc8ed907f1030e0b480c323aa002c00f800d0e2605041a881350276090c108868d28fa4744343810d0a11050606191d50e061c1c0fe90e5003e0034346947d0ace0502167c45b08ba01e421b4271842a09443ac92f51b5509466d083fd1b0108563cd892f00d907f6005868d0d0e538c086c1f12685030e00f800b069e1c0c3848355027605a4006871305d60bec34340bd9bb210046d34075a13a401c1ad835c80db0ffc2008d6a801702f4036800b120e1a1a005c01f001a002c8e980752a06030c55e8a0528cd030e00f800b00ea00348e9950322ee4af403689111e9a0c9413080bd0d7a51f439287132976087c11e86470e160c9c199832f22f20edc10a83c707920ecc0ad80c30dba1d242f885672c1a11845ac81fd021a30c412882850fae0e6c40787e5114e25c434c861d1ac509465da8bd117aa171c547410d821a24520fec00d003e51f42c491d30dca04345ad83751929043627887ed070e0d6c13840c388e64c8a03ac68700db007c006800b0e4a474c05e87130d0207f43608e0100ea0d441a786a70d9a08dc061869f021a207c3169167299601b48a14075817a002c006801f03fa1b04392832f0662094400b8237157a02c4b0f82cf05a20ba418d8075096e11bc9a34271965a29e45978b2b216e2c8a128c00d0e4a1c2423881fd0d02474c12880290842030a128c331065e1c9484b86d32d52507ca2e41fd8d02474ca3e871327861c243838333042a0f240ad82710a7d030e04880c2821b24dc3e140c3812e032c06c850d096d01b607c84b680171a2c05e800b018607f400f800d087201b41aa835106660942061c09501224fb428593cd021901b600681fd017a120402a834b0d1a1c4c3df400b83fa030c05e801f1a8210ec005835506a23134199806d096e0fbc128d0050d19002e05e80c303fa350421d800b27ea09446268055085212da21dc0170122025c9f6850b096e26fc96f442987ce4b7c21f823924f9094600f800d069e1c243818250801707f406180bd003e0034389872b087645842408c4d00aa0d2c214823104721f0c992800a88530d2c39584292785120600f834f00da52c4346442986961c4c7a689410e16044c2dd9000884749f48b041fd884607f43454423a7da142c4df868c83fb0034061801f08460d441a780550d9a07f2211c00d0e56525a0fec72b0bf616ec44f410da7da043428540c3817a1a2c00680c303fa1a32086c6c1021907f69f0834b1d9d030e88b868c817b007c006871301861c94a3e91d3017a158c2b381fd08461a1c9fa823d0c8e193493f870b260a57dc19985ef253e1782211c00d28fa09c62b387250cd61d220fec00d003e51f42b3872523a60d54999801d0283294c3a441098e5a1414211810900f234f47518e7906be07f2084c10900f20dd463c81411d6639f492d8e688213042413b82712095108e39685050cf610dc87f835d20da496c84e41fd9d4a38347558141891e327a039c9150fda0e1c278835b00e502f600680c3003e02f40a083db03be07d406584a10cee474c28281fd0836001c48a87ed070e13c41ad8279966e08b63ac8b2e83fb1c948e98f4d0c9a161ca399304828319dc006872523a60504a81831b058608dc34393050bde14844cc935503fa517484b4141801a1c948e9871329160504343823d1e9a191c326864f0e164c1419991790bde58342e692910b0d050633b872523a61a049e18707028219fa05ec01f018600348e9850507a20cec8b7835526a24ccca33801d009e02f413c8687297a1f1c8bb82a108fe10a473092d10dba108c9108c07045a411a211c9150fda0e1c278842306b62bca214c01f001a474ca338687297a38fa13cc34f0e0e1c248e9935106aa1c94389825d08520f6c968827888530d548e99333002e1c940a0831b28b909e63a3858684a316ec999801d040b575421f813984a21602061c68b0272007c006872b01860d541a8870906660cc424040c384f20034389868d0c46030c02a834b046a08e4a45869e81871c4c006872b04f2007c1a7870905d61a3409c80c2821339bc1348e8281870cc48b786370a0a16ec4b996392666540c9e387c7003a013c93e95ff14a6) (ReplayFast.packedGroup 6 0x1d6c61249598b4a256225fd317083e1532101c2270405026e04d8de7251635a21c2c3851635040e08184be8dfb1bf499841c9815a072250bc6072c51278e1459284937f0f1467f8c272ae63cec3a549bd8c0e1b6453249b3936230ba205c40b23fd26c601794aa935b4e4c0ad833707551bde10682f285231b042f28475228e287c9cb86f70df202ac35982911211268631b8fd88f0f1d543c3499986564faa299c4030a65263e2a58f4b2d1a152249bc727126d22fe76d88be84631c3411848ef882623ba4b4c21929b9237e2f194ae91a30db4a5341878472061a467c51d14dd232e2748a42911f28f46c248158bc63b723f5c729148d0e861d0932c877b1fac40a83bc8e5f1cb438cc69107211bb6394888e8b471a441c887748b3f168c2cf4649852e0e3c48945a786520cac5914575844e15d229ec6910e524e3a24bcb3d2832339a1f6c29711be26641f68019003a4bfc216870729da4f5a216c189241211f2205c29726560eb4b1f84e317a509461128bb280db01b412843b7ae2a41ea1bcc0ef2435067e2f1819f29e10d3e44287651cd507262f58019027a4eba0a5d477029504964f192fe8213263c4f58f05250204243a989bc821304241bc837f25aa125c46841098ea616b43a983790212442c2d386bf0e1e0dfc37687190e5e232c3ff88cd10b20ca41a7873f076e0fec0c687050e0e1bfc314862305e6587c48582cb038207243248319024a14f477b43b78e5a1d54a6189231b990d3e1a783fb031a1c1c37f862327650d3e38c872f119a228c4378859069e0f144ac8daf1b4e367c231958322461bbca8a8d98869f0edc6be4109aafa1cb41bc85a70dda008c084834f0d15042637683790b4e1afc31287c7085a008cb88837f2c3a1d4c38c872f119a2164405829105060fec467931b076607bc36880e70d5a102c08448cf99c2248c66d46ed8b4e44141bc46498d7e18a499d80ad2c3d169e3a9837f0c9216b424b437f931e564a1bcc37f131e0de41c2837e8b3f04cc37694430e5d0dfe1bf898f0ea6167c6538c17156a04cc78985a70e5e23343fa8859137d167e1bf8753131e167c62785ad051e26c22cfc75306fe263c9f8859f1365197630195948b5f04cc4b4966a86ff0ddc1bf410182020b4229ec3b3119d0dfe885837f0d7e4afc3a987550e5a3c4c92f8d5b083205a42d78c690e5a263c635872f119a202c32e868f012a1afc92f841908221c3c39f853d0d1619143938ffd2f1119761418de3052e1a2c674931b07661b4c9c4865c91a31d543a98bfe892f1c64624953686ff0ddc940910b131e1d543a98f411e263c146ad8d8718d62ffc04f9537065208843fc87fd06fe1f9442388d11b760ad439789a10506373450b89ad092d285e230846326463b6a4f7c4f72b0230ca4f5c38506f1279e35f82d093c755447f749bf92ba0cfca1e8ca6937b16bc94749b186520dc44d8833e93673c141b88a27119a3d043fa83710e5a59aca6149b1a39a289a4d6c453092926963948603095a55cc19c49a18bc63b7430189b29333237c0298360869f1adc312834e93231cb4345498f8e5a1a4249bc62b132224da4bfc66529d125f6581875d15ed25ce03e9225096d25061859060926f18ac488870a925f1a8499149119eae17444a24907ae221b420bdc17b000d22ee067932691432aa428246b1a7ea4df43584827a24e078c2c0481fa9c215f23f4c7270d151f0e04f8c088f7f2a2c5b8809f16151e1e3a98d868ecb221473f82671d2d143e315850e8e9f179496346e591425232368c6d70daa039a239c7292cb2180c239458f8e3e163a366d4f30d090b0602882c08d931b1c65e46498eaa2ffa1a7c7270da60d3c7cf85850cfd037e8a2947f2722037c1a386488437086c17946c3878e58ca196c32d21b11a7e3ae8b96873f0e7c9d6828308c24c8a348c00b0ead19de39386bb0da63e7c7ab874b09c20f24307465d8da6197421394628cbb3b1c346464393463ba4ae7463b9bc21d646f5463184c23f0cb6445cfa4ca33aa2e3c7530eaa33a22c7d2e12b4d14fea64921886ef4a041bb8f048a4f193495f450995de1d6457445079dae362226ad0d10c86330a256c52129cd1286b1b86dc890313dc911414d8eca11fcad080e3029a176a23dd2470226209a23bc6b30d5a1b5ca294473a9de25fa238d77d0ce910ee9a5843a849344bc124874a88df0f3c77b445d85364674841445b8d5e1ac4318847c887722ec3a641a5834a0794bc14429806217ec0898580884b1824a8c440b88ee0fe636a86ac87db237c0278360876f248c6b64173a9aa013c0b980b5096a034ca364039807213521c6d1c91ea90d6e1f6838c821311f4b4c810886af186432e434f8da61c9c7ab86cb0e950c962c7876102c61b22138c54504e10c4e9fa92f10d590bee072825e85d712b436142cf8e86058c14440c181823862138c5cf171d09769c9977d1be1090e0cd85e70a4e11ec2ef42318a4654b20fed3ff0c75063e48a840b0fd905a6b8782ca82831ae49a48e230d59026e890809a82131b543a740c38e521b5444740758e061c240f68f8680e71d646e7400b9462002a00fc2c905a21aecbc4400d933e1a32005c00b003e0034061807328fe08e40c786bf297a26fc7a68355069e4f141f3870306265262039c0c30016007c00687130d1a471ca3e93310a0a)))) (q (q (ReplayFast.packedGroup 6 0xb34955914280d71c840358cd31dbe33e41e2874b0d8a1f245ae83690646325c19480070e1a27e44fa86811ac601c45ec86bf16be0eec2658d8f05ea25e416692ab158101c6129871d065254dc11096e70ff21fcc30f86210fa61ffc13d827f06ce0d8c180807102a605441df88190025132e38e8253000e1fe43f9889d0ffe0d8c1d9874b16be1b147a38d6487772d7c77b406b992e001c3408d6316ba2db461b87210e3a094c1b6832b000e27e44fa8b650ff21fcc44e91b50ffe29641b3806b07660eec0ab874b0e9a2d8c36285f10c06183433095cb1e8e35443778d650b8a241c81984cb01d21da25b2c36f1b362d9469d4b6d9ab6002c3ae8cf896cb56b49198bd902564b545604b639a9e35125afc0230c912d6e18582532dd654da5abc2851e4e48ca5a4c30b1691143e35d96f12cf2143a5a4c2211c1125f66dd830f170125a633691ba925f08ec119803091af083c46b48b18e1645ac090933c914303e4a7e488584ce3a4a09dc793027509a6134904683d31c84bbe81e9233510e63ae8b4c86674f94348835506a61c84199843b08721c241c4873500124f8c2c08a530c1a46ec23881fa88730ccc38486910e42002421c8735202d0a7e010829e8fbf3aa43b2ceaf0b82395a367c57122e51b2e01095f888170f14205864883134f5c38381888d6b34e421e46a1ab9e5b944ae44b98972343454145579ea25a04985804288e3034406783ce83d307a4238452ba8ee50b4802834b046112e6261848922f9127e1d19422872714ac8b540c181820e4c24f82670eca155c71e449f9cd6155c71d4393910a09d41378fba8663077c0f0919a843b05c425c816b1e6d04d62c8859516e9030606085571f7e3f2472040cd82ae32fa01fd42b05da48ea004c00b072600fc340813500160e4c5a780090bd61c4c39a873f019a308c967963d0a3a147c02c841f09662aa49d7400980160e4c01f87230e2600241a3944b00160e4c39a803f00120d1c9138b4f0e26087400386a11142093210ed2270e46002c38980070d420934bc5892e801f0b0c18f4009826a2d3c1a9833306621c2451893e500160e4c01f87230e261cd4004800f043a1cfc37e92cd0fbe128c25989ed275e526c46981fb1e3603448fb8f3112f9002600583930e6a00fc09a83530666057c198870714624f941b4849f22d219cc33588d3000e002435a91bb12d248f4a158f310d951ad626c92bc80134e5400486b50d762d24aff8f308d9722c41538ec31706055c59a449f80160e4c39a8135169e0d4c383870914623b54003824d0a0a5124a72849f19bd1aae0af95c3003200b425f46a18e4619acaf786ce8cff3de474781631fbd0d36369850e8427020c8aa80d1296904ee8dd86cb2a3504d600583930e6a002c1c9803f169e04fc901834d06921c8c38983690d021a9c35084eb026a1e4c339824d0a0a5e2c55486750d9646ea09ac4eb027e1c8c38986810d4e04ec09a92030016234c7988b490bda4cc4a728aa9259a536c3558213049a19fc257912f1e3625f25a4c505086e19ec1ae492f9d7219d2350cb4f027e002c1c9803f0e460d2438986810d4e480c18f80d726621b3c350933f049922c62d2859916e51a860058393007e13ae340800681af0394939403f807e002c1c980d527da035c1e787330d0e5c4477b449b9f2a38a40b881671c8900fe01f868688bb495c4584325acf23f4416441eb803207aa11ed07b08f908d659781571701040603e8101010508be94692bc831b015c1a487130e6653cc9ae403f80160e4c6768b47164a00fc0c6834d24062d3c09f94f3026a04ec275831f11a6141422e418d807e002c1c98b250e4232346768713031a2d3ca79849b047a489c11a8647068e1934809870b0a0a093411780210d4233cc9558324845f08d4390800b045e4a348ad84a0893753cc39080df0016063418f8b4719da234c2828a3108bb3cc412694c6845f1174497418da7ce08e4383818c807f002c1c987210e261914327803f0692015ca2d9477222e53d201fc00b07262c945a4803e81831d9482e403f8c9e01345a38ced0e42002c060849b11a607dc9f2803f28a246f2060c64f009a2d1c676800b063e2d3c06688d3007f3cc40d5863700160ceca6392af123a08bc5ed80c1040200fa5a7c00b03ed2d26005850529e607da5a3c2f72cde46ea592c00b26292c1e592815716912c06581809f16cd2be6221844101a654c257bc05f00ca3a9a57ad4071ef52af6a0894570e912aee55d84f509ee2ffa55dcbdd17c12ade3ec81088f2313a43c84ab58856027c7974a5b94b62e9a545ca8b16e12ace5278aa289431284a8d4aa38d7e1f1ca3d441787ae2a42058c6bf003608ec20b80b10f8e587a527c6bf0c5208cc32943818702293a548d3a522252a3e2f28b54870b1c34998438187020e12527ca4f17312a2e1be8c4294df1b4c94b94271eae251421c96608417082c8f54a6983ba290a0dad1a7036924a60bf892894cb4a0c1ed4a5b86fa31d2527c37d18d9291e3ae8b4684ef1d64128c27704a22c2213bc223044e2c7a139c00323920ab47ba426984d2384c94e8e5e84d309cc13482771ced20b6aa883f08f67061463142cb8d76291c416821f05a20b2c04c8283036a1ecc98d4a478fe61fec40487b7263606d4141809925b9290e4d391a502b92906aa88a3c943f) (q (ReplayFast.packedGroup 6 0x15c2a28145029207c419783ce86f3162407f8e79049f205c0b892d11ecd03d606980d10196421c07c8f1101fe446c83f82d901ea4244127830383a2075481393931f95093e73c8035011200cc22c80e90f1e09a410780590c9e05c4122834b1ecd03d684380cb01a6034488d907f05b203e478880ff1cf200d402f80890aa600cc22c80e90ace15a48458fcb03aa1e543c78163106209a47b39033041e045c99e908c806703fc73c80332122205c0b88f67019e479a019c0ff01f23c44083908f0606422c019845901a603440658e79223603d401c824f06f24222127c21f0196034c068911b20fe041c847803508b20f7c21987830f1220ac41188551cb2093c204828d0e360d5c9ff94028867032c06980d1223641fc01a80e9116e028c15282a9035641e40fb96d328a500e683f9043007249146ff43798c9e001a07ac0cb01a600cc0688303211603e488d8f11020e423c243848b091e423484483e901ea1de4888803881eb00cc083908f0196034c068911b20fe116442780f509f201aa07ac48701f23c44083908f0066122c84685d108b237ec07a90951fb64042181c03301a637ec2b38e89282100ce083908f01a637ec84980330c224244055908b0606031c221943922e10c0e2b58563107d02ae06780d101a6041c847909320763c4407f8e79006a041483f845906f24234181848709f2123c0559089212a0fa416d843324b244441344433a11e123c844907f054a0ab4154904320f201646f9430386f2423406780d101a6041c847903b1e2203fc73c810520fe131c18182a5055a0aa4821907917164edc84a868f05b61b8c85e930110a50c0e06780d101a6041c847903b1e2203fc73c803500be041483f84c708b203a445b87830f1220ac3bc88551bf200e42808303245a17dc72c843321121954232c64f0d0d0de6083908f020a41fc06780d101a640ec78880ff1cf2131c22c83e309160de491f87830efe20ac40e90330be611921bcc107211e122c22c80e901a20a9415682a9208641e49db868f08ce20f440e8779109637e418585008067041c8479093098e1164019908b01f23c4407f81051cf241fc01a80f7211a122c0088379060244b207bc0ff1cf200d4082907f01ee041c84784c708b203a405584ff225a21341348781116e0a941548b268157041483f808900ca041c84784c701d2034c0678487091e0fbc844907907d20b5423f868f0912485c929878d2162074c055448987d2506c888904287df121c24791fd07d2422207bd09501ee0f821d2c5bd238903de0448065020e423c263845901d2033c16d80f5109622248fc81d70157409c7e5811b02b500e673c82690072410a019c107211e424c2638b6d074a42341f784891e2203dc07d8e7920fe0b6c16a8881212a41e442791fd0ef202ac2528b8b211209a40194489a1262db41d2908d020e423c26384890f12215444083e08913424c5b68b71074a4234083908f098e0f841f7845905b60b54440909520f2213c8fe8779090e37e418088b6874b041c84784c71622213c4268779104620ec3c083a507c3041483f43a5820e423c16c82db05aa421c84a907907c23c441d28a831fc616f42e081ab14c2409a1f0c0f71cf2425422c8107211e0204844803b091200cc1f08eb5081209d43724b1188b2041c84780e909fe122c2448f11211203ec83f82db16212db63378b6581f23c42440c459020e423c07484ff090e161422c8107211e37ec07a90950cd63f6c25696748cdf041c8479093098e116407480d3011219bc7e5806103ae22243ca884b110213fc243848f0916422484685850b7a17e42a9939e8cdf041c8479093098e03a406980d1019603fc9158e7920fe017c33791f92726409a588c081212919be22c8107211e03a442584ff01ea123c84a83a581024222008ce79006a017c83f8089020e423c263845901d20344245837909fe44b415282a9109609a483c91f90022514c81383a5210d1166083908f0cde424422c8b708cdf2d9408380d30cde19ac07f8b108cdf2d940698b6d16e642248a0866f0e912dce083908f08aa2dc607f8e7896db041c8478b6501a625dc2b39089087a115400e91551cf12d96083908f081a422c2238b5d809a42225a2c08121152c9e5c59078962339e4847840d08aa45048444af98d221c8435d96c12dc61b4c95196bd0e9648f42389106953b1c34554488b88e22a7237cc32b044e52341429229141a222c17f836910125b441ed43c18d82454c9cb81f103de1be436883c08f77038c30484a08c031eec300860309412b0639a88d31e612ae667d8a4e953b0cc40fd4a59815a0b424fcc39114c927d653e812b162927ce9d094ad1e2d20662f6870f22a50e3e995838f235d06d609581b512f11da642f91c08dd32bc4a908afc8c4327cc003461f8afa15fc29292908b8b171454e812d185917168af812b1571132e327841a8183030479844118b32472a1dfc5452c1d0b3e0ab8735071a2404167438d95f23bf422096a7005a057c15342cf8e6a403a139c2cf04e60e321ddc01b26990d8e1b1800b0776576c58843bb86fa0dbc59343639dbe1ba45a2435182560d12035c06b251e35a2102d4612465054e09f93d100120d420a8c5190b621c94a1b8c230822081444f406b80d62db461b4071878a2d7c35f874b2ae60eec6c780d105ea) (ReplayFast.packedGroup 6 0x4224040908d012e0fa402c864f2702107c08691631319020601c81ab1e2200440559089010a39e401a907f01de122c2619433018a1e0c371882b212a193c040868721161954936409d80be4b447e5405f807206ac00880ab2112021473c81631ece06dc81381cf0a8a3c4404e8e7900be41fc04480810cb2425482182690ca1027673c8f1109da422c20680db013a1a1c1f486550e82423206dd07f1e22193c325904304d20b4469a4039802202ac84480851cf241fc78880db0dc64254040908b01ea03dc7e581631ece243c13884870c9e00e207bc01122ad03d600880851cf203a6127909081b700440559089010a39e406d807900d5036e00891432126131c0559089010a39e402f907f1e22022427680db081a020484a81f503ee07341e8923481b700d4077974714f61dec3be87f110aa140404f81f707a20c5a064c5ad1dc50316077972d014502ae00880ab08aa020c73c40ab9e22123c1fd84ed007602ac0649337018903260528e7900be03bc0448dfb266e421c06482a526fe1e0422e80db250607340ee878d1f96205c772816305723d9c39f800b28e1036e152937f0efe421c0528dfb03de4a9c06d8ee505ce0ae484a873f2812478427181bb1ece424c84688e1204d036e84380ef0112036a064d337210e029473c805f01de022400880c903563f8c3bf832105a6036e1818888819300445f540c5a10e024c04a80972aba409c83c84b7073226d2055c03b1cf23c4483f80c5104600ec73c907f1e22031424783fb09da02ac04b84b713b503162478783107a213c45b8dff051a0a941549043212a41e41068b8b05ea0a74846868f2ed902ae83f8e7900be123c020808910561de46fc826904ea02ac7b38055018a032484592d100be37ec7e5881701b6476c84a8a53018e0f7429183f323a215ac204834b0c6e26ca06dc1d702aa424c2b38b6281933d9c1ef84c508620ee472c84090e3614b42a98619028a533c9fe81b71f96226481381cf23b60d5a062cf6700be00b40858113022a3f2c81381cf23b64254529908b07be13142188e5908121c6c3af81fd06ad02ae6fd817102c642447e580ab2116036c2b6815f005a047c8b8844081570774bc68e58814b1324263909523c2424a01dc011010500ce044829b07860a9484a80a105ce1f12008c03b212600cc06980cf01a240ec0828f1120fe03147b380ab0f56004415282a906f241e481381d304320a6c0d6810f25f100460558783019e0344069903b1e2203fc73c80350022041c84780e926fe48fc0529089211a121c8e240ab818a3d9c06780d101a640ec78880ff1cf200ec849803308b220ac0b181711f96424408e815f01b6154c84580ab206603d2062c0cf01a2034c81d8f1101fe39e401a80110076424c01987030e121164083908f019637ec08b81a3204e074c06280c9041e0d2c61783dd048a08fc31b864f054a4224247937f2cf61022064c0cf01a2034c81d8f11011203fc73c8035020a41fc083908f0076424c263845901d209a48218df90b6e0ab43bb82db05aa1e0484a9079247e02941f7908c818b041483f80cf01a2034c81d8f1101fe39e422c8107211e015402b8269208642246fc82ad248a4dfa008c03b00661c24083908f0b7a004406290270bb61cf42f280f91e2206b47b380ff020a41fc064805500ae09a482182d121120ab42478afa819300cc2de8011018a409c07c8f11035a3d9c01d8df103561c1c3818dfb24fd03165b283e1006600440d58121019e06841d39079011a47c48438ee50076424c0ec82ff05522dc4083908f0076424c26380330e0e1c0c384845901d237ec037805f006a5dcc777922d04d2423424788b121110046083908f0076424c263803308b203a407c8f11011203fc0828e7920fe017c01a80110c2202ac848908b018a036c7e580c90e2e409c1bc80f70142421c77f877e819300d402f80890f5647d43bc8785019237e418080a081ef03fc73c803323e206dc0b18f6681b704742b6815e818b00ec055908b2126041c84786112122074c0eb9027282e3f2a008c10501fe03e4788803b2126036c062866f0022422c07ac0f72119036e0748107211e116401d9093098e03e478880ff1cf2041483f81bf01b6422401985f90aa603d47e5811d02bd06fe01a887b10f221f43bc878110a237e4050830b0a0503d601d909301a6154c2ac939f2115036e24781bf1fc500ee01d80330e0e1c0c0678dfb01fe39e406d9089134e3f2c40b81631ece15142d940db81ea409c06780d101a640ec7888107211e123c04480ff1cf2017c065911b20fe00ec01987070e061c2422c8dfb134e3f2c0b181cf1ece476c45d8117212a1d1c84382d901b60a9415682a9208641e41078c2f230e0a6c12186ca81b7041c847848f08b2022402f91db212a00cc38180cf0e0e37ec4d38fcb006a036c777908b2ea6423207ac0cf01a2034c81d8f11020e423c24780cb223641fc07f8e7900760de445b877f103a22ec12a85bd01e90de601987070e061c240688dfb054a0aa41bc40f59506423201dc0ff0aa603d48448107211e39e41e7908b1cb220a43c0803b07be18f406980cf01a2032c81d911b1e2209a42478432879f159c2bb881681eb041c84780f5099213145a2909486f34a4c83c40f581ea0de484885691f96013401980cf01a239e40b18f67022e))) (q (ReplayFast.packedGroup 6 0x35ac6998da70a0a13dc74140afa9862dd4652806d2bda109c69980790c4a0cec06a8be50e76498c565814722aa04ac710406da98602bca61918901aa2f940368a8f0016311c0748da50d7618ac5ba8ca5065223443f988390cee1b4c40482f119b101b66998da716ea4624a61800b188e35ac28284f70d02368420d806d044a41b491380791d7903a65ba91892986002c6238ca52dba02ba06ec6bb07f1035665280d51b4e02ac6238b7506160db4a9b822116b61fe46d187d30fca18ac13d897104960a0c94b8a6f22d2251206dc37500090356a618ca50156311c6d28da716ea0db4a9b8b5b0ff2368c4489419015f1a046d040ab93b2002c68040a583be5b1a042cb1704462eba02dc5ed29e6016c98291352c32285c21281f101ce1b0c342408186424a949ac405b8d820204380805b29162d6202dc08500b61b04a7986b901021ce4554800b04821c04124851b0a421c2438285ed03e207bc68b85b501ba0294a568f3120261dac2eb8972814b02943a586db2cdd029695289bd05ed021604286c3137a02940f881ef20a502962f680810a361b040058d1700b653cc12087010a4228c45ac8093958209a2042c5ed0102146c36086b90e722aa40058d1700b653cc1208701049214a429087090e0a2d1c26687bb295a057480980af010a07c42ee876b03964d1c5ac812706d21cd479880c101b603a404987591b6e206c6294093815632c4b6e8c58810b1c042e985d70e920b84250405b8d8253cc35c80810e722aa400582410e020924384870500b6024c0ca85d30bae1d2404281f1256e1b6c26e8b47096e52b4057901280b7020438081f10d821774143874d0c121ae41fa85f10e961ce4554800b0a3653cc12082490a4217b468b934701ce1b6c1b482f905de290c4f980af0ed6016c25b812709da02942c480d501de03ce58d8759163d03be2d3833e81ab1fec3b7888702f2185411a40a5814a169c97586e915fd02969758af0810307c4040409d84c61c9c86140818bda585c2128a170d724a940739633013a0294b1b91bb0e42180417c8d8f268e0e2404080d501de1cd42a488d281df1cd479840e984ee48e206dcd950b4236d206ac5ed009201f48a48973039600745d640c5aee25c5438a40ab9b8a16546f140a58bda285c2129617254a039cb1986cc813b0274042d4f3010a26845de409d8bda285c212961701ce4a94b1986b90d821ce4a7991bb0e422a7430086c522624d1c1c48a69013a2e6c051c759172102761b486b90d82027458b8a5f16362c345788b0f0b2a0a140ab87351fbd027636085a723da1ae4113833d0ff22244453809d122e500c5cf409da2522cfa042c6b90d821ce4a79869116162e945ce8b2115521be45a14081a9e617b412080b30d824e3414891370dfa4e2c2368425137e4a9c37b82cc80cb50a4973403b8b7a1212019c5850af900463229476800b0044002908f00665e2c0fa4033800a423c0198f11007639e401a80eb002206ac286850501ca130426c84d709ba121c2f6908b211a028c1f1877f103a119c3478985053e20640c14039828e050c08c8548806700148478039095e00cc0e38dfb0e7d00e60028505211d00ce00881f500fa00e473c4005800a00cc03e8e78806700cc00881f50066001401cc1df03ba3f2c0fb816307b64db47b340338066422c2628065000a13b40088dfb0356070c0dc81c71ece409c08780391cf21034079816302e23f2c84881dd03f60214040908907be5df4849809d210e0294bc6842e814b022c414882b0f5248548f2818b05a642542e0903b09c6423204ec1c703ba00dc39f905902c2154c2b785650c7a09a4028864d24f24c22042c1d32efa424a040c3d11cf203cc6fd873f00a6004495084b3208651e4a0582bf20fe09a4b3e9078807301f40024033800a01f400284ed002237ec73c803300723d9c26f91d90d82020440b803d094e1cfa040c04f038628b40059180807b476402781c309be4b0c2a188c9189a4cca01cc0391cf100ce0028dfb00663d9c01cc16302e23f2c84881dd25e500ce7af84de800b37ec055908900663f2c00280d501c6020473c881702c63d9c02b854500720f9c9cf8b8f22ea10fc2b1862308d251dc1df40398156422401980811f9600140ed902703be421c0f090930072035405280e31e2203bc276908b081a156401e908d07d22d8ca35868f1ade41e435493aa810302ac5ae403d8916101a002c033015642240088005102e021473c4005807200cc7e58dfb002202ac844804d1cf2058c7b39337210e07540308f1101de07d40d581b72812409c088803d2126131c00290f7211a41e435182e905720a7a01ec0ef011200444bb908b098a43dc83c82e911520a2c84a908d05ce1f14a19403383ba05840ee801102b6479c00c8f67006615b48488171229239e2019cf1103ba479c7b3803d2726409c0d6803902b6009405280190aa603bc276801121160194019908d2dfa4524206403383ba479c7b3803d2726409c0d6815b021600b400c802b0022020484381d121ee41e41749139006502060ee815b004a0bb4746872913c500e605590890022021473c803901d1017eb8e89b2807300440559089010a13b402f8fcb03ba00e4979840c807300e40d58f11002202ac84480851cf200d483f8081208609a495992452e8d020604e80390156) (q (ReplayFast.packedGroup 6 0x226430e86c70e3a0cb445188c104ee56441938283075105be02580ab18ca1afc0b7936b187905be02580ab18ca1afc95f8c5d08c605ba159c0ab18ca304c34082b282df02ac6328c130d02319c3218b1a8157304c31b861b134231b4386816f18a602ac16d8c3d0e4232340ab8c3313de14141ff859913fe4064803806f0e6a1d4412c42db85b6012a055cc53060230f4629806d0a261c7c18b804b151e31742c88157015621942ae85f1070a1c843a68aa12ae60ecc7758276815701b4025885901562524550430180da186c2c8894685670acc58d416f934231b430d863718660c0461e89ef0a0a0ffc51c8893106e2124181806d0836420452b845f02de0d72181cc3d0b6221fc9dc8c5c86031c340258a8f18ba0b6cafe40ab90b221bc055404b86060c0402583218c4a1a1a18bca1f18d5012e58d8c33176231ac185830318ce0c04ac98c6d00960c8491c86b70f8e0c4c18b87351826109c026825300f239dc742842308990c5e180804b064248e42138317000a0dd4609431786060c5c633404b8606319c1808241100a1adc32d820b0682108c0258c1304a6193c3f64341976231ac185830318ce304c913825300f239da190c30306020d0419084270d0d0d061818c6718263f449bb825300f2397a190cbb118d60c2c1818c6720820c5e1298c128607564c6368c330d0231ac58d8bb10616304c58d837500f22c6c1808bb118ca48e414087d1111a32144a78c3d1d1601b2180d59318da0c048188c25176231ac58d830b14be25d4181934506d230cc03c868118ca48e47e7893a86070c04ac98c6d176231ac58d8a5f04ee280c822430186022ec46358b1b14be319c30e830304ee17f4452889b2b96304a181d59318da40c461280210e42406ca1081db01a207d2180cb1b18d6297cac98c6d17621b143638c670e4e1a043a58c65140609dc1e28a1e823f047c60940af8da61c9c7fd80ae85cf07c40f086da8567573c633419ba9824c1c0cd8f0105660eb2157c6250d6e007420c921125a61f1ca29847701ca11f20e8c2270c360cac14292312632272c3fc87f3008a1f94453880911fa0abc34a8699263603b40d6848d05ce133c0e887cc85db2f8c3ac8cc1042a0db45ad863b05d2173c5a488bf05da3d5a17cc7290e22487417ad7151d6d0bb65f1821505d2173c19586910e4e2a5c17683b30e8e330417a8801237e36f4376970905f21fcc40495fb073622fc141862b05e21ae44888fb30e722b3a17cc2152a6e2e6217ac21505d2173c19587f5101631fcafd839b1bb622fc1418e0285db085454b8de717c60ba42e787270e961b4c45f8b4917310a2e14588db0f210ba63ab87191d910b8648b869d2bf5040e03e8083009a040a169c30b0442443cab2428d844a19044dc834084f718c406dc25301b509de14682770d0241bc665800b183633946748b3d04f609da154cf8b0e6a3ea2148c7351d2109de14682a90522306c6718cd119d209dc1698bc5044e1eb43e88b3d00f2249a169cc1b05a6089459e42d398361c34169889310be0b5416dc5e922a50b56036840112b10b4ea46864119ce1004b77806c857308941878281258a1f42154ccd119c633541488c1b18ee2cf414fc3ff044a542c468429180160a72146c29f19d109ee14f827b0caa0a44668427b98ee0db45ad8bc50d7e094c9878cd100f209ec03681310b4a5c5c10f902306da0fec3e386a119cd09ee392828d0b6214649ef804d04f50a466728c7719ba0a442158599059d0a7e3a98cea853b41bc66542918522337463b815704ee466cb4191bb018e33447f6842b19ca1a043698ce319ce5b7459e4291a61e09dc63b8cdd02ae0eccb3691bf1002200c446886905223374a8d8cd1018e3fb42158ce50d025b0424b8ce2852331dc66e871f0be245442c4855f0aba3344377842b19ca1a04671893916790a365179203167a334403c828d0a321c9413d428d98ee3374a6793fa84f75b0c66a8c77167a3344388868119ca33a4282825309ee594c741427786de31da138c27315f9093e6958ccd179e2d2461542438da22aaa111c32906de055c19f87fb0ede05e210cc2150d221c443ac8dc70432364466481fd2b4e0dbc30b846310ca2bbc45f87f50bd64d9ca8394590d6e34546f442198eb2371c10a87110bd2454c5f18cc92b4e0dbc30b886515de1fd4a798c7f1bd10856348959683fb56ecad341df82562ba20ecd3db0211075e272943a83a74d5c8a84039a17e1af4a7984130c8e15447ee8038839b0e2c5a38004837f195434341bd88560b3a0d1caed15be118c563419580aa5a820c8c6270ca5062e38788b483072ea45868af3044e2cc208ac69102290516a6795c30321047e1ba8b1a823313d410a411593d630644f58b2106de2ce2087c12d0256303a086cc1704a62c7a080c603233503de438880d073d02be38786d30d863d5c39380ae81d30f145af40d5809e04540de8142815f1adc70183f72d7a1f9c2cb85712871020693e8080815714542ff4033ad7600ca036cb75194a02ac623836d065201b46d180af29b23682057d189015e002c62340af81aa2f9435f8ca516ea01b4af68d3300f202bc55c826101d203d69138100815f2dd4652836d01aa2f940578da500da368c40c8acb02561a846d340af96ea329403695ed084e34cc03c80af01d2013491387c681d3) (ReplayFast.packedGroup 6 0x2e5c02181270eaa2e9c59b895d0ff61edc0d7814702fe0cb459b872100f62a240218341163e2e5c9b08617170a59a42d88519171a227c0c28585168206241e28d93237619aca10407b865a0dcc1ad837301de2d0403d883917420f141a08b1f166e0ca4390870d008617ac09e93672652516435b930316122e6c0c982270c3249042d88a0680f70dcc0778b41078a46ec49993450e4255cc0218341004226fc3838335066e07449cd816f26ce01ec0f881ef237a22a4164416f8682010c0778b4106e624cc0108721137e1c1c19b81d117361c245d1957302de2dbc5be94b70c7256847dc8b8c83a34b5435f942d2c1e194a077cb9708722cdc1a08b1f072a05bc0218127172e0dbc07787f30ffe1d545d3870d03a227745c2872506b64d9c2f595632cfe192caa141d1972e0e541a08b1f0086049c1b780ef0eaa2e9c38687f9114e05bc5b783b306b64d9c8dd85eb0d8a07445849459133e2e8c5cd8d9d08c62e342398b850b2a088a0e8c39506822c7c021812706de03bc1d987f9112205bc5b781d117461adc9978b9b174243bc3eb41d187662e5c1ca8341163e010c093836f01de1d545d3919b0be246ec36287f310c61fe4453816f16de1a3c5ab82850dde44ac8d08b8d08e62e120b7c043024e0d0458f8b970bda05bc5a08b3706de03bc3fc87f3114e20243aa8ba70eba2d3498f81d117462df41ab83b3070a53cc8dd8b0912362e6a1abc341163e4c7c5d1832b2bf64d8458441d1972e1d545d3852d06b505be55494f30e1a2e6c4d08ba680870744196816f00864a045d38721078a55cc191c8cb0e9507461ae80430bd657a41b9404386e62a240b7835d0e220d0458f8933166e0cb40e887250b6257a46fb93df23a61cf45b78979036a1fec04c809f0f6e2c240cb817f2b2a4634191860d066a0cdc953804305a107461a08b1f172e185c5c2416f972e07445b79281174e0d741ab8b8d27de01ac27a850527ee2e1459b825d02de055c1bcc7351fe10d5e1ab8b9706ba4a045d38b4106f22a242f595e9170a16f41a08b1f06561d745a68b372b4e21ac3b891bf03de0eccaf9437986822c7c1ab93e883a32d0459b9281174e05bc1bc835d0fb22e6c2f48b3702de57a45c28341163e1c445cb8931125a0e640ab86171512454c64693671612094479a81d125c90e665cd835d0bd22cdc0b78341163e1c042d48b5507f609443cb4379843e0d742f4834125022e9c59b8b1f2a0e1fcc431837908262d54120437986ba57a45c28b9725fe569c5c6435d86ba0dce9408ba686b72cdc5be8341163e2e5c2d0877306b62e121aec35d170a2df45cb806b0b3a0d0458f8721166e32342d9964286bb0d5c5be8341163e04c40358b970eba2d341ae9177257a0dcc5c681010c060f547c786131f150dce1a08b1f172e56bc59b435d96fa2e5c3ae8b4d0b3a2cdc1adc341163e0ca41ab8b7d02622e5cad79023171a0fec02d855a86af05bc59b4341972e002c21c432d8d3e2d32192d2030d0e1a9c412822f12290c5e1b68b5a86273f0c1924303809a25ca180c7870a0d0bf608382fc85e3073c38b42dbab2631d20f2c1e5093d0ace08383ea84fb016450241bf826614540c28a0b29264f620d2c36f166d065e09581ae82df0dcc1b78b4d00162c7a08fc197297e2dd4195811f0dd252fc0b794bf148e2cac30b8a7d0e7653cc5bd86f916ed047ea5f811f032f52fc3eb859916ea2d8427a875516fe154c2d98b2b02ae1c8464685052031047e5ba811f02df1d545bf411f96ea2cac30b838514f903dea79800681bb58140cb954a8163167c03640ab98d60c5c02580ab14be1aec058880f01ba319c315816f0e4620e436982770a1e495417840dd837e1d4c63680ab14be012c2138b1b1826094c08f80050162217439a80dd151e1cecb778c5d154201b4840972281bb2c6c61980790156297c312804b187a14144f790a71d0642049089154816305bc18b80ab14be012c06e96ef00da1cec5508a8f18ba155444e86bb0e42304c1598c650c4a1a0407480b11636319c2138277034a30cc38e8253030a495407b885b05b6087c327902904fa40ac89f849d1ca61ab422586c50cc109f644e87d3088e115433086e304f90b6e31286bb0f8e0fec18984ab270e113449142b3809602ac52f80dd2dde01b4547855511220acc2008c328567012c35d831712ea19044c4821f18ce19dc3698f9f00ca129c9c240dd809602ac52f884711221aec61e80dd18ca30cc90290ef08c23e7c63340dd80960c5c0558a5f01d22c6c3408c670c4a1c8461e870d108e1aec4ba8c3313de14141599367220a304c213806d1572094c1fe909d149a0c4c8c9864f08c20ce4b0e938701ba1c2c1ad92b7089a158448e42b38a0a30f44f78c3300960c5c0558a5f01d21a0463386250e421554386876d108e20d435d89750566178c0368ab907fa293424c846101321ab436286d70dce242417f80cf05a208ec8098f172e5217843018c5323d2447a159caa11866012c18b80e916361c842aa8c5d0bde0abc8aa807904ee06940c28e5a815702ac0b7c75318d902ae0558c6502de012c16d8ab9187a01b43878c13062e1a041598c6704c230cc4f7850516362264321825307fa2164231909d232e31748c98645134a314a16dc16f00da0c5c0558c651826012c5478c5d1636145434082b318ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2f445da825301ee1fcc3fd830710be1bbc5eb85a12a7103de8a881310d0e0da49198bc301ee2f3c282802117ae55a421385a1214d0c1e194871d0ffe225ca9183670cbe14440a787ae85f73dbc0018f6b23f63da2177d55d02ed0a66ae389348523044c77d9476821b4544148865507122d1c34380ab0caa53cc0a890810eb2043414c8c40857b3f3433e429980d6141427a90a6852319545a3915107123044129865522a20e2462c868716c653cc61d84f70522192c518822f2d4e0c52148d367035e1414853427b82ae09b62158599071a403ca678fa284733d747b184531ec108de129836d000908be515866908ae114484d421d8882110c01782fa83f7089425d86f12e2d07a6416843c831f310c6bf93e919ad063648a800682e708845f74153a46609da09dca4102e503be9f78ade81bf252c0fe85c30b1d035ea1f92fb153102f67988069043a02f40b392fc80d301a42bd827504de3d4a05ec21d299900fe33593212a35003e20d84f080131a44004873501de02f40048691007e035c340800700160d4400780791c86037c2d88331243e07dc75594db02a613ec27a834081bf1a4401f80090b6602f40058681000e1c84389818d0aa602f4348803f01ae002c1a880ef0d02001c03c8e4301be001432a800f02763aac27784fd22f6222c751413b801608ba077c07b001d02f6005800f0eb202f206fc0ef0d21035e9139203066502f602183750706321a01fc03f0d0d01d603a826d2a9101d63e08004807f1c4c5a7803f0c9e192ca048354807f002c5a7869100121c8406f85b329e614145618351168e52f401f80750df500fe881839f27ea00fc35b87c7065e11da03ac31f09aa13c41c38915031e1fb419692b5061a2bca01fc69128263b64250400f80161a4401f8b47001e035c004403f80121a4439a8009001e04ec0058b4b017a003c348800b169600fc0038079001204ec6418375000a0d4468889cf0e421c4c9138e4302ae0d7c6838ea30b6201b42008ea5064a196402c944b08e2425c03a86da82771a440058b2501df04ec524916e81af2d2c6418d13019b0dd41298735000900fe348868100121a4439a800f00162d2c641827b1a25003e00485890d220f4414c8277001e033418f80d7047252e401f868123760bbc6c7934f0f8e26ec1fd925d0a820a0c1aa806d024e14d442b8809076a41ca066c691019a2d1c1e88009053207a400780ef0e421c4c198967703ee07ec946921f0cea53cc068847101f211bc1ac86b70c4a0af4a60918506ba158493b8735238a13c41b1896d192103363488681001f00243488735053203bc1e886910d0e003c09d80bd8666480c22e8268801f03bc348800700f20e0c14c83d10012489c05e85b103d2390c0078e91061e03344be400f8d22035c92b800f257e0d7205ec6910d0e00242d9922701de001c03c838305320f442c481e9017a117414840bd80da087c348800707a21c8418782bd1bb202f457c82371d4a378c96f89d52c82373214cc32f27da0a6418395f722de0d1c343434984a632721a3c0090e261934323873f0fc24dca183cb2500110af6187830717fd0a6619780090d221c4c15e8681126e1cd414c42bd8d2200241e881f70042134c348832f001207140db873529060ebc15e916e864b1a4434087350e421c4c0c6c32f064a57da09ec519113d00260c6869122a200241d389f114620e2439087130d02001c09e8333068e512c1a9822f06b504f63488681000e4544004838914620d2409e8353045e09321a9c71328821a443c5866b0d9e546a0c6c69122a200241d389f107121a1c1d4833108ba07ec06880f906b20ee43e38fd5031a4f8c1a943b98d2245441c48721004211ba1d4c69122a20d1c3238ed50fc10e9e3489151071207da1cfc6910e421c4c76c976a873737dc2ab93de86bb1c8436f435ba62a09321a8c69122a207a423d95f680bb327402e8cb919220d6c1a8405d9922327419d8681197e14145978cbb09ee0df403c835d00ba054428c8ab102560e647189551113e294c32d86c91da10e66026920327bd0dce7669203055101766488b2f00f232a482f8599222a0174766435d8e4a1ccc654859921e50d461ff8641112a1ff41b98ab106ba0d421b9c399193a0dcc03684030c82224c42f82d519210dce31b8687197e17ac1cc8c9d06e618dc3918c910f9e141427b8ca9165e28c42cc95be87330dcc3868aa9261e0e6465d87230e6e0da4506873b19790e6698783730c32281a1b9cb2f192201e41ae83990e6a0dca1ccc58921fa1e7c0be43738e421c34093813100da474c6488c8d06e609dc55487c9193a141465f8f0709ee46ac832437399220cac1ae8797141a0ffc65e873b19390d761be8b2e82a716c40a9435b844a2cba1abc759015504f6392871306921a9c09e88070d0d0d0665081571aed0b7606980d90daa0192118c027002e08fa111c13303f308941a282dd0ed21fea0e8c75900d905d631281750462196a0d7c5ab0b4a01b20d2c9f5025a04c453b41939e620d3c2288e7b110a399a0b7cecd2032058c154401180ae55440a180112a8504f6380851900121cda077c75b008501ee3ac8043966e0dcc0778b0900f62a240218341163e2e5c0a3861712f206d45c287f9013e16c428c889116de07e446189f7173503be1a08b1f034a0d0458f807b1512) (q (ReplayFast.packedGroup 6 0x3b494881270e4a00648aa8f3102d60a24546416b8a4a00b400c832d27bd03b6384811d2e2a03b480b4167875e035e4a183ac816f049c3929151071202dc5468f1b02ce1d0a05bc51927be160c7de8580816b049c8a8838904ca37f41308fc304c63f4400d802b005e034407080e522aa02d40ad8313294a09cc5464041968e010205ac0b50fba02da020c2b30e4a02e48a883890e1a05ac02080d705f60d4480b8583023a07521a8c52525220d542bf42fba2a21c941c4835b14620d4206bd15107b2035a148c3d922a1082629292ee81af45441c4872514621c3406b87252286187a0eac1d5202d035e1ad8069019e035c0ad8525023a075698e8fcc81af01a400185830e12146409c80d7020e09bc7158e2d1c66101471841398c9e512a020c2b30e4a02e48a8838901c60d4c02040e3aaa2051c21f95d50a3204e2020c0b90566038c39280410ae6018c8a8820903aa1c34948802b005a047438586870c8e2a8c03483d328dd08269488389005a4e8c21f927d00d1075600c801d01db561c0ad406383ba4ab2020c2b30172038c9ef816b00c645441c4836907a20f541ec849b00d2035c16c826f1c66386c1af81d500820144a9788a124920a945478ef3041206bc8408c91191652746474041a7ea38bc715800301da01042468291100a4d6c25b8e3108a63222148c2a5245a3bbc26092bd1c61038e392915107121c348a083e701b2038c272829105f6056c2c085190cb20d461ec806885f714942c0811d25b23f12148c3bb00ae10a20b5c2b30e4a02e48a883890e1a0bec1a883e702d60a44b59416ba2a201340b54351a2a20134392838906b605ae7108f7102d63cdc1ec929100d2193c7e242fb85661c9405c915107120d4417d835b1c423dc41ac816b1e6e077496d435b827a051a1acc7251ed23dc47b78f6b080a000c30f835581f2450a17dd37700fa480c91392251eca000c17d82ad1ea50d461a8835381064554069973086a34fd41a8935b087e57540718353028e479cb3843539ed238847b88f6f1eda3dcc0b586111e6e12e49c985c11e9d0d4601695511c423dc40b592911e6d0cbe2208efd27e50cb67c48645097d0ace5b182b3017245441c48079065e0ccc1298a31065a0d1e7428167120238f21a0c0ab02562b52199cc1102562aba197cb6300f20acc05c915107120da4518832f2aa211041dd82610666094c6088ca90b5640843cf83d90fea558479843338776051c5b1870d045e3a1439994b30b56004472f80ab217e47ca197c0791c6616ac65482531c420cb67308262864b3dbc7b884531ed10ace5b180b922a20e241b48ad918ae32b44bc812b0ff61dbc8108db681730acc05c430980f2001a183c24d000d0ace8a883d505de2082128c16b02e23cd20b7ce731cde1b8c731410da52204749e540b9817204340b7915106d20664343815104a201ac6628dad1b1a16948524251817204343438151033205bc3ac8250851b13ec50c4251a2a20da46c18d570a0a01b427b8079026206bc1b94199a9e61a1a0b7d15107120da41288c71186a1a1c03c815118961694a798c3f09ee0ff422f8833108a216452689230a5e14d42308c5f0a22049c30285e70bbe06640ad8a310a0a05ba128d15107121a04146806b18de01e412894650836313c3cd85a514623afa128d151071231bc035870d04a20a662d580aa84a328c4998824104a239c2146d15107120d5a0b9c32905a504365b191510712043439d8a3102ea1b0435e824100f20a342d58e7102e6021462a4173844a05ca146c0ab195236e4b6e8db482eb17b4982410d817245441c4810d0d024544518850516c60e241b4814502cb01e40b28dbb015636d46b883ff09ee3b34726816719520ca414641658b563b3427d84f51aed04362828b6306d2315c6e18cad1ae61a1c6db8079065213dc2d582d31d9a2fc435f80f48173195405c8b630d0e01e408680b916c6195440c86bf26ce03d44698ab90a0a09847668e8504a60464654410da2a2195434394f301722d8c086807906d214140b28bed157616ac19241658442059412987a12a6d05966588759195103de2d583728173043432a915107121c943438151060e03dc0ba94f3017252dc44f81ef2baa479c2c040b9a2a21c3432a87252ca61a1c0a8838907aa0f640f781f102ca0a640ad89ad0032464c9d180b90f8e01a479889ed051305c4144429983e207bc8a883d50e4a0e2438690010b06160438593892baa241c010971482eb043418380f70caa4544392868702a20e2438285250a4253cc0ba8299065a0f541ec8021056658440b282ef065e0c241308fc3003633eca4043098936035c185830900d601e40d78e5d1d0a3b3476588d51c9d0cbe32a87250d0e1c3429581491fd2006c15092ea865b14940f7815a82eb1954343870902ea1adca7985210a461c1439281ef03e2187cb2f89070d590c1e8a883d90caa454439286871032054455c83890e1a407419683070c4a008c38597150672196c08e8396865b1afc2918525125e296401843078caa1c94343899f0e1a0c1c2c081ef0d7e056c08e870b0c8e071c16843078caa1c94343899f1032054455c870d0c1601c417981c7279903de07b86550d0e0544183913c864b0594766430780f2454434383690b4a04c4a79850515760dca07bc65522a21c94343815106d2) (ReplayFast.packedGroup 6 0xe241b4806d150201742828437073204ac4ae83290ff21fcc423880910fe2e2407b83fb27be038c12640f796ce248424c8491277202645808461172a102c9918277050646ca05cc08522a20da40368a8100ba2d9c5c8812b12ba1fe4448884700861f5c569868707fe481439e8a4b08c23e7c5ca408595022cbc5b389790ff6217c3eb83fd12b1020e0338041010a020c8a880b906d22cbc194855b1712145434b87d6817301b4a32868102a1020e04280670082020c8a8873b06d22e445978b95065257741c28b02810b010403d40678082019a041c6810331019e8a8838901e5010605c804100ce020c518808481db387c7b1810d04a102168a883890e461a0438680851f9a03b405ac66b016903b680b87090a3204e400380b7a9960932042c0850cc602d691b9388810b45441c480ab010a1c8c340870d016a001c03c85ab1c66082480b8519051e13eca658ecc816b4544042870d0ce604340384085a2a21c8c3408389028e04f4b518673000e45441c4829922a20f64798408380ce010434080b9010a001c05a80b726ee0134041920322aa489c91280d1003608e48fb832504ce3e0c7be84531f0102de3918681000e45447cb83890e1a02dc4bf80ed0a32160407b810f00f25a7402b804f1186597c28287611b16360424094de821f51dc60f40f78e4614642c186730d024544386839b00e103b605a8681000e45441c4814700f206bc71940b7a2a20e2439180b5016e051c340870d07b24a4473085251f9a430c03440b78e461a04968915107121d9c2f493df2d0210ea05ac7230d0245447cb8389024e2b346fb93df0a320e6420f9681202e0164339843b00e102160208067017203b4391868122a23e5c3868389010a02d405b8369012a03dca9a8fcd044a28c41ea9291021e58d47598e470fa20d7c13f410fa2a20e243918681010a02d438680b70b8a10048a883890e46021405a870d0d0202dc0e840f7a2a20e241128369012a0ca41698a8d1462171473883d901f639a422980f7020e39ba07dc41b0842014c15b40f788a61124737846b1cd503b651880b90082019c05a91510e46089404283890e1a1a0405b81471f2e387c71995351c5603b4796800681db45441c4870d0e461a0404280b5016e051c112836921fa1f44140866b0dc238da05bc22506d20e6405b8127027a5a8c87e866b0fa20a0417f80ed0a0a05ba05bc5191f2e37dc9ef84bf07f65a0428280590c82405c73788950cd61f5473986e3050102d6042822522a21c8c7cb868107121c3403580b50a320e6405b81271bee4f7c9f784bf00a65a0428280591c0a405c7388e6f0b0a39b409585ab09162b1205bc06b044a0da487e879f01da02dc1ff90211b0d03b628c8df70bd204f47a580bd8cca5a7205bc399016e5a8c0088e68816f0e6c70f40b5a2a201ac1c4828f22a20da411290fd0f3e40841a287fb10be0b52042c6810611019e5b1807900ce02dc04280410d0202e48a8838906d202d412082251462387c095833315b605cc54940b5816a2d5405c8067016e1c3405a945916c645441c48369017a186cb6e8333097502f6657829f1ae902d604280410d0245441c483690e7a03d405a86ab01d902d68a880410e461cf407a80b7010a019c34080b907120da405a8b63025638cc25d81fb0b4a186c125834d1b2d02de033804116c61a0405c915106d22b5c655812b016d0216033804116c61a0405c915107120da4aa88147010a151caa18079017a32ac6df832905a62d545f740bda2a20da402087230d02019c093808507f60e245b180b9028e151caa8954300ae050c03c8117245e5a8c90194cf0e1a089487e950d1c761f445aa947722e20f541ec827f1772199c1af8192810b454405c80410d025a8c90183892aa22d8c05e8079010902f68a880b90082049c0338b630d020da41128ad7195602de4bc87fb0ede40846da40859ce239a422484531cd64c4c737406780822d8c34080b922a20e241b48c5518b201e403394cf2aa2051c90196a3016e03b405e8085175e0c2c1ec8e6281db2d8c2f4850502c902f68a8838927f231442aa8a5f16aa30ec2418d1e816f454405c80410d02019cb5192030712051caa88c5516c601e42a39543053245441c48e7116aa0212033c06700822d8c8a8838900f21a0462a80b7188a16942008e33009a3e7205bc06716c645441c4807906d202dc02682991c6502de5b18c150a0a02ac21a80f680cf28c48a880410d02049c1c480b9153e04b462286ab16c601e460880b7068e0f5403385ab068102de020866d115a454205aca9f15aa2abc5648a3715ad01c61ec80bc80c74e4c45c857e808302e48a883890e1a0acc3928041024e02d4031922708ca4f7c33c85c5012a094c18a822f09b24d6c457880500e226c204ac10f155a04c454d40638e4a454404a80ed00c60f4c07d8319058a1a1c05b87c71ded02de909930480c702dc0318094816f025403e80b5016d03b604a807d016a049c14880bd2a5e00649484095a2a20f6404a89e70d0d025605a8127012a28c405e40b7824e02f204ad2910e1a45441c48725016a02dc0769393012a00ac00c802d023a552c19092b881db049c076929100560064016852502d60a6c1509155151a17140728f31087e1c2c1a7862508a211245668fc5157d02de05a872522a20e2405b939302ce))) (q (ReplayFast.packedGroup 6 0x1a43408733002601042a99151191a466c6768b4707a60302034c0130082154c8a883890e1a01a43908c8d2ae6466c33b951b07a62d1c36a80c5018101a6009915107120da48cd951b07a61e4c0348acd012a2a9c11296da80bb00048a883890e1a17b455494f300ba2a3c05983d9275e3f34960405da2a20e24009805329e60da402080010e1a2aa42a9814500ba01dc120813100da16547e3815707b22edc4a08ca680ef0884112879c80bb09042a9805d11a63d8a02ec221044a5c0c5d5940117cd000602991510712051ca79870d00ba17b40208553299e004c469920316aa0004901807680bb051ca1693312745014e8a8838900ba014c1dd808311de015485f4083a2a20e2402e8053077601042a994cf0bd2278446796a300cd01de1108ba927f61f6a033c0130082154c8a883d91cc245dc8fb843d0181018e8b49313096d014e2f4854b22a21544209838916aa090402085532b862784009806300a62ea47b18fc702c639c202ec70d15520174611924b0f4612cc89a405d80ba17a40208553028a53cc4f0801300c74fec003405da9e645442f489e1002601041c4805326c209045d4800080a716642ca8c90806f0ca438f8840800345440d5801307aa0f640e181b720d23cc48308f0f204a59e4000905680270104031803700a6454405c9361017a049c009804107120da413c805d0652185c4ae8b890fe6145c3ff8e152b5646fa02ec157163202acad3895b02f100de03380b927de014c1528013006e4544020838907a201740ab8f4907aa0f6409593611ffe3f9c47f890316320b643eb8a311c9e01dc04181ad03023c0c8ee85d5098249bc1534083929602aa02ed151008202e40098389161a04ac02e8b3100a64d845948f4902aa4fbc59682a506d20f443eb83ff1f3a013471983d507b201dc8e7849b1f060b641de831080bb154c05d4053802602e48a880410aa60e24041890100a62c34095805d01771a0459987d7065e4a22029d1510082154c01b80b90026020c480838902ae03b47a4812b07b23f9c07b8f03017654bc0298c1481ef027c1568b131f8e26a412040ed95e2037e30b8b028107004c8a880410712020c0ab80df09a22bc206fd151071201042a994cf006e0eec459808302ae3f1c1ec91d91e060ab47f34083a2a20e245868127006e0da402080b90026154ca6783bb2aa222cc0418183068a1fe44488af316624764787809f165252347458b348107049c2a98681217e1f5c22082df01062ca45798ab51665020e2a9815704f62c147814013806e45440208553071229e40ab8013024e533c1dd80df11663f1c492868101062a1206fc03722a22a040208a7900260e240938a7701724d8405e8a7f0a2e17cc70a40bda2a20e2401b955101721c342f18c1f0a364fe4a2c819f0299004e8a88037071229dc53c8329008202e49f78a7f017a04bc0948a8102ae1c7c47288e30aa60da4ad380df03fa21ac1f28771237e0d9c17182070026478c12b86550cae0b3c3eb40bda7de29fc53c81570aa63d24b418fab0be62a0205cc03722a201042a98389028e069409a80b914f229dc5408a7d02ae46c47a485f1249902e60209151026a0e2401b81a5028e0da405c80bd16562544a5f952110c22c8c19387b907aa559c0cb40bd8c2e1dcc03640b98aa62c340ab89011e91019e0208553120100de020803700c716643eb40378082154c0318681006e051451887d726ce010c03381570459019e727838d201e112c3259008806f018c340803722a201041c480b900ce2c3458e8b1502ae154c3eb83fd071a10ac884900f2326057a033c06722a202f459d804107120da408f40bd8e1a454405e812701da4544020855307aa03c60f795f281db0f540cd40bd80c61a040338b790082154c5a980bc80cf454402080630d02154c1b481312a420ca45998067017b09b43eb40b980c61a0401b91510082154c1c48b1316522dac5b08131010709ec3eb406780ce0102031d151071200dc02083d107aa0f640f880830082154c8a883d10e1a0f541ec890100c60a940d58fff1fce0b6405c8fc7244e393ca0290d71e0502e616c81ab24e23c0c03e81c303724aac15f8e4f1f6e03c433f40838aa624040d5824100ce3f1c7ff8fe705b249c478181c7038651e42a8867b2011019e2a9806380f608d201bd1510082154c1c4870d07a21cec2f6814529e64cc4982804307aa0f64010803702ae2c345988b3516461be45794037848206ac7e38fff1fce48e416c92711e0601f40e181b9095e12cc2548e4f00ba3edc15390191f6a00dc77884f280bb09047a48f6302ae060a020c0410086010402e8759170101768a880410712019c041805d017237dc02181d122a2018c3eb838900ba02e46fb81a506d2028c2f285a5008602d4886822c816b1d645c440a38d7a4c12031c06300861f5c05a8401014502d68a880430712017405c8df703a1018e03191510712017405c8df7034a3e740d787d680c71a1c8a88725009a0fec1c4805d017237dc0d283690e1a3e5c0f595350842006c02980b500c6405c28887050e1203b407b83d507b202f407d83ab124a060c71185af04e103de8a8805d07121c9405c8df701c707ac21d40bd87aa4e2205cc7250e1a051c1ad85191186105405e808480bb01ec02e408581c60d6a02ed15101721c943eb8681010a) (q (ReplayFast.packedGroup 6 0x1c3400480598562530202bcf7b1fc2058c7484033806601ec029c05306de02aa029c27900670df405583750eb2305a017c1530155003600887570e220034019803100221aec16e8e8b257e11f47cf802f055e1a22017c711001a00cc01882dd0d764afc745847d1f3e004401792d30d0500c600482f4805f014c00680090e221aec39f804f1d164afc01782dd0066004423e80311f3e015c00485190e221d1cbcb811d05f1015e35d8f9f14121a0a029c00d00121c4435d873f009e004439485a2809f005c02c4033801a3a2c00686bb26ce003400885190e2200cc027821729cd013e00691f10c9100ce00680332546013c02982970d761ca49eb8189075a16141d090c880a70a5c0f180d727ad013e12e87ea80671c443948519001a0fb48b580330bc659a47ac92428067003414b86bb0e52030c324845b079a1d1c413803303110076004838a801b0034008c5b10021006e6ef8253197d0046008800912c9003600694850a321ca4006910b26c2006c00487110d1a1afc1c887c90eea086c20b401b801a4b547ec400d803617ac006401ba6c2141428c87290eae4d8403388151232014c00d800900320ce49d38711003a04541c8809b207243c47c5806303450076a7387290436007400b801b00ae01540278aa3059218d418d949100c9019e29e875680a71c643ab93610e52002428c87110f92086c40a89190a0a3dfc94181f52d8e03e403393cd0d7e263c003935f0a9e050c089969d2206014c48a40679efe4a0c548406382561ecc60e405da49e0b4202dc1270256308c077405386d22f7c545402f805e014a02cc0272e220162029c6bb0c660a5402940598e7a09144c040538d5e3cfc3594051831e2b1a020c33d015500e63018f912c8100de04b809103fe24544ed401585ba1ca495b80650dae2d42009c0a507b500060098213006e004c33980010a0a1a040088620802700dc00080410aa6454400886810e460e2438680130482005416382c1249227ec1c994c1114100568a880410aa60e2401b868100263f340af92270072000428280110836234c00a8e4f05ca38cc0ab8c9b02623032009ca310082154c01b8723191a45440098071007300e400880370d0201042a992030002141420d8051060d00e68a88389002200dc34082bd240601042a9801307b2024a01bca3100220004009804122a20e241b487330d0e016402d806d12a204c442b87ff0072324401b8d568073154c01c94b72c5e014a02dc0410026154c02d87590d4a01aa02dc0410026000400885050aa6234c02d8c932b82331202dc001002201043ac806b194e328408c858c80b3154c46985050e1a02ac02c805d00b6302c6068c1709f6163202ecc3518e20a34adf405b8aa61d640de806a80b3303c6258c39189e055c12984f920324d948534015802645441ec8a98802300549fc80410aa645441ea80f10021005600894a1002a0004985805a802b45440268015002201042a981450002004c02c868107b203041f3954300e101668a8804d002a00440208553028a004c77e83d90181005600a80110c9a4d9a00ac01122a20e244d880152496480c00080410aa61a1c2828007007e093200ad15107125c744d882411f9a00442f5870d00b20914106820f04221ccc7c2801524f242ac9d740538d0211044ce40518ce60872008c1d3002201042a985e300ed0046020855322a25a0c000801307121c34008851d0a3622ec02883d30e7e57cc05491bb2d1228849a1899f058627840bd922f00e1014602085530022146c892851d22a20e2402888ab23ee014c1dd855080a301042a980110a3645441c487011176147428f80010e1a01748b280510aa2267c2ab405d8082154c99096830026014c06080490aa1016e5a386c323ed014e02085532d060004009804d264203045a386810d864c2c8fb4051848245943278550802345441c4854b0a9200043868721002100e603c85991c650006000920303a6000401c81e12d8d00e6000807d03a601042a985ed0396095418140018082154c8a881d32d060e24028801300020f5401c93050d7a0904038805307aa0bbc02d40539cc225a413140398bda179403b4001a2a20e2400085ed0bd2051a000c04122a20e2400080ab0b2a154c0e9805100261c3402988bb0e4200e41209143155205dc0408f3100b720845a34039a2a20e24a798039028d014e051870d00b62aa4029405ba2a201441c482410082154c0e996832aa20eec0334053a2a20e2438694c100b648bc25193830bbd01460e98b550bda2a3c020855300ed0006028805d0002014c00980410aa645441c488d300c60a4403480831ec6025433c85c50856094c838821d2099020e1108a8d1f0609d41338e3328ea3dc2034c68100d224945d486172e0501a67b19061151a0c2c1474063a2a20f64020855322a20e2440282410d0211047e192272746057c009827d00c501460008069244e0174029915100a21a043278fc307b201042a9915111a6004c1c489010106018cb5380b9062a09bc135406391a602dc041405180a6000402e80690d82489c020855322a20e244d89535151e1c343998393048a01440318fcd02be234c00980b907b20b34b3c8e25010502e67198e4f02ae0252041c5c5153238ca034c6c101ea2a3c02e800100a601042a9806900ef22ec8a14069a2a2) (ReplayFast.packedGroup 6 0x1c840448dd1171a00040048c61196e0ca40498d9f011e3384052c7350f91023e004803318c24ce481680b515ba0ff4a798d7c81130294047800918c202b499c80891b3e16945318225008502d62d28c20815b0dac65b40a581124ce4004808f18c2367c6878001196e1624021822506da298a051c0331841023e05a808900120d5c99c800903a20894047803326720894000858914c5023e1bd95268113023c044800906ad022604480b5011d022699c808f001200cc03c82b9044a18dc3908093191a0224685838b1a0a320427d80ad02ae489c72140898e4200240498c8d267201e4019870d014a029c04480ad244e090446280a304b102b683292251cc9029e39a8000814b4ce427d8d7b196a17a4194915305a62fd2051d3610a09024e8e985b100020e2a047c009011e00cc2d88db31b9a32dc9288157012614142228378812700246308dcd0c2e2b74194803313862fdcaee873b1ba5023e0008d0f0eba3732046c75d1a1d01063aa88cd0fea0102038c3c500e20e3a045c7591a15022600585eb14623aac73293050a0a1b041204083876e11f2020c0ab261e0102040c6b71412173439f404b8eaa012a03bc7210fd101c61e2840b052e244cb1f80a7075a079c3684067aafa3b3ca694023804624fc3a9802280c7088496540318442010a011c02300ce020403880670126019c01880630022022c0448077139a271c2f9851714d901de01880630022022c04780890eba01dc5144063801201c4011808b011e0224041896f11ce018c28a81b0810701c40338089010602340da8992811b0234049c09314690236045808f011221b2040c08111d901de28b81b080e301c4033800925c6257a038c0670116022419d8083011a01dc03889c5277e04cc3da87f712ba0db448640778eba02340418067011602244e680a30ff61edc03b81b2814701dc933408d9336019c3ae89868107008c47b802300ce1d7447640818eba23da03bc009025602aa031c00912d5008e011803180ce275c3ad8a708047019c018806300ee002401880230eba022c047894d133602ac158936700da4eb443887f72a6e247a03bc75d14690166098806c8063274c3ac89cc80471c340478089011a01640318023006201dc78c8f0b2336546cb1b95f503ca00ac0919797054501deacc803100c6016438680771bde1c841c2919b03ca08f203bc0310046018ca23951a8063008c031805901160224046803103ce07b47858f09288e46ea018c06300460164386838500ee1384adc965f0062183a03bc7210e1a3c2c0d4942312a600ac38580770c1e0044004808280ef0224047808d1e32039427484e511b201dc5224023953a018c02c870d01021c84acc959b047a0a5c01183a31bdd021e03681310155008e1b080232c7e27a47ed89b10859020602c8f0b0e1a002415881bb0e7d01de795825f1e290166386800900b20204004807701661c34045808f011a020c2f5936728b20afcacd902e8107022c0478083146a0a7403680ab275a21d44bd4083810e020c049c75d1391020e045808f01064eb2043c75d1389020e041875d12bd020e43b881312f61d744d74081810e1c3403b8081014e02b42f3819d29820a4c15f8607075a0f2c0734081810e02b4053808101661c34045808f011a566c81782bf255502069eb8297066e0eb41e6824280ef0704386873f00120ac2033c067010601dc51d80091306024c51180090106019c03b82b1130602249b388fb036a26aa03bc0090102028c3f182b10066023c04580a50b92172c37986eb0dde14448918001011202dc2d9936700ee23ca05bc5f100021c34047808d0b621c94ab992e7233626dc3628993076625ec2df880f1002229c1b2869b029e28742c380c30da600c421f40a580021c34045808f011221c4439887710ce211c3dc8813032e25ec0528a45017202dc2d888f1136e277c55489fd09ea125205cc08f0a2e17cc0fe84111315029605c800113be02942d88b6281730004386808f0112029405b85b111e226dc55489fd09ea124c1ff8681143502de508936711e50296000808f0aa607f42d9936711d1028e15880010b124f24049812d11ce028c0ba8966814700042c4808f011646dc1fe89628127023c045959d2759020600085890e1a02244b78093144a16c450989e5056204c44cb8081036a280489988f48103023c0448080812725bc0498a13132e185c47a82b126cd024e4a888610ffa366c4cb408380ce295451a80831452145c00085890116023c00585cb015621dc409897b04ee266c39095730be2162a041c0010b12002c2d880ab00da04c49e4408189ea0ff429a956f092501de0da899480e30ac495f406781160224004806700e2260c03b89c112f620443db808111f64efc15892bf14450206004898300ee27044bd880f114e211c3f28089011a179c0408a5d11fa4ed44ab8a6b0782283c9d88a7081030024387805880ef00241e28aa50cba28cc03b88fb0e8a0c8c9e740779306022c04482b1257e288c09994eb277d01c603880090fc501c600482b10e1a530403892bf11d223c403b88eb1b36470c4bd40778e420f14ab981010be246c4479407180e2178c98240718116022409581b30f6a216c3fb80010b1201a44ae833f0de614c44c94069801200ca033c0090116022452a80ab00c623dc8d4899a80c7)))) (q (q (ReplayFast.packedGroup 6 0x40448cb51b922e2434080271b9501463ac808c800702e4001404188aa00da01cc1312a2100de035803700721d646ab403989d6353201bcd4d0caa01ac3ac8009006e000405587d719222d1c39a8236806f1f5c6a6806b0eb600241b1865518fa094c0e640278caa2d1c0664025815a02aa003c0090066009431b8007004e10040048a5f006e2a1c56881f8806f002452f82230085009e200800914be1d645728223172900968a5806c803f00a48854017802e0f14aae872916b2003c0204017802e01dcab94017801e0f1400b88cb00ee1d2a00bc3c52dd200244fc400f80021c840528a31014e005c17e8001001e504c00f83310e421c3400a8009004a01a45a3890b2efa009c0028b590c9e2bac278806b006e3bdc3a3873f28e2096402b86e304de3ac201bc72101a203949a340278e422d1c4858b5904d1009600487d7086e00cc48a882f0c8a09642b489a6803f003c3434017aa36003c485872123360f545188017256e139cb1b8263001200cc05f94510e1a1a1c00f88c70e7e19343f780de803f466c1ea800f0662546c0008a312c6e098c05f94510012007c41791930996056c1348259086e1f5a00fd51b001e242c390919b07aa00045188017256e139cacc83312c6e098c0048033017e51443868015122a01ac3eb826923de2bac9828039255607fc166824e802f546cb1b800f002a034c36e400f86621c84000870d002a0024361800f2a36466c36c945107aa40ec01b868101fe07c4083866d0cd6001c01989152616106c487967f2d020ec417985b10a72057400f804a801f1b0c3908009001e47dc0139015002e1d2c34083d50ce628c4275930b0066245200bc793001f00040078069237602a4937801705ce1cd419880170db603fc39080010e1a005400486810cd6001c48a841b2cfe16c402840178e4200043868009004e005c0128e0b02ee0ce4340935d0cd628c40c6400f8d860cc43909451001e016401b80d9137a1e4434083310e420004386801503ea16cc49e8705001207d42d98b6903924d7cb584037801200dc07340598d8600243c58b51006f4074143400f87aa1a0400380010a0a28c43a394510e421c3400a800901a607c401b94e30c5a01442d8800f00b1014645d85b311be0494b40929e806f00240414015801200dc39386c30c563d5c369874b078a014406980150e1a000403394e30107159c35a406791b6174404e40518e4e1b4c3a583d5078a4b247ab862b0d860a2c9a34015806e1c9c369874b07aa0f141d992c916b23d5c3619015005200540f88215001200cc033808300a25c246bc40678012019c12d8cc915de33c40da82cb0f85019e004803300ce5c2448090f929fe023c7d6406780661d6457480811b9e473c13b4015801200cc36992c900520054033409199662fcc2ba8dc0811f069c30b92688107328c6c48617158d02060ef80aa80cf16e4282809b0af243ca01bc0370d0d01660a38043034a00cc57a404b84d2030a01bc70f0d161c8401b8a092376546cacc83c50102020a01bd7110d160004062868b06625c443908b590dae1b5481d890703e200dc35b870f0e7e1b5400086250d6e1c3c004804b0b6217bc01c84ad01e202dc329404b8e4200042d985e30a6e020c93b40378d6e18940268721000214143878009133e03a416892dd0476082c7c980370e6a00e42d88abd006607fc48a8c891a52036c3eb40398bde00e42d940378a8200da020c009179500de004841c805300a407d8fd9009600dc10f80ec806f0dfc01b80fb06ee035c513402981ee03ec7ec804b0c6e00240148059011e08cc11d80410b12166c048802512160ce4033409186360f241e392a716a2075c40f404186ee023c07d8040811f01647ec804b133e02ec4c84059805203ec7ec804b133e1afc02c81090fba0b44258808e81070024041405981f6087c07780378b36012c006957c80531cb40048bcb00b2012c18d831901ee1d2c3a680f51fb201a407d86bf16a200a4048809702ee26048b08a530c9e12dc01b405981ee01649d4404b801201647ec804b29e602bc058853f032a0302058c0090161030635e81d90bd22adc209813a815f3f6405789908097012c07d8fd90212087c1bb8100809703ec7ec8109043e03dc38780c106ee012a060c009274608c42c4859b0a3245ac06082470a990406abe804a81f703dc39787c881ef1c9c4c840f5aaee1d32020c21f008101664d080591abd00e63949659290e00e4b949103095903c6394870f00120edc271847f1fb647f435b86d3095a1ac446b964081633c143aa87532b263d041b880b100d5012e0048f130095016638780f500b21934a60405981e21cb42dd800901e2051c396957d00b227ac1c88f8c80b303c4004875500b2564a07ac70f0e9e0422078c52713520422077c377008300240208a2681db1afc9c3807d1565037e13489150fad035e46687f52462171a062c7352689030e1398af115e629d406f8afe81830154004955a8097012c8ae85c6809b489c0268652817b1af4b0440bb8e7a1c9c1eb8105237a1d2c4c0934281731c3c0a540b7a32633ec19c402380461d8a05ac023111102b6ac09206812709dc3aa85ce811f293c3e395e6811b37340468dcd196e02246e8800918c21c8499c8b8d00f2023c6d98c8d02ae185c56e94f3146214142228e4c811f) (q (ReplayFast.packedGroup 6 0xec98f83a481070034391808302f2031c3a44083801a00042a085450d02002c019873514624d9c04181cb282a0fec0078b55011a090412c8085036a3992042d239033e010c46e80e4810712cc007404b801628c400087350066003406580d101a6012c2a18545006e07040f4404b80021cd402580d3019e034406581c114c9012e00087350e461f240678681001628c400087350b1200cc00687230106150429c804b055202140ae8258810b00cc75580cb07a200640788fcd16aa029483280af124a42cc12c812b20b208a4862404b801a1c8c005803300021cd43408a31010614e42a080cf0196024400c80f11f9a2d5405780a5016202140909283215203b402540b1801a033c0b040a581a6034406581c08123034c00680330106033c06880cb02ba02140e081a0810b034c006939f0a721504065808501fe066c3a380b10e0e18ac317888f147d0216069939f019e00cc2c9808107d200ec06292e88107034c00680d7006d010607480410fbd00de01b81d881031f7c0d28051a1da40dc2e090e6806f00dc75281a521b500de01b80411d4d00860e680208063089c201834329f61fec42f805080431d5c018810d001a34840aa814b00ee1f24010836901924432023c06b032e12d2018c75902c500860b79594802305cc45f400d80221a3400887190022008400685190a9e191420c93dd27c2026c282915504b2030c08e9290801b004401093e1013614142f5800d0c9e4f7c91381f7022a002c1c882590ada0762006c00d002200849f08300801b0204023801100421a449f0808305b600c400681268063026c282809f00623c32041c0110eb200340b14081802217ac0b3404780424f842f5804700221a4439e80830ca6020401093df00224f8404d85051c623e6c0d391031f41020e01085eb27c200344aa40218042020c8c380111085020e008802100aa1464006813f026e020a010d2d1010a008488b86bd082625849ed81090f8e1bfcb0a90c9012202f48cc80d509c200ec0c7409188261af4042914f09b603f425e803b175a063a010c0110eae00840088115010a1464282809b0122419406f818b02a600343948155014a4c4408781510259037e00580210776045c00b83388043037c008875700420044048868b001a142c3948775078e1e2c0e04021801a0082048c0110e31021628c873d0bd6151c2a181df01220aac0c886ff0c52188c9aa8f3d010902462f5818d0122051408980092c15044e0ef80550226150c2a38519030e5222048c6470122004434541df8a86151c39e80112002194c00681df0d16024628c872b1d9e025c048834b0671077e2f5818d0e7a151c2a190010ca605140ef800b2c15077e0088756828b00ac19a9191041a5cacb4a408181021d640a241d9a1be3aac0d390e8831f06340d4411982321d5a096c09b0a0a3c8a08cc0430d1a04b400b8118825b049c1108123027203e43fc87e5108e063c096809f056a0a0c991846102d612520c7c32b0d6e048c9b3818f011107560048164831f063ca4e8d2083a71874a1289a283a31b1436d86d102a6285445f41cd839a1d5a0b1c1630251073604680168393201408441c183de27420d7c1af21e106f609d81bb8eb204f20dcc1a301f614d20dac1a520c504060c48100836701e473241b19e4643141569064835f43d42e0903880b7041c02d41ad831a04020cac1e10b2505060cb806b0282066c080802b2d09064e36a819503265e4a0d4c18902de009a01bc447006d069e2258036834b113c01b41a38b4a00da0cfc4fb006d06762de81a8804f176c013419b8bbe009a0cbc475004d065623c80268327181c013418f8bce009a0c6c5e3004d06262908026830701a416b418180d23b9a0bdc069169102f62f480bc82f30f9c99040f980d256b201ec0f9007905de03486a080bf3f3402f417586fa0c720b9c22724621fe43f988a710120cac170416f8c06009a087c221046e043a0b5c4f5006d007e00f8da881ef007c07b408b803e022a040c01f0101059e00f850882cb007c52d405b803e016a0b1c01f05d9057e00f821882ab007c10a4153803e18ea0a8c01f0f7d053600f8be28297007c907409b803e026a0a2c01f04b5050e00f8a72827b007c6e3413b803e36f209cc01f1b2104d600f8d88825f007c574412d803e2bba094c01f1731049e00f8c08824b007c6004123803e379a08fc01f1981046600f8cf0821f007c5e0410d803e3322084c6bd081e0642083c51b004d04163d8802680e701cc01341018bb2009a07fcdf1004d03ee1fe803681ef37a43ac8dda81e300ac37a40ef80d23bd2076c6670ce2023a03cc079006d03a687190dd0b8240d2073c227068903966018bb31dea2f22011c0231051036606c8d0881bf1adc9b340d98eb2341a06bd7070d69017eb83805e819b5c1c10d40c5ae0e4b32061d7072aa50306b8387ca81775c1c8a940b7ae0e5242058d7072db102beb83969081535c1c9b240a5ae0e594a04ed7072649025eb83947681235c1c8b5408fae0e1c2a046d7071551022e0488c5a81135c1c39f4083ae0e08c411f868b041e2942039d707298101ae2f2802680cf5c1c998405989ee00da02bc401006d009eac78027011a3752013c75b004e022a014c0770f91009e014802700e61d4c0144051880618fc2994029804e00a46ea402780a2) (ReplayFast.packedGroup 6 0x2fe46eb817b1721001e009832b0016001c0c18b03050a089c10192290dca1b8457340158006004c004800b0e42003c54e838529e617b439d8d170eea0ecc00a930f04ee005c5fc8dd7050a00cc0438204802f000c005806d002600042c480090066021c00b401580060024007873b29e60e1454e80130002162400a80230eb2266405140238016359c3ac80130016336c5f486f91b5d0056001800b0012003c2f68d170e4207c400a83fb009e01f49a381d70081005e02b9022802b000c0f881ef001600042d98505229e143439885ed011a136426b8101002a005c0e584af2609005e00181ef001600042d981f1229e1cc4282808d0a1a13642f684d702020054033873b00120124a79930505d600cc00b4015833a149408d85868027000c009800b0b660002009c009015600540cf801300461af43608bb30086000c0048033000201e446e824114621cd473240238012009400a4013801202ac00a819f0066002c0568043189e01e40118c6f004e53cc0a3828f295201ac08180131c4d009e00480ab002a02b443087a529e6000c0048001015600540cf80330b12002c01340238006002400080ab002a067c02180790016313c05680330b12015c011885d10c222443d28a4b14be0304013c28f02f9008e00180010b1200240058535124601cc1474015801203cc0018009000200cc00a80790ada1594392800b0e6a28c457b8eab1d4e1414bc5815b23ce0474713808f00461a0435e80a9233e19e406d80948047000c08580010e6a154c004800b0d0e07ac7e680b701da3a947328eb1000a0f7cb9a80450402008a00ac015001200cc01380791462000c0f780010e4a1cd475592bd09b2136c26b85871d5206242928765033a023428240279462000c01d8009120a005401980010e4a07c40db81c5004e1cd402881a900ca1d1c9a384e3035d014600180010e6a1dd2013c1f100122414013403b8012241400a801304b207c4013c0bf00c9005600180010e6a002400581471462532c12c4013814e000a005c0030002002c01385410fde0222005c0030002002c9bb8735002a004a005c0030002002c01980270e6a00540068ced0075013e00184b72b324d1a020c033006d00eea658036805f456428240158006009c00a81990a09005600180010bd628c400580330e6a009c017800d006e45a4a088441002a00ec1f84017802e03a201dc00d006e45a40db8041007500be00185eb005e4c1201fc19f00b22d9a017c003004e1fba010c6810005005e3ef81a700a100468a880038d1a00444d48002802b041c0d6401182aa045403b8003002a0734049806729e603040a6801101ed005600a802f002e01dc08a80090eae55fc1748ffb2aba054c01f80710042022a01fce612d550056a61801700ee024c0988115000648cc3f98809037a0054098811524661fec42f920d037e04ba017d4c30262005c08a80770006002401f812f0276013c13b802f0fe620240df801580d605bc00a81a8809f00240fb8391005100fe00186bd298604c408a8077007e07dcab980890be201ac906885710c246d43fe936902fe54fc8c6403fa98616840988017022a000c04981670eb23bb409e806b125605fc0d4403180d61af431281970f8e050425e82bb2645007e0b78104802f530c00180170d7a154c08a8077297e024c3ab957f2a4255cc04480f5064e42b42c9806a802f0454a6194bf00ee024c098811501ee254443087fd01ce154c0018757029a55fc174804b2ae6013c01f80e11ded000e00f875900050056494874c800700240b2800900b6000c00b82db297e3482001c757002a00c40048165117e005c004803105b60cac02d8d21027a04e41ca800300ee1d5c00f804302ea03dc35f949d031205bc03980cd082e1d32018c759003d000e0408155003e1d6404181ab002e0cac02d81390296049c690809f00c622fc001803101ed018e09c8083024e027c00b82850086018c07c4083802e0cac03b8757003e0c043ac8167029a050c04188bf008603e43fc87f3114e2024afd83b327125afc3a681f103a205ba041c1d5023102060dd801e80b7007c00681bb02aa016c00f81670eb2185c086405b860217ac00f8595001a005c040815f0b72041c02d85490ff20fec423809b092211840d685f10c29016e08a800d00b5020608a800d002e220c3fa808100b705542dc805b24650206006815f003f048c0428091133e005c00480ab0656020c45f8135014a054c363861d015e01b400f84630a2a074c08f401f8d7e002405588bf00e6007c040811e815f003496a818d02761a4c09740a5826a0214048899f0d7e005c00480ab0656020c45f86230702029400692d5031a484409d812f08c6145c0c2839d0b960a0c43881690fee3b82052c009026a005c055839500da00241c08131005e1fec42f81b88123005c00480ab010622fc07b81810251021604188bf002e0024055812502f604a2041c0150ead000e03b80090c4a1adc9868002802f024c00b8756810305dc094404f8d760024038804f0111012e03580ba807f03d42c940278e46009c01ed2d7198d009e013800e807714ec0db81af0359009e006800b0066000439a8a31004e00dc8b484b7007a28f401f40278096002c51880010e6a00cc00685450a8214e404181f522ee450c0ed81dd03d2009c12c808107d2))) (q (ReplayFast.packedGroup 5 0x10a000c001000600442c4801b0086008400380248037067c0058014800b1d640114003803e01a428280150036000c002401f801e17b4518806900121a1c00180670082007c0e4801704d2193c0059615006d006e00d8045007e067c1a48d82808b010c6c682531941006e0b580590036010a000c0090001009e6c38b67061e009a01fc03f0a0a005200bc0430eb21d6c00b40418d7a1a1a000c00123450076000801c807b000422e4003968e000a01dd251000500e600092ec806b466c00140318e4a000a017c00101b100a60008d02804f000467e40258002346a011c001190d007e000831e802f00045a54015801200cc5188eab000201bc00f8f2326ea117486280170029007e00081f7038e070c6a98258802b000c03780151fe2240496881dd02b6047400687251f1600642928171011e43cc2b681d90c8a027200ac00103ee06ac22e9375006a03ac0378009029e09640db94db207200542a9800d2b6e47dc002801f00aa000c004800d2b6e1c940a485fb012e191c02f401f839e044486280350132002483281b104024acc93a87830f321ef40ac903d04560ca43ae8012802f01bc03a82751156419200ac00108ba43140e781f703564a340308235160e010c182830d01421dfc3d380b505e217d40ca90f4802701b402b806d0156021c0d19022801f00040fb4007844a015c01c40018006000439a80068017000c390803c800f01a400a80090016051c003807b002628c400740138eb2001a007c0150012002c1478022800f000c00580290e420054009800900da09dc003800f00d2005c00f8ae10d6e189405c8087009a008e03c8e26803f015c07740178006002c0368013026600042c4800f00d200a413b96310ff6217c298851103e60fec3908015037e001c00b80fb0d021f1c35b86250062082c64e82371b05005e001800b00da1c8400980010b1206fc0f983fb00ae03ec6c086b9008e065c0358193005d003e0018007001600a413b8013002a01b439080010b122a040998069037e07ccb1887fb10be14c42898b81003e03ec5b34007802a003c0038ae4801f003c00b800780d2001a00bc0151501003e001802904ee1c8400a801300d206040038ae111f21a043ba82f715c60012003c003000e002c0148277002601b439081bf0096003a003c003001600a413b8013002a01b400380170d02008c54a8bff17fa2c0c5fd813302ee2eea011c003002a00a413b8013000e005c34087210492008c6f18ddd172a0c5c65e4023801600a413b8013002a01b4004828500462b9c021813300d208847bb88bd20a1008e0bd8b9315021b1c30e813300d22d5a00bc0131bb2) (q (ReplayFast.packedGroup 3 0x34018856d000a00cc00180e3006d000e008800b001200cc0038005000215b4006978b02b607ac00140058016000400880132f16056c08e80c30c4a00ac01680190a0a15a4007806701ba00e4002401380020044005856d0062001c0048033006e1914061811d0875002e008803b0001001e03f8000800b0044000977d0069000e00580368003005c0018a31004200f40058015001200040558053001e001c00280791c863a440138059197e37640ab83291b76003400940078012014c12092390365001636080b302da299c960805d1f9a4cf2000c75d000a00240008029001a00bc019800702ae01e4a7b40078036) (ReplayFast.packedGroup 0 0x1d0002004400480070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40050 : (runProg 6 (evenMask 217) (s40050,get4 s40050 0) p40050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h91 h94 h100 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40050 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7262,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4523,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5296 u112 112),Z1726,Z1726⟩,⟨Z2438,Z6713,Z2438,Z2438⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3757,Z7581,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z996 u52 52),(R (R Z4914 u84 84) u112 112),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1921,(R Z5435 u91 91),Z1921,Z1921⟩,⟨(R u116 Z2694 116),Z6812,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4126 u84 84),Z7772,(R u71 Z366 71)⟩,⟨Z1183,(R Z5065 u84 84),Z1183,Z1183⟩,⟨Z2053,(R Z5610 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z603,(R Z4304 u120 120),Z603,Z603⟩,⟨(R u12 Z1410 12),(R (R Z5158 u84 84) u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2238,(R Z5732 u112 112),Z2238,Z2238⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7308,(R u65 Z26 65)⟩,⟨Z875,Z4582,Z875,Z875⟩,⟨(R Z1762 u100 100),Z5341,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2522 57),Z6735,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z268,Z3801,Z7613,Z268⟩,⟨Z1074,(R Z4945 u112 112),Z1074,Z1074⟩,⟨Z1955,(R (R Z5461 u91 91) u120 120),Z1955,Z1955⟩,⟨Z2749,Z6838,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4164 u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5086 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5650 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6995,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z646,(R Z4348 u91 91),Z646,Z646⟩,⟨Z1484,(R (R Z5184 u84 84) u120 120),Z1484,Z1484⟩,⟨(R u12 Z2255 12),(R Z5768 u112 112),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3434,Z7153,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7490,(R u1 Z42 1)⟩,⟨(R Z912 u84 84),(R Z4652 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5370 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3835,Z7678,(R u7 Z309 7)⟩,⟨Z1114,(R (R Z4999 u100 100) u120 120),Z1114,Z1114⟩,⟨Z1977,(R (R Z5492 u91 91) u112 112),Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6860,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,(R Z4208 u100 100),Z486,Z486⟩,⟨(R Z1312 u58 58),(R (R Z5112 u84 84) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2173,(R Z5675 u100 100),Z2173,Z2173⟩,⟨(R u127 Z3254 127),Z7045,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z687,Z4415,Z687,Z687⟩,⟨(R Z1578 u63 63),(R Z5220 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2310,Z5805,Z2310,Z2310⟩,⟨Z3495,Z7205,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,Z7518,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4699 u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1871,(R Z5394 u120 120),Z1871,Z1871⟩,⟨(R Z2638 u52 52),Z6794,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3939,Z7744,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5036 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5563 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2887 64),Z6891,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4266 u100 100),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1359,(R Z5138 u84 84),Z1359,Z1359⟩,⟨Z2216,(R Z5696 u100 100),Z2216,Z2216⟩,⟨Z3318,Z7090,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4476 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5265 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),(R Z5845 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3527,Z7238,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7268,(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z4539,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1735,(R Z5310 u120 120),Z1735,Z1735⟩,⟨(R u127 Z2443 127),Z6719,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,Z7589,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R Z4918 u84 84) u120 120),Z1041,Z1041⟩,⟨Z1925,(R (R Z5443 u91 91) u100 100),Z1925,Z1925⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6818,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4131 u84 84) u91 91),Z7799,(R u71 Z370 71)⟩,⟨Z1194,(R (R Z5070 u84 84) u120 120),Z1194,Z1194⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5622 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,(R (R Z4322 u91 91) u100 100),Z620,Z620⟩,⟨Z1433,(R (R Z5165 u84 84) u112 112),Z1433,Z1433⟩,⟨Z2242,(R Z5736 u112 112),Z2242,Z2242⟩,⟨Z3380,Z7131,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7324,(R u65 Z30 65)⟩,⟨Z885,(R Z4595 u112 112),Z885,Z885⟩,⟨Z1771,(R Z5349 u120 120),Z1771,Z1771⟩,⟨(R u121 Z2542 121),Z6739,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3808,Z7637,Z288⟩,⟨Z1079,(R Z4949 u120 120),Z1079,Z1079⟩,⟨Z1960,(R (R Z5474 u91 91) u112 112),Z1960,Z1960⟩,⟨Z2761,Z6842,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z443 12),(R Z4172 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1239 57),(R (R Z5091 u84 84) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5658 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7011,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z651,(R (R Z4360 u91 91) u120 120),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5193 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,(R Z5772 u112 112),Z2259,Z2259⟩,⟨Z3443,Z7163,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7495,(R u65 Z63 65)⟩,⟨(R Z916 u84 84),(R Z4659 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1820,Z5376,Z1820,Z1820⟩,⟨Z2596,Z6757,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),Z3854,Z7694,(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z5012,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5506 u91 91) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2828,Z6869,Z2828,Z2828⟩⟩,⟨⟨(R Z490 u76 76),Z4220,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,(R Z5118 u84 84),Z1317,Z1317⟩,⟨Z2183,(R (R Z5680 u100 100) u112 112),Z2183,Z2183⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7049,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z696,Z4439,Z696,Z696⟩,⟨(R u127 Z1589 127),(R Z5232 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5817 u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,Z7216,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,Z7535,(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,(R Z4712 u120 120),Z972,Z972⟩,⟨Z1895,(R Z5399 u112 112),Z1895,Z1895⟩,⟨(R u116 Z2644 116),Z6798,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,(R Z4063 u91 91),Z7749,Z334⟩,⟨(R u71 Z1158 71),(R Z5040 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R Z5569 u112 112) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4272,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1394,(R Z5142 u84 84),Z1394,Z1394⟩,⟨Z2222,(R (R Z5705 u100 100) u120 120),Z2222,Z2222⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4486 u100 100) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5274 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),(R Z5860 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z7247,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z7275,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4555,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5318 u91 91),Z1746,Z1746⟩,⟨Z2459,Z6723,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,Z7593,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z4927,Z1053,Z1053⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5447 u91 91) u100 100) u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,Z6829,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4144 u84 84) u100 100),Z7818,(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5076 u84 84) u100 100),Z1203,Z1203⟩,⟨Z2083,(R Z5632 u112 112),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6961,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z626,(R Z4330 u91 91),Z626,Z626⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5172 u84 84) u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2246 12),(R Z5750 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3386,Z7136,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7346,(R u65 Z34 65)⟩,⟨Z895,Z4614,Z895,Z895⟩,⟨Z1788,(R Z5355 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z6743,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z3822,Z7646,Z292⟩,⟨(R Z1099 u54 54),(R (R Z4959 u91 91) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,(R (R Z5478 u91 91) u120 120),Z1968,Z1968⟩,⟨(R Z2769 u125 125),Z6847,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4179 u84 84) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R (R Z5096 u84 84) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5663 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z7026,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4376 u100 100),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5201 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2271,(R Z5786 u120 120),Z2271,Z2271⟩,⟨Z3449,Z7178,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,Z7502,(R u65 Z67 65)⟩,⟨Z922,(R (R Z4664 u112 112) u120 120),Z922,Z922⟩,⟨Z1827,Z5382,Z1827,Z1827⟩,⟨Z2605,Z6763,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z321 71),Z3864,Z7713,(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5017,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z6877,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u12 Z496 12),Z4239,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1337 u94 94),(R (R Z5128 u84 84) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2188,(R (R Z5684 u100 100) u120 120),Z2188,Z2188⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7061,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4458 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5248 u100 100),Z1606,Z1606⟩,⟨Z2332,(R Z5825 u120 120),Z2332,Z2332⟩,⟨Z3509,Z7222,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3737,Z7548,(R u12 Z155 12)⟩,⟨Z978,(R Z4723 u120 120),Z978,Z978⟩,⟨Z1902,(R Z5409 u120 120),Z1902,Z1902⟩,⟨(R u116 Z2648 116),Z6802,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4083,Z7754,(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5057 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,(R Z5584 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4284,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1398,(R Z5146 u84 84),Z1398,Z1398⟩,⟨Z2226,(R Z5718 u112 112),Z2226,Z2226⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z798 80),(R Z4494 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨Z3550,Z7252,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7283,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4564 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5325 u91 91),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6727,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3786,Z7602,Z247⟩,⟨Z1067,Z4932,Z1067,Z1067⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5452 u91 91) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6833,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4154 u84 84),Z7833,(R u65 Z422 65)⟩,⟨Z1210,(R Z5080 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2112 121),(R Z5636 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R Z4342 u91 91) u112 112),Z632,Z632⟩,⟨Z1461,(R (R Z5176 u84 84) u112 112),Z1461,Z1461⟩,⟨(R u12 Z2251 12),(R Z5758 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3425,Z7146,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7357,(R u1 Z38 1)⟩,⟨Z908,(R Z4640 u120 120),Z908,Z908⟩,⟨Z1805,Z5363,Z1805,Z1805⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6748,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3827,Z7651,Z296⟩,⟨Z1106,(R Z4992 u100 100),Z1106,Z1106⟩,⟨Z1973,(R (R Z5488 u91 91) u112 112),Z1973,Z1973⟩,⟨(R u126 Z2806 126),Z6856,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z476,Z4191,Z476,Z476⟩,⟨(R Z1282 u91 91),(R (R Z5100 u84 84) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,(R Z5668 u100 100),Z2164,Z2164⟩,⟨(R u126 Z3204 126),Z7041,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4384,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1564,(R Z5213 u91 91),Z1564,Z1564⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5798 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3458,Z7185,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7512,(R u65 Z71 65)⟩,⟨Z942,(R Z4683 u120 120),Z942,Z942⟩,⟨Z1836,(R Z5387 u120 120),Z1836,Z1836⟩,⟨Z2632,Z6772,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z3881,Z7738,(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5024,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5544 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2868 127),Z6887,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,(R Z4254 u91 91),Z519,Z519⟩,⟨Z1347,(R (R Z5132 u84 84) u100 100),Z1347,Z1347⟩,⟨Z2207,(R (R Z5689 u100 100) u112 112),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7085,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4470 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),(R (R Z5255 u100 100) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2342 u125 125),(R (R Z5840 u112 112) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7231,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3752,Z7568,(R u12 Z161 12)⟩,⟨Z987,(R (R Z4906 u84 84) u91 91),Z987,Z987⟩,⟨Z1911,(R Z5426 u91 91),Z1911,Z1911⟩,⟨Z2656,Z6808,Z2656,Z2656⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4096 u112 112),Z7763,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1174 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R (R Z5595 u100 100) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6907,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z4292,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u12 Z1404 12),(R Z5152 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2234,Z5723,Z2234,Z2234⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R (R Z4503 u100 100) u120 120),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1706,(R Z5292 u112 112),Z1706,Z1706⟩,⟨Z2423,Z6202,Z2423,Z2423⟩,⟨Z3568,Z7257,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7265,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4524,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5300 u120 120),Z1729,Z1729⟩,⟨(R u127 Z2439 127),Z6714,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3759,Z7583,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1023,(R Z4915 u84 84),Z1023,Z1023⟩,⟨Z1922,(R (R Z5436 u91 91) u112 112),Z1922,Z1922⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6813,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4127 u84 84),Z7778,(R u71 Z367 71)⟩,⟨Z1189,(R (R Z5066 u84 84) u112 112),Z1189,Z1189⟩,⟨Z2055,(R Z5614 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z605,Z4307,Z605,Z605⟩,⟨(R u12 Z1411 12),(R Z5161 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2239,(R Z5733 u112 112),Z2239,Z2239⟩,⟨Z3375,Z7124,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7309,(R u65 Z27 65)⟩,⟨Z877,Z4583,Z877,Z877⟩,⟨(R Z1764 u100 100),Z5344,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2535 121),Z6736,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3803,Z7614,Z269⟩,⟨Z1075,Z4946,Z1075,Z1075⟩,⟨Z1956,(R Z5462 u91 91),Z1956,Z1956⟩,⟨Z2755,Z6839,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5088 u84 84) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5654 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6996,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,(R Z4352 u91 91),Z647,Z647⟩,⟨Z1485,(R (R Z5187 u84 84) u120 120),Z1485,Z1485⟩,⟨Z2256,(R Z5769 u112 112),Z2256,Z2256⟩,⟨Z3437,Z7154,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7491,(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R Z4654 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u100 100),Z5371,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2587 116),Z6754,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3837,Z7688,(R u7 Z312 7)⟩,⟨Z1115,(R Z5000 u100 100),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R (R Z5496 u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2821 u120 120),Z6864,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z487 u76 76),Z4211,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5113 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2175,(R Z5676 u100 100),Z2175,Z2175⟩,⟨(R u127 Z3255 127),Z7046,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u80 Z689 80),Z4427,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1579 u63 63),(R Z5223 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2313,(R Z5808 u120 120),Z2313,Z2313⟩,⟨Z3496,Z7208,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,Z7524,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4700 u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1879,Z5395,Z1879,Z1879⟩,⟨(R u116 Z2640 116),Z6795,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4049 u84 84),Z7745,(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5037 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5566 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z6892,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z548 12),(R Z4267 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1363,(R Z5139 u84 84),Z1363,Z1363⟩,⟨Z2217,(R (R Z5699 u100 100) u120 120),Z2217,Z2217⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),(R Z4478 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),(R (R Z5847 u112 112) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3530,Z7241,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7272,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4543 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1737,(R (R Z5315 u91 91) u100 100),Z1737,Z1737⟩,⟨(R u127 Z2444 127),Z6720,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,Z7590,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨Z1928,(R (R Z5444 u91 91) u100 100),Z1928,Z1928⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z6819,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨Z387,(R (R Z4132 u84 84) u91 91),Z7803,Z387⟩,⟨Z1195,(R Z5071 u84 84),Z1195,Z1195⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5625 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6926,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,(R (R Z4323 u91 91) u100 100),Z621,Z621⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5168 u84 84),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2243,(R Z5740 u120 120),Z2243,Z2243⟩,⟨Z3382,Z7132,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7327,(R u65 Z31 65)⟩,⟨Z887,(R Z4596 u112 112),Z887,Z887⟩,⟨Z1773,(R Z5352 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2544 121),Z6740,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z3809,Z7638,Z289⟩,⟨Z1082,(R (R Z4954 u91 91) u100 100),Z1082,Z1082⟩,⟨Z1961,(R Z5475 u91 91),Z1961,Z1961⟩,⟨Z2764,Z6843,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z452 12),(R Z4176 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),(R (R Z5092 u84 84) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z5659 u100 100),Z2131,Z2131⟩,⟨(R u121 Z3058 121),Z7016,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,(R Z4363 u91 91),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z5194,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),(R Z5776 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3445,Z7167,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7496,(R u65 Z64 65)⟩,⟨Z917,(R Z4660 u112 112),Z917,Z917⟩,⟨Z1822,Z5377,Z1822,Z1822⟩,⟨(R u116 Z2598 116),Z6758,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3858,Z7705,(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R Z5014 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5514 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z6870,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4224,Z491,Z491⟩,⟨Z1322,(R (R Z5120 u84 84) u112 112),Z1322,Z1322⟩,⟨Z2185,(R Z5681 u100 100),Z2185,Z2185⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7052,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4442 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1594 127),Z5236,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5818 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7217,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,Z7539,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4715,Z973,Z973⟩,⟨Z1897,(R (R Z5400 u112 112) u120 120),Z1897,Z1897⟩,⟨(R u116 Z2645 116),Z6799,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4067,Z7750,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5051 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z5570 u112 112),Z2024,Z2024⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4275,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1395,(R Z5143 u84 84),Z1395,Z1395⟩,⟨Z2223,(R Z5710 u112 112),Z2223,Z2223⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4487 u100 100) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5275,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),(R Z5866 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z7249,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7278,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4559,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z5320 u91 91) u112 112),Z1755,Z1755⟩,⟨(R u64 Z2462 64),Z6724,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3782,Z7594,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z4928,Z1054,Z1054⟩,⟨(R Z1946 u46 46),(R (R Z5449 u91 91) u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6830,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4147 u84 84),Z7820,(R u65 Z415 65)⟩,⟨Z1205,(R Z5077 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z5633 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6963,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z628,(R Z4331 u91 91),Z628,Z628⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5173 u84 84) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2247,(R Z5754 u112 112),Z2247,Z2247⟩,⟨Z3388,Z7138,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z7350,Z35⟩,⟨Z897,Z4615,Z897,Z897⟩,⟨Z1790,(R (R Z5356 u100 100) u112 112),Z1790,Z1790⟩,⟨(R u121 Z2551 121),Z6744,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3823,Z7647,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4961 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,(R Z5479 u91 91),Z1969,Z1969⟩,⟨(R Z2770 u125 125),Z6848,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4180 u84 84) u120 120),Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5097 u84 84) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5665 u100 100) u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z7027,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4379,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5205 u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5793 u120 120),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3451,Z7181,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7503,(R u65 Z68 65)⟩,⟨Z926,(R Z4666 u112 112),Z926,Z926⟩,⟨Z1829,(R Z5383 u112 112),Z1829,Z1829⟩,⟨Z2611,Z6766,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z3866,Z7714,(R u71 Z322 71)⟩,⟨Z1129,(R Z5018 u120 120),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R (R Z5529 u100 100) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2862 127),Z6880,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4243 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1339 u94 94),(R (R Z5129 u84 84) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2189,(R Z5685 u100 100),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7082,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4459 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5249 u100 100),Z1637,Z1637⟩,⟨Z2334,(R Z5832 u120 120),Z2334,Z2334⟩,⟨Z3512,Z7223,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3738,Z7553,(R u12 Z156 12)⟩,⟨Z981,(R Z4724 u120 120),Z981,Z981⟩,⟨Z1903,(R Z5412 u120 120),Z1903,Z1903⟩,⟨(R u116 Z2649 116),Z6805,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4087,Z7759,(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,(R Z5587 u100 100),Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z6903,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4286 u112 112),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1400 12),(R Z5148 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2230,Z5720,Z2230,Z2230⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4500 u100 100),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1701 65),Z5283,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6014,Z2402,Z2402⟩,⟨Z3563,Z7253,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7284,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4567,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R Z5333 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2512 57),Z6731,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z262,Z3787,Z7605,Z262⟩,⟨Z1070,(R Z4937 u91 91),Z1070,Z1070⟩,⟨Z1951,(R Z5454 u91 91),Z1951,Z1951⟩,⟨(R Z2745 u61 61),Z6834,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4160 u84 84),Z7834,(R u65 Z424 65)⟩,⟨Z1222,(R (R Z5081 u84 84) u112 112),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z5640 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z635,(R (R Z4343 u91 91) u112 112),Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5180 u84 84) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z5759,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7359,(R u1 Z39 1)⟩,⟨Z909,Z4643,Z909,Z909⟩,⟨Z1808,Z5364,Z1808,Z1808⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6750,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3829,Z7660,Z297⟩,⟨Z1108,(R (R Z4995 u100 100) u112 112),Z1108,Z1108⟩,⟨Z1974,(R (R Z5489 u91 91) u112 112),Z1974,Z1974⟩,⟨(R u126 Z2807 126),Z6857,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z483,Z4192,Z483,Z483⟩,⟨Z1288,(R Z5105 u84 84),Z1288,Z1288⟩,⟨Z2166,(R (R Z5669 u100 100) u120 120),Z2166,Z2166⟩,⟨(R u126 Z3205 126),Z7042,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4396 u112 112),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1565,(R (R Z5215 u91 91) u112 112),Z1565,Z1565⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z5799 u112 112) u120 120),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3489,Z7202,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7513,Z87⟩,⟨Z943,(R Z4684 u120 120),Z943,Z943⟩,⟨(R Z1839 u52 52),Z5388,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2634 u52 52),Z6774,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3903 u84 84),Z7741,(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5026 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5548 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2869 127),Z6888,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4256 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1349,(R (R Z5134 u84 84) u100 100),Z1349,Z1349⟩,⟨Z2210,(R (R (R Z5690 u100 100) u112 112) u120 120),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7086,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4472 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5256 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2344 u125 125),(R Z5841 u112 112),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,Z7232,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z164,Z3753,Z7572,Z164⟩,⟨(R Z992 u52 52),(R (R Z4909 u84 84) u100 100),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1914,(R (R Z5428 u91 91) u120 120),Z1914,Z1914⟩,⟨Z2658,Z6809,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z4115,Z7765,(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5062 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,Z5600,Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z6909,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z570 12),Z4299,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1406 12),(R Z5153 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2235,(R Z5725 u112 112),Z2235,Z2235⟩,⟨Z3357,Z7118,Z3357,Z3357⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R Z4504 u100 100) u120 120),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨Z1712,(R Z5293 u112 112),Z1712,Z1712⟩,⟨(R Z2425 u63 63),Z6410,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3569,Z7258,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7266,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4527 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,(R Z5304 u120 120),Z1732,Z1732⟩,⟨Z2440,Z6717,Z2440,Z2440⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3760,Z7584,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1032,(R Z4916 u84 84),Z1032,Z1032⟩,⟨Z1923,(R Z5439 u91 91),Z1923,Z1923⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6814,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4128 u84 84),Z7782,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1191,(R Z5068 u84 84),Z1191,Z1191⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5617,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2961 121),Z6914,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4308,Z609,Z609⟩,⟨(R u12 Z1414 12),(R (R Z5162 u84 84) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2240,(R Z5734 u112 112),Z2240,Z2240⟩,⟨Z3376,Z7129,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7316,(R u65 Z28 65)⟩,⟨Z879,Z4591,Z879,Z879⟩,⟨Z1765,(R Z5345 u112 112),Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z6737,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,Z3805,Z7618,Z270⟩,⟨Z1076,Z4947,Z1076,Z1076⟩,⟨Z1957,(R (R Z5466 u91 91) u112 112),Z1957,Z1957⟩,⟨Z2757,Z6840,Z2757,Z2757⟩⟩,⟨⟨Z436,(R Z4168 u84 84),Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5089 u84 84) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5655 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6997,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z649,(R Z4356 u91 91),Z649,Z649⟩,⟨Z1487,(R Z5188 u84 84),Z1487,Z1487⟩,⟨(R u12 Z2257 12),(R Z5770 u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7492,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z4655 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1817,Z5373,Z1817,Z1817⟩,⟨(R u116 Z2589 116),Z6755,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3840,Z7692,(R u7 Z314 7)⟩,⟨Z1118,(R Z5005 u112 112),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R Z5500 u91 91) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6865,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),Z4212,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5115 u84 84) u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2177,(R (R Z5677 u100 100) u120 120),Z2177,Z2177⟩,⟨(R u127 Z3256 127),Z7047,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u80 Z691 80),Z4431,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u127 Z1583 127),(R Z5228 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5811 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z7210,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,Z7526,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),Z4704,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1893,(R Z5397 u112 112),Z1893,Z1893⟩,⟨(R u116 Z2642 116),Z6796,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4051 u84 84),Z7747,(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5038 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5567 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2898 64),Z6893,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4268 u100 100),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1364,(R Z5140 u84 84),Z1364,Z1364⟩,⟨Z2219,(R (R Z5702 u100 100) u120 120),Z2219,Z2219⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),(R Z4483 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R Z5270 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2382 126),(R Z5848 u112 112),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7243,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,Z7273,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4544 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5316 u91 91),Z1743,Z1743⟩,⟨(R u127 Z2446 127),Z6721,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,Z7591,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4921,Z1046,Z1046⟩,⟨Z1931,(R (R Z5445 u91 91) u100 100),Z1931,Z1931⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z6824,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4139 u84 84),Z7804,(R u1 Z389 1)⟩,⟨Z1197,(R (R Z5073 u84 84) u91 91),Z1197,Z1197⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5628,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6954,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z624,(R (R Z4324 u91 91) u100 100),Z624,Z624⟩,⟨(R (R Z1442 u84 84) u91 91),(R (R Z5169 u84 84) u120 120),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2244,(R Z5744 u120 120),Z2244,Z2244⟩,⟨Z3384,Z7133,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7329,(R u65 Z32 65)⟩,⟨Z888,(R Z4610 u120 120),Z888,Z888⟩,⟨Z1779,(R Z5353 u100 100),Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6741,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3818,Z7639,Z290⟩,⟨Z1088,(R Z4956 u91 91),Z1088,Z1088⟩,⟨Z1962,(R Z5476 u91 91),Z1962,Z1962⟩,⟨(R Z2766 u125 125),Z6844,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4177 u84 84) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1248 57),(R (R Z5094 u84 84) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R (R Z5660 u100 100) u120 120),Z2136,Z2136⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩,⟨⟨Z657,(R Z4364 u91 91),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z5198,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),(R Z5780 u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3446,Z7169,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7497,(R u65 Z65 65)⟩,⟨Z919,(R (R Z4662 u112 112) u120 120),Z919,Z919⟩,⟨Z1823,Z5378,Z1823,Z1823⟩,⟨(R u116 Z2599 116),Z6759,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3859,Z7707,(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z5015,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5521 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u63 63),Z6874,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4227 u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1328,(R (R Z5124 u84 84) u120 120),Z1328,Z1328⟩,⟨Z2186,(R Z5682 u100 100),Z2186,Z2186⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7054,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z705,(R Z4443 u112 112),Z705,Z705⟩,⟨(R u127 Z1595 127),(R Z5240 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2323,(R (R Z5820 u112 112) u120 120),Z2323,Z2323⟩,⟨Z3505,Z7219,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z4716,Z975,Z975⟩,⟨Z1899,(R Z5401 u112 112),Z1899,Z1899⟩,⟨(R u116 Z2646 116),Z6800,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4071,Z7751,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5052,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5578 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4280,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1396,(R Z5144 u84 84),Z1396,Z1396⟩,⟨Z2224,(R Z5714 u120 120),Z2224,Z2224⟩,⟨Z3335,Z7101,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4488 u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5278 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R Z5869 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z7250,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3606,Z7279,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4560,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5321 u91 91),Z1756,Z1756⟩,⟨(R (R Z2476 u16 16) u46 46),Z6725,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3783,Z7596,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z4930 u112 112),Z1056,Z1056⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5450 u91 91) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6831,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),Z7823,(R u65 Z418 65)⟩,⟨Z1207,(R Z5078 u84 84),Z1207,Z1207⟩,⟨(R u57 Z2089 57),(R Z5634 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨Z629,(R Z4335 u91 91),Z629,Z629⟩,⟨Z1447,(R (R Z5174 u84 84) u112 112),Z1447,Z1447⟩,⟨(R u12 Z2249 12),Z5755,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3390,Z7141,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z7354,(R u1 Z36 1)⟩,⟨Z899,(R Z4623 u112 112),Z899,Z899⟩,⟨Z1791,(R Z5358 u100 100),Z1791,Z1791⟩,⟨Z2556,Z6745,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3824,Z7648,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4963 u91 91) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,(R (R Z5481 u91 91) u112 112),Z1971,Z1971⟩,⟨(R Z2771 u125 125),Z6849,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z472,(R Z4182 u84 84),Z472,Z472⟩,⟨(R u121 Z1279 121),(R (R Z5098 u84 84) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5666 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7039,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4380,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1554,(R (R Z5210 u91 91) u100 100),Z1554,Z1554⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5796 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z7507,(R u65 Z69 65)⟩,⟨Z938,(R Z4667 u112 112),Z938,Z938⟩,⟨Z1831,Z5384,Z1831,Z1831⟩,⟨Z2613,Z6768,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3868,Z7723,(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5022 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5535 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2865 127),Z6884,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4244 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1340 u94 94),(R (R Z5130 u84 84) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2196,(R (R Z5687 u100 100) u112 112),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7083,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4460 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),(R Z5250 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2336,(R Z5835 u120 120),Z2336,Z2336⟩,⟨Z3515,Z7227,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3739,Z7557,(R u12 Z158 12)⟩,⟨Z982,(R Z4904 u84 84),Z982,Z982⟩,⟨Z1905,(R Z5415 u120 120),Z1905,Z1905⟩,⟨Z2651,Z6806,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z4091,Z7760,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5059 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z5590 u100 100),Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4288 u112 112),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1402 12),(R (R Z5150 u84 84) u112 112),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2232,Z5721,Z2232,Z2232⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R Z4501 u100 100) u120 120),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨(R u65 Z1703 65),(R Z5285 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z6030,Z2403,Z2403⟩,⟨Z3564,Z7254,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7286,(R u65 Z23 65)⟩,⟨Z859,Z4575,Z859,Z859⟩,⟨(R Z1760 u100 100),Z5338,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z6732,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z265,Z3789,Z7607,Z265⟩,⟨Z1072,(R Z4940 u100 100),Z1072,Z1072⟩,⟨Z1952,(R (R Z5457 u91 91) u112 112),Z1952,Z1952⟩,⟨Z2746,Z6835,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4162 u84 84) u112 112),Z7845,(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R Z5083 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5644 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6988,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,(R (R Z4344 u91 91) u112 112),Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5181 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,(R Z5761 u112 112),Z2253,Z2253⟩,⟨Z3428,Z7148,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7370,(R u1 Z40 1)⟩,⟨Z910,(R Z4650 u112 112),Z910,Z910⟩,⟨(R Z1813 u100 100),(R Z5366 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6751,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z298,Z3830,Z7662,Z298⟩,⟨Z1109,(R Z4996 u100 100),Z1109,Z1109⟩,⟨Z1975,(R (R Z5490 u91 91) u112 112),Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z6858,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R Z4206 u100 100),Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5108 u84 84) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2167,(R Z5670 u100 100),Z2167,Z2167⟩,⟨(R u126 Z3207 126),Z7043,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,Z4408,Z683,Z683⟩,⟨Z1574,(R Z5216 u91 91),Z1574,Z1574⟩,⟨Z2295,(R Z5800 u112 112),Z2295,Z2295⟩,⟨Z3491,Z7203,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z7515,Z88⟩,⟨(R (R Z964 u84 84) u91 91),Z4687,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1842 u52 52),(R Z5390 u112 112),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2635 u52 52),Z6775,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3927 u100 100),Z7742,(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5033 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z5552 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u120 120),Z6889,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4260,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1352,(R (R (R Z5135 u84 84) u100 100) u120 120),Z1352,Z1352⟩,⟨Z2212,(R (R Z5691 u100 100) u112 112),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7087,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4474 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5261 u112 112),Z1659,Z1659⟩,⟨(R Z2345 u125 125),(R Z5843 u112 112),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z7233,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3754,Z7573,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z993 u52 52),(R Z4911 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1919,(R (R Z5431 u91 91) u100 100),Z1919,Z1919⟩,⟨Z2659,Z6810,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),(R Z4123 u84 84),Z7769,(R u71 Z364 71)⟩,⟨Z1177,(R Z5063 u84 84),Z1177,Z1177⟩,⟨Z2048,(R Z5601 u112 112),Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),Z4300,(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨(R u12 Z1408 12),(R (R Z5154 u84 84) u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2236,(R Z5729 u120 120),Z2236,Z2236⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),Z4515,(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨Z1723,(R Z5294 u112 112),Z1723,Z1723⟩,⟨(R Z2426 u63 63),Z6602,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3570,Z7260,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3585,Z7267,(R u1 Z10 1)⟩,⟨(R u1 Z827 1),(R Z4528 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1734,(R Z5307 u120 120),Z1734,Z1734⟩,⟨(R u127 Z2441 127),Z6718,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z194,Z3762,Z7588,Z194⟩,⟨Z1038,(R Z4917 u84 84),Z1038,Z1038⟩,⟨Z1924,(R (R Z5440 u91 91) u120 120),Z1924,Z1924⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z6815,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4130 u84 84) u91 91),Z7798,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1193,(R Z5069 u84 84),Z1193,Z1193⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5618 u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2962 121),Z6918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,(R Z4319 u91 91),Z615,Z615⟩,⟨Z1416,(R Z5163 u84 84),Z1416,Z1416⟩,⟨Z2241,(R (R Z5735 u112 112) u120 120),Z2241,Z2241⟩,⟨Z3378,Z7130,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7322,(R u65 Z29 65)⟩,⟨Z882,(R Z4594 u112 112),Z882,Z882⟩,⟨Z1767,Z5348,Z1767,Z1767⟩,⟨(R u121 Z2541 121),Z6738,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3806,Z7623,Z287⟩,⟨Z1077,Z4948,Z1077,Z1077⟩,⟨Z1959,(R (R Z5470 u91 91) u120 120),Z1959,Z1959⟩,⟨Z2758,Z6841,Z2758,Z2758⟩⟩,⟨⟨Z440,(R Z4170 u84 84),Z440,Z440⟩,⟨Z1235,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R (R Z5656 u100 100) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6998,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z650,(R (R Z4358 u91 91) u120 120),Z650,Z650⟩,⟨Z1490,(R (R Z5190 u84 84) u120 120),Z1490,Z1490⟩,⟨(R u12 Z2258 12),(R (R Z5771 u112 112) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3441,Z7159,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7494,(R u65 Z62 65)⟩,⟨Z915,(R Z4656 u112 112),Z915,Z915⟩,⟨Z1819,(R Z5375 u112 112),Z1819,Z1819⟩,⟨(R u116 Z2590 116),Z6756,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3841,Z7693,(R u7 Z315 7)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z5503 u91 91) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z6866,Z2826,Z2826⟩⟩,⟨⟨(R Z489 u76 76),Z4216,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1316,(R Z5117 u84 84),Z1316,Z1316⟩,⟨Z2180,(R Z5678 u100 100),Z2180,Z2180⟩,⟨(R u127 Z3257 127),Z7048,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u80 Z693 80),Z4435,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u127 Z1588 127),Z5229,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5814 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,Z7211,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,Z7527,(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z4711 u120 120),Z971,Z971⟩,⟨Z1894,(R Z5398 u112 112),Z1894,Z1894⟩,⟨(R u116 Z2643 116),Z6797,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4059,Z7748,(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5568 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6894,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u12 Z550 12),Z4271,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1365,(R (R Z5141 u84 84) u112 112),Z1365,Z1365⟩,⟨Z2220,(R Z5703 u100 100),Z2220,Z2220⟩,⟨Z3325,Z7097,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),(R Z4484 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),(R (R Z5850 u112 112) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,Z7244,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7274,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5317 u91 91),Z1744,Z1744⟩,⟨(R Z2449 u112 112),Z6722,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,Z7592,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z4925 u100 100),Z1049,Z1049⟩,⟨Z1937,(R (R Z5446 u91 91) u100 100),Z1937,Z1937⟩,⟨Z2719,Z6825,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4142 u84 84) u100 100),Z7808,(R u1 Z392 1)⟩,⟨Z1200,(R Z5074 u84 84),Z1200,Z1200⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5629 u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6955,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z625,(R Z4328 u91 91),Z625,Z625⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5170 u84 84),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2245,(R Z5747 u120 120),Z2245,Z2245⟩,⟨Z3385,Z7134,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,Z7337,(R u65 Z33 65)⟩,⟨Z889,(R Z4612 u120 120),Z889,Z889⟩,⟨Z1787,(R Z5354 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z6742,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3821,Z7645,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4957 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,(R Z5477 u91 91),Z1966,Z1966⟩,⟨(R Z2767 u125 125),Z6845,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4178 u84 84) u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1268 121),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5661 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7018,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4371,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5199,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),(R Z5783 u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3447,Z7177,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7500,(R u65 Z66 65)⟩,⟨Z921,(R (R Z4663 u112 112) u120 120),Z921,Z921⟩,⟨Z1825,(R Z5379 u120 120),Z1825,Z1825⟩,⟨(R u116 Z2602 116),Z6760,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3861,Z7708,(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z5016,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5523 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),Z6875,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z493,(R Z4228 u112 112),Z493,Z493⟩,⟨(R Z1336 u94 94),(R (R Z5127 u84 84) u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,(R Z5683 u100 100),Z2187,Z2187⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7055,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4444 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u91 91),(R Z5247 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2325,(R Z5821 u112 112),Z2325,Z2325⟩,⟨Z3506,Z7220,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7547,Z141⟩,⟨Z976,(R Z4722 u120 120),Z976,Z976⟩,⟨Z1900,(R Z5405 u120 120),Z1900,Z1900⟩,⟨(R u116 Z2647 116),Z6801,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4076 u100 100),Z7753,(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5054 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R Z5581 u120 120),Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z560 12),Z4283,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1397 12),(R (R Z5145 u84 84) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2225,Z5717,Z2225,Z2225⟩,⟨Z3337,Z7102,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z787 80),(R Z4490 u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1698 65),Z5279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2396 u112 112),Z5962,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3547,Z7251,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,Z7280,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4562 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R (R Z5324 u91 91) u120 120),Z1757,Z1757⟩,⟨Z2507,Z6726,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3784,Z7600,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,Z4931,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5451 u91 91) u100 100) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6832,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u84 84),Z7826,(R u65 Z421 65)⟩,⟨Z1208,(R Z5079 u84 84),Z1208,Z1208⟩,⟨(R u57 Z2095 57),(R (R Z5635 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z6968,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R Z4339 u91 91),Z631,Z631⟩,⟨Z1458,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1458,Z1458⟩,⟨Z2250,Z5757,Z2250,Z2250⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,Z7355,(R u1 Z37 1)⟩,⟨Z907,(R Z4624 u112 112),Z907,Z907⟩,⟨Z1803,(R (R Z5360 u100 100) u120 120),Z1803,Z1803⟩,⟨Z2560,Z6747,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3825,Z7649,Z295⟩,⟨Z1103,(R Z4991 u100 100),Z1103,Z1103⟩,⟨Z1972,(R (R Z5485 u91 91) u120 120),Z1972,Z1972⟩,⟨(R u126 Z2803 126),Z6852,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z473,(R Z4184 u84 84),Z473,Z473⟩,⟨(R u121 Z1280 121),(R (R (R Z5099 u84 84) u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2163,(R Z5667 u100 100),Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z7040,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z679 80),Z4383,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1556,(R Z5212 u91 91),Z1556,Z1556⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5797 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3456,Z7184,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7508,(R u65 Z70 65)⟩,⟨Z940,(R Z4668 u112 112),Z940,Z940⟩,⟨Z1833,Z5385,Z1833,Z1833⟩,⟨Z2629,Z6769,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z3875,Z7736,(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5023,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5540,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2866 127),Z6885,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4247,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1346,(R (R (R Z5131 u84 84) u100 100) u112 112),Z1346,Z1346⟩,⟨Z2198,(R (R Z5688 u100 100) u112 112),Z2198,Z2198⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7084,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4463,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),(R (R Z5251 u100 100) u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2339,(R Z5839 u112 112),Z2339,Z2339⟩,⟨Z3517,Z7228,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3741,Z7563,(R u12 Z159 12)⟩,⟨Z984,(R Z4905 u84 84),Z984,Z984⟩,⟨Z1909,(R (R Z5424 u91 91) u112 112),Z1909,Z1909⟩,⟨Z2655,Z6807,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),(R Z4095 u112 112),Z7762,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5060 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R (R Z5591 u100 100) u112 112),Z2042,Z2042⟩,⟨(R u121 Z2949 121),Z6906,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),Z4291,(R (R u12 Z567 12) u16 16),(R (R u12 Z567 12) u16 16)⟩,⟨Z1403,(R Z5151 u84 84),Z1403,Z1403⟩,⟨Z2233,(R Z5722 u120 120),Z2233,Z2233⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R Z4502 u100 100) u120 120),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨(R u65 Z1704 65),(R Z5289 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2408,Z6138,Z2408,Z2408⟩,⟨Z3566,Z7256,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7289,(R u65 Z25 65)⟩,⟨Z864,(R Z4580 u120 120),Z864,Z864⟩,⟨(R Z1761 u100 100),(R Z5340 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z267,Z3792,Z7608,Z267⟩,⟨Z1073,Z4943,Z1073,Z1073⟩,⟨Z1953,(R Z5458 u91 91),Z1953,Z1953⟩,⟨Z2748,Z6836,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4163 u84 84) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5085 u84 84) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5647 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6993,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z644,(R Z4346 u91 91),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5183 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,(R Z5765 u120 120),Z2254,Z2254⟩,⟨Z3433,Z7152,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7489,(R u1 Z41 1)⟩,⟨(R Z911 u84 84),(R Z4651 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1814 u100 100),Z5368,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6752,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,Z7668,(R u7 Z304 7)⟩,⟨Z1112,(R Z4998 u100 100),Z1112,Z1112⟩,⟨Z1976,(R (R (R Z5491 u91 91) u112 112) u120 120),Z1976,Z1976⟩,⟨(R u126 Z2816 126),Z6859,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,(R Z4207 u100 100),Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5110 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R (R Z5673 u100 100) u112 112),Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7044,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z685,(R Z4412 u120 120),Z685,Z685⟩,⟨(R Z1577 u63 63),(R (R Z5219 u91 91) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2308,(R Z5804 u120 120),Z2308,Z2308⟩,⟨Z3493,Z7204,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,Z7517,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z4698 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u52 52),Z5392,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2637 u52 52),Z6793,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3931,Z7743,(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5034,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5556 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2886 64),Z6890,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4263,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1358,(R (R Z5136 u84 84) u100 100),Z1358,Z1358⟩,⟨Z2214,(R (R Z5695 u100 100) u120 120),Z2214,Z2214⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4475 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),Z5264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2346 u125 125),(R (R Z5844 u112 112) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,Z7234,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3756,Z7578,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z994 u52 52),(R Z4913 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1920,(R Z5432 u91 91),Z1920,Z1920⟩,⟨Z2665,Z6811,Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4125 u84 84),Z7771,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1182,(R Z5064 u84 84),Z1182,Z1182⟩,⟨Z2052,(R Z5605 u120 120),Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4303 u120 120),Z599,Z599⟩,⟨Z1409,(R Z5155 u84 84),Z1409,Z1409⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩,⟨⟨Z811,Z4518,Z811,Z811⟩,⟨Z1724,(R (R Z5295 u112 112) u120 120),Z1724,Z1724⟩,⟨(R Z2427 u63 63),Z6634,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3572,Z7261,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40050 ok40050)

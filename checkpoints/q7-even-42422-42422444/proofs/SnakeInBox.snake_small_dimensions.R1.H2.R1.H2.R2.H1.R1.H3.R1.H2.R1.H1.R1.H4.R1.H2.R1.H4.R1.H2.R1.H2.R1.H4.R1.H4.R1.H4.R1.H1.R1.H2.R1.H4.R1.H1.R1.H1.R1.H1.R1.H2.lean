import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 119858847760436) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 8634085144969901506636) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 7969732104954111623176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 1867876) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 9150639020528540401750) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8560262132181328658494) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 8265096191712208519192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855784546461073558) (lf 7896026217641687826484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384921) (lf 1130484879725854732) (lf 14564384921) (lf 14564384921)) (lf 2040053)) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 116560447045686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708908190) (lf 1130500274499485732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 128655075131446) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1053962173263995074) (lf 8265105231896812109908) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136905372803303) (lf 7453151215494289850380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456905) (lf 3506547) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 8634103170363527299168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913457)) (node (node (lf 819742003801809042) (lf 125354526933016) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 34638576050203) (lf 8043699249423435006004) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 137998641659924) (lf 50033349713947) (lf 50033349713947)) (lf 16577650871)) (node (node (lf 85837127663781805736280076) (lf 7896161312436369653788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758931077) (lf 126456051843126) (lf 13758931077) (lf 13758931077)) (node (lf 7181459523) (lf 1130500274902138922) (lf 7181459523) (lf 7181459523)) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 128656551526476) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 972858889278324756) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 8633995055385167888428) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 131956697071716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958563)) (node (node (lf 1677893641) (lf 128653330300956) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 8412697181293080428596) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1130496975025029142) (lf 6241869901) (lf 6241869901)) (lf 2056427)) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 14430036163) (lf 117660227125306) (lf 14430036163) (lf 14430036163)) (node (lf 59930162274341) (lf 1044942873944719428) (lf 59930162274341) (lf 59930162274341)) (lf 3244315))) (node (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 128654404575394) (lf 128657222615126) (lf 128654404575394) (lf 128654404575394)) (node (lf 1695949) (lf 8855419057754612645974) (lf 1695949) (lf 1695949)) (node (lf 7584194637) (lf 8781650060673777647638) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670547) (lf 131951596797976) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751380) (lf 8634085127377715462188) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (lf 2007219)) (node (node (lf 32437539397651) (lf 7896017197248293535772) (lf 32437539397651) (lf 32437539397651)) (node (lf 17181425840) (lf 128654940913716) (lf 17181425840) (lf 17181425840)) (node (lf 14832803997) (lf 1130514567479771162) (lf 14832803997) (lf 14832803997)) (lf 2105565)) (node (node (lf 87046200935750735069642768) (lf 136349911810076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15637995657) (lf 8043735291414593568844) (lf 15637995657) (lf 15637995657)) (node (lf 61029942616103) (lf 5534689829625983565832) (lf 61029942616103) (lf 61029942616103)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 128654940913716) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328513094859710530) (lf 8634103159368411021388) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9076870068535266164902) (lf 8191327221019652587528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 3260783) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1884262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 136353804124246) (lf 14698586323) (lf 14698586323)) (node (lf 13503516619794991923246) (lf 8781695132953935151192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856673923090) (lf 8265105198911463276568) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1107989974220062870) (lf 100067638165556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 738667312957390860) (lf 123709622493337) (lf 123709622493337)) (lf 2023543)) (node (node (lf 981886983952629915) (lf 8486340029205837201436) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051105) (lf 972867687720615972) (lf 53332690051105) (lf 53332690051105)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 116560715481146) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12249124504285601153092) (lf 9150548947436481200212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175145189) (lf 8781316788803793485836) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 8412535047308448284716) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406084) (lf 8855491120846208843872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1657386792527921200)) (node (node (lf 963870386419851410) (lf 136349643374616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550600218) (lf 8855355988668131672116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1103486372243030036) (lf 121510733373595) (lf 121510733373595)) (lf 8121032793)) (node (node (lf 121506572230805) (lf 8486457122796149047324) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 8633995063081749282874) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1130522265135022122) (lf 15369789635) (lf 15369789635)) (lf 3293455))) (node (node (node (lf 145136608681988) (lf 3490133) (lf 145136608681988) (lf 145136608681988)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 125358553464916) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 8191327227616722354196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122323) (lf 9150287705672744402968) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 7896161321232462676012) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 131956831289446) (lf 122609976631447) (lf 122609976631447)) (lf 974931)) (node (node (lf 5972893705) (lf 6641602571436743295004) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 8634085131775761973300) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1130514567211335702) (lf 6510321693) (lf 6510321693)) (lf 1007709)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 15503909063) (lf 8634085135074296856634) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 1130534361642156102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490077))) (node (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (node (lf 16175079631) (lf 8634085150467459645526) (lf 16175079631) (lf 16175079631)) (node (lf 7315497005) (lf 999917870841004064) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525703317) (lf 7527046284777389129752) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405335) (lf 8855464070661142249516) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348761) (lf 1130496974085505032) (lf 53332287348761) (lf 53332287348761)) (lf 2023603)) (node (node (lf 50031738707987) (lf 8633886960198017777692) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 7822338321638029361206) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 137999849668640) (lf 53332690034775) (lf 53332690034775)) (lf 17249018081)) (node (node (lf 2885984291) (lf 112161729380396) (lf 2885984291) (lf 2885984291)) (node (lf 15638143173) (lf 8855392030659290234956) (lf 15638143173) (lf 15638143173)) (node (lf 65427854647335) (lf 7969660047360073564168) (lf 65427854647335) (lf 65427854647335)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 8634112166567665778764) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 666609712812425228) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 1966192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 125358956118106) (lf 14430134467) (lf 14430134467)) (lf 131407411994831)) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 8264979113515059462196) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 1130507969470382092) (lf 16711950553) (lf 16711950553)) (lf 7986798679)) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 119858981978166) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457348640) (lf 1130496976098770982) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 1324114369164197927) (lf 126456320278586) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 13758980293) (lf 8634058127770183745620) (lf 13758980293) (lf 13758980293)) (node (lf 1925227) (lf 8191327223218675843084) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 8412553061706957799468) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 131956428636256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175177961)) (node (node (lf 1677910037) (lf 102265050841116) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 8412670159695316156468) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1130514567077117972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153058410315284712)) (node (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 8412670162993851039802) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 1130512369932877872) (lf 15504007331) (lf 15504007331)) (lf 3162391))) (node (node (node (lf 10268844169) (lf 3359067) (lf 10268844169) (lf 10268844169)) (node (lf 10994736874783114616866) (lf 126458065109076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1827023) (lf 8855491114249139077204) (lf 1827023) (lf 1827023)) (node (lf 9224435015574619766954) (lf 891795194289324054) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 29139004465157) (lf 112160387203096) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 8855392013067104190508) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 136355146301546) (lf 135804116066455) (lf 135804116066455)) (lf 811091)) (node (node (lf 119307280490633) (lf 8412490002516081475612) (lf 119307280490633) (lf 119307280490633)) (node (lf 11732412989545260630046) (lf 8634103146174271488052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305051) (lf 1130534358420930582) (lf 15101305051) (lf 15101305051)) (lf 892989)) (node (node (lf 12819095703) (lf 8855464061865049227292) (lf 12819095703) (lf 12819095703)) (node (lf 14564253893) (lf 9150611983537613340730) (lf 14564253893) (lf 14564253893)) (node (lf 130307497435301) (lf 1044953869060997208) (lf 130307497435301) (lf 130307497435301)) (lf 3244321))) (node (node (node (lf 918820095555379332) (lf 3506533) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350181) (lf 128657893703776) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101173905) (lf 8486529212276024311894) (lf 15101173905) (lf 15101173905)) (node (lf 15906726061) (lf 8560262117887677497380) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103500665089097736) (lf 66526426865689) (lf 66526426865689)) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 6863008536317934354460) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 13356277955) (lf 8486421108292781178934) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 138001863180320) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 2105569)) (node (node (lf 87650737709102135901454371) (lf 126455380754476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1777801) (lf 8855401037858544992332) (lf 1777801) (lf 1777801)) (node (lf 128108608413863) (lf 7305586267904576503816) (lf 128108608413863) (lf 128108608413863)) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 119858981978166) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361844068098150) (lf 6493920523659648335884) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 128657491050586) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 131957436235982)) (node (node (lf 118209782161559) (lf 8634085116382599184408) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240088) (lf 1130525561656688652) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16712130775)) (node (node (lf 33537051025429) (lf 8412634117704157593628) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907840311491) (lf 8634103147273783115830) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1130512369261789222) (lf 1859683) (lf 1859683)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 15436406946) (lf 116561923440716) (lf 15436406946) (lf 15436406946)) (node (lf 112713566560397) (lf 8486511196778003169364) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 7822338316140471222316) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 8855491123045232099428) (lf 48934106488855) (lf 48934106488855)) (lf 16175145137)) (node (node (lf 1677910025) (lf 119857237147676) (lf 1677910025) (lf 1677910025)) (node (lf 1126002723126591642) (lf 116560312827956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 1130488178931875862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 2214846487) (lf 117658213859356) (lf 2214846487) (lf 2214846487)) (node (lf 1468229559387742274) (lf 116560715481146) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 59930430972003) (lf 1130512370872401982) (lf 59930430972003) (lf 59930430972003)) (lf 3293463))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 1736788) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 131955623329876) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 8191102048734865047574) (lf 7315742821) (lf 7315742821))) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074901) (lf 8634058105779951190060) (lf 4094074901) (lf 4094074901)) (node (lf 9076770979996205891734) (lf 138000118751274) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023669)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911309471) (lf 8634112153373526245428) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 1130496975293464602) (lf 15101305045) (lf 15101305045)) (lf 2056429)) (node (node (lf 53328528793629) (lf 126454307012636) (lf 53328528793629) (lf 53328528793629)) (node (lf 1908935) (lf 9150639005135377612858) (lf 1908935) (lf 1908935)) (node (lf 9003074083391570215076) (lf 1071978764957499486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227941))) (node (node (node (lf 253969) (lf 3309929) (lf 253969) (lf 253969)) (node (lf 90673421238059478307602444) (lf 126459138850916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1974417) (lf 8634112172065223917654) (lf 1974417) (lf 1974417)) (node (lf 15906676941) (lf 8560262121186212380714) (lf 15906676941) (lf 15906676941))) (node (node (lf 6641530511650192507012) (lf 9150404799263056248856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 128654404042796) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 1130534357481406472) (lf 136903762043093) (lf 136903762043093)) (lf 991349)) (node (node (lf 102814874558611) (lf 8264961085922410414108) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 8043735279319965663286) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 138003608223776) (lf 122610245099727) (lf 122610245099727)) (lf 3219847)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 8781325793804024987656) (lf 135805726941383) (lf 135805726941383)) (lf 3244337))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 123157382692916) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 8855446073854818779212) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394278) (lf 7305658325498614562824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 128658296356966) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 128657222615126) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 8781650085962545086532) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309060) (lf 8634031073187070640152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161190) (lf 8486322028001467220020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043033) (lf 1130485979237498892) (lf 136903762043033) (lf 136903762043033)) (lf 2007269)) (node (node (lf 120409073868947) (lf 7822257242551085383708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8043744286519220420662) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 1130507971080994852) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 131953610063926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173398212802) (lf 8412679184486756958292) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145191) (lf 7969660049559096819724) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 8855464099248444571744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1657386792662171752)) (node (node (lf 963857191877664914) (lf 126454038577176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 32439015923739) (lf 8265060178308352278580) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1103473178103300116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2039929)) (node (node (lf 85837127663780156267462668) (lf 8043735265026314502172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 128655075131446) (lf 15369674949) (lf 15369674949)) (node (lf 7181459491) (lf 1130507971483648042) (lf 7181459491) (lf 7181459491)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 131955086458956) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 7969741118750436147220) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8855355984270085161004) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 136354743648356) (lf 122610110881943) (lf 122610110881943)) (lf 958547)) (node (node (lf 2214797321) (lf 131951865233436) (lf 2214797321) (lf 2214797321)) (node (lf 4094074925) (lf 8634058110177997701172) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 1130500273559961622) (lf 6241869853) (lf 6241869853)) (lf 2056411)) (node (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 8634058113476532584506) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 1130534361507938372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277083))) (node (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (node (lf 128655344107691) (lf 131955757547606) (lf 128655344107691) (lf 128655344107691)) (node (lf 16174932173) (lf 9150566962934502342742) (lf 16174932173) (lf 16174932173)) (node (lf 7584194605) (lf 8191327230915257237530) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8855446056262632734764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 137997836353544) (lf 66526426882133) (lf 66526426882133)) (lf 2056439)) (node (node (lf 50029725442067) (lf 8264952078723155656732) (lf 50029725442067) (lf 50029725442067)) (node (lf 2097342) (lf 131953475846196) (lf 2097342) (lf 2097342)) (node (lf 14832738461) (lf 1130525562596212762) (lf 14832738461) (lf 14832738461)) (lf 1941725)) (node (node (lf 10625756950164884619280) (lf 98967589650476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1777861) (lf 8265096220299510841420) (lf 1777861) (lf 1777861)) (node (lf 57731273252903) (lf 666607513789169672) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3277113) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063703115) (lf 8855464088253328293964) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9076870067985174806694) (lf 8781650052977196253192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 131957099724906) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (lf 132507192090855)) (node (node (lf 10256777031044749778962) (lf 8412679151501408124952) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 9076653868811560468630) (lf 7527109350565335220276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 1130493675819008012) (lf 16711885013) (lf 16711885013)) (lf 8121147495)) (node (node (lf 981886983818403986) (lf 8633913981795782049820) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412128261) (lf 117659958689846) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690018337) (lf 1130525563267301412) (lf 53332690018337) (lf 53332690018337)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 1324087980348203042) (lf 117660227125306) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12249124504285601153036) (lf 117661971955796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712016101) (lf 738667307118886924) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497424) (lf 8633895976193365557292) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406036) (lf 9150639026026098540640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175194345)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 9150503893848021368884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1130507970007253012) (lf 122610245066907) (lf 122610245066907)) (lf 13872496543863466164312)) (node (node (lf 86321998758028) (lf 8634031075386093895708) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 112162668904506) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (lf 3326223))) (node (node (node (lf 145137145552900) (lf 3359063) (lf 145137145552900) (lf 145137145552900)) (node (lf 32438747488291) (lf 119860995244116) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 8634112170965712289876) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234498250) (lf 8781623037976501747732) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 8265096202707324796972) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 136354877866086) (lf 118211661586583) (lf 118211661586583)) (lf 1007715)) (node (node (lf 84122774184073) (lf 6715389547731715719196) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 9150593965840568942644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 1130522263792844822) (lf 6241820749) (lf 6241820749)) (lf 1007677)) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 9150593969139103825978) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304034852) (lf 1130525565817438282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522845))) (node (node (node (lf 112711552835717) (lf 3391845) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 128657491050586) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 8855446079352376918102) (lf 1843405) (lf 1843405)) (node (lf 16175177963) (lf 1044953867785797664) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516071190661) (lf 94568200896536) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309031) (lf 9150611975841031946284) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882073) (lf 1130500272620437512) (lf 66526426882073) (lf 66526426882073)) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 8855247889082935050268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4765294659) (lf 8043699250522946633782) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 138000118136864) (lf 53332690034719) (lf 53332690034719)) (lf 2105593)) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 9150539935839179931724) (lf 14564237449) (lf 14564237449)) (node (lf 108203214782563847118798886) (lf 8781316786604770230280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 112162400469046) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 8855473095452583051340) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 3441009) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 2031736) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 126458467762266) (lf 14430134419) (lf 14430134419)) (lf 131957436268774)) (node (node (lf 118207768879251) (lf 8634058094784834912280) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120606745) (lf 8412553066105004310580) (lf 8120606745) (lf 8120606745)) (node (lf 15101272217) (lf 1130512367516958732) (lf 15101272217) (lf 15101272217)) (lf 7986798647)) (node (node (lf 18143888236557) (lf 7822338307344378200092) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 8634085132875273601078) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401323098144) (lf 1130500274633703462) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 128655343566906) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14832738507) (lf 9150566961834990714964) (lf 14832738507) (lf 14832738507)) (node (lf 61030211084363) (lf 8560262104693537964044) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 8486340038001930223660) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (lf 132507057856689)) (node (node (lf 18143619768329) (lf 112160655638556) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078634) (lf 8634031088580233429044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675162) (lf 1103503964429336596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315284696)) (node (node (lf 120956816359564) (lf 8265105201110486532124) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630279) (lf 8634031091878768312378) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 1130514568956166192) (lf 15772442819) (lf 15772442819)) (lf 3211543))) (node (node (node (lf 83572548509828) (lf 3391835) (lf 83572548509828) (lf 83572548509828)) (node (lf 10994736881380318609451) (lf 128657088397396) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1958095) (lf 9150639019429028773972) (lf 1958095) (lf 1958095)) (node (lf 9224444022773874507946) (lf 999881586956828694) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 811059)) (node (node (lf 84122707067016) (lf 8486276978811053899804) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819325111) (lf 8855464075059188760628) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 137999044313114) (lf 14832853205) (lf 14832853205)) (lf 761917)) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 15637995717) (lf 125356808634426) (lf 15637995717) (lf 15637995717)) (node (lf 9003074085041039229124) (lf 1130531064315183192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277089))) (node (node (node (lf 918828891648401540) (lf 3457383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124849165) (lf 131956428636256) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174915729) (lf 8634103164865969160278) (lf 16174915729) (lf 16174915729)) (node (lf 16175177957) (lf 8191210143922015158310) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670533) (lf 7822239225953552613400) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 126455380754476) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 1130522262853320712) (lf 66526963769369) (lf 66526963769369)) (lf 1859763)) (node (node (lf 87421711769747) (lf 7527091322972686172188) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 8633995060882726027318) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 138001997414432) (lf 123710025195735) (lf 123710025195735)) (lf 3162371)) (node (node (lf 11208532131) (lf 131952938975276) (lf 11208532131) (lf 11208532131)) (node (lf 1908873) (lf 117661435084876) (lf 1908873) (lf 1908873)) (node (lf 131407143526599) (lf 7969669054559328321544) (lf 131407143526599) (lf 131407143526599)) (lf 3522861)))) (node (node (node (node (lf 106663500726404) (lf 3277119) (lf 106663500726404) (lf 106663500726404)) (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 128656551526476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789404901) (lf 7010429357724455305228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 131956025983066) (lf 1744981) (lf 1744981)) (lf 131407344877774)) (node (node (lf 100615985488019) (lf 8855446045267516456984) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638710399003) (lf 9150422829054728552500) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1130534357749841932) (lf 1794139) (lf 1794139)) (lf 16712130743)) (node (node (lf 18143888187405) (lf 8633995046589074866204) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 8855464076158700388406) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375714) (lf 117661435084876) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758931085) (lf 8634085149367948017748) (lf 13758931085) (lf 13758931085)) (node (lf 109412288176133265261609034) (lf 7305586274501646270484) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 8043699245025388494892) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 9150639028225121796196) (lf 52232641470535) (lf 52232641470535)) (lf 17248952497)) (node (node (lf 48929945346057) (lf 123155772080156) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 8634040095779488186420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 137998775877654) (lf 1810525) (lf 1810525)) (lf 1007723)) (node (node (lf 4228128799) (lf 8265123215508996046876) (lf 4228128799) (lf 4228128799)) (node (lf 1468229559387799623) (lf 8265105217603160948794) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 57731139264581) (lf 1130514569895690302) (lf 57731139264581) (lf 57731139264581)) (lf 3326231))) (node (node (node (lf 9887652997286160605188) (lf 3539291) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 136353669906516) (lf 14966972615) (lf 14966972615)) (node (lf 7315742797) (lf 8191210135125922136086) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190675) (lf 125354526933016) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557072917) (lf 8855419034664868462636) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 138003608412254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056437)) (node (node (lf 118757524684936) (lf 6862999529118679597084) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015844192414) (lf 126455917625396) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 1130500273828397082) (lf 15101305037) (lf 15101305037)) (lf 2056413)) (node (node (lf 53328528777241) (lf 8855491083462813499420) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630345) (lf 128655343566906) (lf 1630345) (lf 1630345)) (node (lf 9003074085041038983332) (lf 1130534363252768862) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407))) (node (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079569) (lf 8855473100950141190230) (lf 16175079569) (lf 16175079569)) (node (lf 15906676909) (lf 8781650071668893925418) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 9150666019036560490540) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764505) (lf 666609718516678668) (lf 119311441764505) (lf 119311441764505)) (lf 958565)) (node (node (lf 120407060603027) (lf 8412535038512355262492) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 138004682096672) (lf 122610245099679) (lf 122610245099679)) (lf 3227907)) (node (node (lf 11476983971) (lf 112162266251316) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 8855419052257054507084) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 747672307484590088) (lf 135805726941351) (lf 135805726941351)) (lf 3260721))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 8781695141208057757862) (lf 8781397851398063046664) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1216014783430770704) (lf 3539307) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 130304007577765) (lf 131956831289446) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 9150666042126304673878) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929839) (lf 8560289168072744091736) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 9150539907251877609496) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 8633895980591412068404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 1130488178260787212) (lf 15101272277) (lf 15101272277)) (lf 2007253)) (node (node (lf 837756402579759250) (lf 8264979100320919928860) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 46734412128323) (lf 8265105215404137693238) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 1130512369127571492) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 1490998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 8634040113371674230868) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103))) (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 125359358771296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13577312605488510992432)) (node (node (lf 963870386017198226) (lf 128653061865496) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665770) (lf 8412634130898297126964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8121147497)) (node (node (lf 85837127663781805736230924) (lf 8265096193911231774748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295801989) (lf 131953610063926) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 1130512369530224682) (lf 15504023779) (lf 15504023779)) (lf 3244303))) (node (node (node (lf 1188963496839159812) (lf 3424597) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 58827026571307) (lf 136353133035596) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 8634103163766457532500) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 7969849205141493235732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 9150503889449974857772) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 8855491124144743727206) (lf 119311441649815) (lf 119311441649815)) (lf 1007735)) (node (node (lf 48930482233353) (lf 136349911810076) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074909) (lf 119858847760436) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 1130507970141470742) (lf 6510321749) (lf 6510321749)) (lf 2056379)) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 4228112407) (lf 4228112407)) (node (lf 14430101703) (lf 119859250413626) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076773038304280612) (lf 1130514570432561222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391773))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944578930204834) (lf 136353804124246) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1843407) (lf 119861129461846) (lf 1843407) (lf 1843407)) (node (lf 7315693645) (lf 8560289133987883630618) (lf 7315693645) (lf 7315693645))) (node (node (lf 86321931657349) (lf 1245208) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152566636692) (lf 123156845821996) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106603545) (lf 1130493675550572552) (lf 48934106603545) (lf 48934106603545)) (lf 2023651)) (node (node (lf 50031738724379) (lf 8412526031313100505116) (lf 50031738724379) (lf 50031738724379)) (node (lf 17181425840) (lf 136351522422836) (lf 17181425840) (lf 17181425840)) (node (lf 8265136760400524181660) (lf 1130534358689366042) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153058959936815324)) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 1908933) (lf 8412670172889455689804) (lf 1908933) (lf 1908933)) (node (lf 56631493189671) (lf 6124985639985762959368) (lf 56631493189671) (lf 56631493189671)) (lf 3326247)))) (node (node (node (node (lf 1161964990027153412) (lf 3359035) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10773132750418740527108) (lf 136351522422836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328519692063694914) (lf 9150611993433217990732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841))) (node (node (lf 13825720464) (lf 3309935) (lf 13825720464) (lf 13825720464)) (node (lf 1062946280693907596) (lf 1917034) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (lf 132507192090831)) (node (node (lf 10256777044239291973655) (lf 8634040080386325397528) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3691421721) (lf 7822257255745224917044) (lf 3691421721) (lf 3691421721)) (node (lf 14564368537) (lf 1130494775330652172) (lf 14564368537) (lf 14564368537)) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 8855274910680699322396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042021381) (lf 8265123229802647207990) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457348696) (lf 1044925281758674980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368627269666) (lf 123157785346106) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 100344827939107644646129676) (lf 8265123246295321624660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712081641) (lf 7969732107153134878732) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 100067101294636) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 128657893703776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192074417)) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 112162266251316) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 1103490770289606676) (lf 122610245001371) (lf 122610245001371)) (lf 141303956185305)) (node (node (lf 120956816408724) (lf 8855392004271011168284) (lf 120956816408724) (lf 120956816408724)) (node (lf 125907840311429) (lf 7896161328929044070458) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 1130534359763107882) (lf 15772475619) (lf 15772475619)) (lf 3195157))) (node (node (node (lf 145137145610249) (lf 3408215) (lf 145137145610249) (lf 145137145610249)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 8855473099850629562452) (lf 1695947) (lf 1695947)) (node (lf 9224444023324234498218) (lf 8781650059574266019860) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 8412670155297269645356) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 9150666053121420951658) (lf 122609976533143) (lf 122609976533143)) (lf 1007699)) (node (node (lf 119307280507029) (lf 7527046286976412385308) (lf 119307280507029) (lf 119307280507029)) (node (lf 1432179320012783646) (lf 123157382692916) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241820701) (lf 1130525562327777302) (lf 6241820701) (lf 6241820701)) (lf 958525)) (node (node (lf 12819095707) (lf 8486529180390187106332) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442498) (lf 123157785346106) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 130307766132901) (lf 1130534361910591562) (lf 130307766132901) (lf 130307766132901)) (lf 3178785))) (node (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 131956025983066) (lf 33538393350187) (lf 33538393350187)) (node (lf 1974477) (lf 9150593984532266614870) (lf 1974477) (lf 1974477)) (node (lf 15906726117) (lf 1044957166320730144) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108257235077) (lf 8633886957998994522136) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309015) (lf 125355869110316) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769429) (lf 1130512367248523272) (lf 66526963769429) (lf 66526963769429)) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 9150395794262824747036) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5033730115) (lf 8265060179407863906358) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 138000520839200) (lf 53332690001999) (lf 53332690001999)) (lf 17248952545)) (node (node (lf 3422871587) (lf 117659287601196) (lf 3422871587) (lf 3422871587)) (node (lf 15637979273) (lf 116561923440716) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643239) (lf 675614713043927048) (lf 128108608643239) (lf 128108608643239)) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 116560447045686) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314784459) (lf 126457528238156) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642341) (lf 6124985642184786214924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 6862999537914772619308) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 8855491117547673960538) (lf 14698569923) (lf 14698569923)) (lf 1080995317913796814)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (node (lf 171527438237720) (lf 8486340042399976734772) (lf 171527438237720) (lf 171527438237720)) (node (lf 136904298930329) (lf 1130514566540247052) (lf 136904298930329) (lf 136904298930329)) (lf 7986667575)) (node (node (lf 33537319477275) (lf 8043699236229295472668) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369543875) (lf 8855446061760190873654) (lf 15369543875) (lf 15369543875)) (node (lf 15101321433) (lf 1130507971215212582) (lf 15101321433) (lf 15101321433)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480331) (lf 119860995244116) (lf 15906480331) (lf 15906480331)) (node (lf 59930564976683) (lf 8560289126291302236172) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (lf 16175177905)) (node (node (lf 2214797335) (lf 116558702215196) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 8855392017465150701620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029609626) (lf 1130525562193559572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 8412679153700431380508) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849154) (lf 8855392020763685584954) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15772442787) (lf 1130525564072607792) (lf 15772442787) (lf 15772442787)) (lf 3227927))) (node (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 10994736881380318601250) (lf 131955623329876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893198023) (lf 128657088397396) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 1044917583901622294) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 8265105209906579554348) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 134700107522068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 679987)) (node (node (lf 972861642219094152) (lf 8633850931400998748188) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325087) (lf 9150611980239078457396) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 1130493676758532122) (lf 14832853197) (lf 14832853197)) (lf 14020074998952721350716)) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 13356277897) (lf 126456320278586) (lf 13356277897) (lf 13356277897)) (node (lf 9003074085041039229092) (lf 1071975466422616152) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424547))) (node (node (node (lf 918828892453732493) (lf 3178857) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974497) (lf 8855464093750886432854) (lf 1974497) (lf 1974497)) (node (lf 16175177933) (lf 8560289140584953397286) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136348821) (lf 7896026202248525037592) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 8855491092258906521644) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 1130525561388253192) (lf 123709622509781) (lf 123709622509781)) (lf 1728691)) (node (node (lf 102815008792731) (lf 7822239228152575868956) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 112162400469046) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 138002265882656) (lf 123710025195727) (lf 123710025195727)) (lf 3187075)) (node (node (lf 11476967587) (lf 1409068) (lf 11476967587) (lf 11476967587)) (node (lf 15638143113) (lf 8265123241897275113548) (lf 15638143113) (lf 15638143113)) (node (lf 131407143526567) (lf 8191029983444245594120) (lf 131407143526567) (lf 131407143526567)) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 125356540198966) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053955576194228418) (lf 9150666036628746534988) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136904835916005) (lf 7231790286609372577804) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8633886968994110799916) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 136354072559706) (lf 46734814781461) (lf 46734814781461)) (lf 1974385)) (node (node (lf 118209782145171) (lf 9150593950447406153752) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 102266661453876) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 1130485979774369812) (lf 51133398212635) (lf 51133398212635)) (lf 16577781975)) (node (node (lf 33537319477269) (lf 9150503880653881835548) (lf 33537319477269) (lf 33537319477269)) (node (lf 14295867589) (lf 125356540198966) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (lf 3260685))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 15436529831) (lf 119860458373196) (lf 15436529831) (lf 15436529831)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609002) (lf 7969669061156398088212) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 8265060173910305767468) (lf 3691405347) (lf 3691405347)) (node (lf 65427317907527) (lf 128658162139236) (lf 65427317907527) (lf 65427317907527)) (lf 9445818464107210014896)) (node (node (lf 18143619751945) (lf 125354795368476) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124085) (lf 9150548929844295155764) (lf 4094124085) (lf 4094124085)) (node (lf 6510321755) (lf 1130493676490096662) (lf 6510321755) (lf 6510321755)) (lf 1007707)) (node (node (lf 6375612447) (lf 8412697168098940895260) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504854511682) (lf 8412679170193105797178) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930430971973) (lf 1130525565012131902) (lf 59930430971973) (lf 59930430971973)) (lf 3162395))) (node (node (node (lf 9887797112474236461060) (lf 3277151) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 8412697199984778100822) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 8191327228716233981974) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235091) (lf 126454038577176) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 119858310889516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007267)) (node (node (lf 118757524668552) (lf 7527082315773431414812) (lf 118757524668552) (lf 118757524668552)) (node (lf 17248542897) (lf 8855491096656953032756) (lf 17248542897) (lf 17248542897)) (node (lf 15101304989) (lf 1130507970409906202) (lf 15101304989) (lf 15101304989)) (lf 2105589)) (node (node (lf 53328528777233) (lf 128653330300956) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143175) (lf 131953878499386) (lf 15638143175) (lf 15638143175)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 647185) (lf 3391851) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327248) (lf 126458199326806) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 15906480301) (lf 8560289146082511536176) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957885309074) (lf 112160387203096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322647) (lf 131952938975276) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 1103463281961631756) (lf 15101272279) (lf 15101272279)) (lf 958549)) (node (node (lf 120409073885339) (lf 8633895967397272535068) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 8634031089679745056822) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 1130494776941264932) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3252619)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 119860458373196) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 999873890375434248) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 12175256455500821782594) (lf 123158993305676) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9076843046387410583718) (lf 8781541966586139164680) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 8781650096957661364312) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 8855256909476329340980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 137998104789004) (lf 136904298930389) (lf 136904298930389)) (lf 2007221)) (node (node (lf 981871590655615122) (lf 8412553052910864777244) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042021443) (lf 8486466144289054965814) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1130514568150859812) (lf 1843297) (lf 1843297)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 112162668904506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132458639373) (lf 8855401042256591503444) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803301) (lf 8559955859918876213260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 126458870415456) (lf 121510599237781) (lf 121510599237781)) (lf 1657386792662171696)) (node (node (lf 963870386419859607) (lf 131951596797976) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 94905178124558541550665754) (lf 8633995059783214399540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8121147481)) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 136351656640566) (lf 15369543813) (lf 15369543813)) (node (lf 15772459235) (lf 1130514568553513002) (lf 15772459235) (lf 15772459235)) (lf 3260687))) (node (node (node (lf 1188963496839159812) (lf 3473749) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 58826892337187) (lf 1671244) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 8855464092651374805076) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 7969885233938512265236) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190509587) (lf 8633778871607937433624) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 128658296356966) (lf 122609976631495) (lf 122609976631495)) (lf 974947)) (node (node (lf 5972959257) (lf 1277980) (lf 5972959257) (lf 5972959257)) (node (lf 4094009373) (lf 8412724202890844700724) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1130512368188047382) (lf 6510321741) (lf 6510321741)) (lf 1007725)) (node (node (lf 6375596055) (lf 8855446047466539712540) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 8412724206189379584058) (lf 15503843527) (lf 15503843527)) (node (lf 107598678058756990325784612) (lf 1130525565549002822) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440925))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 128655344099490) (lf 1753174) (lf 128655344099490) (lf 128655344099490)) (node (lf 1974479) (lf 8412724221582542372950) (lf 1974479) (lf 1974479)) (node (lf 7315693613) (lf 8781650062872800903194) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516339658901) (lf 6715389545532692463640) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8634103141776224976940) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1130494775062216712) (lf 66526963769431) (lf 66526963769431)) (lf 2023635)) (node (node (lf 50031738740763) (lf 8486313007608072929308) (lf 50031738740763) (lf 50031738740763)) (node (lf 2097328) (lf 102266795671606) (lf 2097328) (lf 2097328)) (node (lf 1826911) (lf 137999715434528) (lf 1826911) (lf 1826911)) (lf 17249018097)) (node (node (lf 2617548835) (lf 102266124582956) (lf 2617548835) (lf 2617548835)) (node (lf 1613961) (lf 8634031101774372962380) (lf 1613961) (lf 1613961)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1474612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 125358016593996) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243941) (lf 5682263784414951669772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 136355548954736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (lf 132507192058063)) (node (node (lf 10256777044239291965458) (lf 9150548914451132366872) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8120623157) (lf 7896044232040197341236) (lf 8120623157) (lf 8120623157)) (node (lf 136903762026649) (lf 1130496974353940492) (lf 136903762026649) (lf 136903762026649)) (lf 8121147447)) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 8486484158687564480566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517664) (lf 1130534359360454692) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164140578) (lf 125356808634426) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12249124504285601103884) (lf 8412697198885266473044) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117024664621465828) (lf 8560027917512914272268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 7822257251347178405932) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 9150666047623862812768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175194289)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 8043735278220454035508) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1130512368053829652) (lf 120410684874907) (lf 120410684874907)) (lf 9445854497302812360920)) (node (node (lf 120956816408716) (lf 9150539909450900865052) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182341) (lf 8265096210403906191418) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (lf 3277077))) (node (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702001000833058) (lf 125358553464916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1695943) (lf 126458065109076) (lf 1695943) (lf 1695943)) (node (lf 9224444023324234301610) (lf 747680004065984534) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 8634031084182186917932) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 131957099724906) (lf 135804653068439) (lf 135804653068439)) (lf 1007667)) (node (node (lf 119307280507017) (lf 7822194192156302082076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1432179319744348190) (lf 8486529193584326639668) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165)) (lf 893021)) (node (node (lf 14966579355) (lf 8634103132980131954716) (lf 14966579355) (lf 14966579355)) (node (lf 1630405) (lf 8855464078357723643962) (lf 1630405) (lf 1630405)) (node (lf 128108474179749) (lf 1103509466550960216) (lf 128108474179749) (lf 128108474179749)) (lf 3211553))) (node (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 1785946) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679505) (lf 123159664394326) (lf 1679505) (lf 1679505)) (node (lf 15906726093) (lf 1071978764487606304) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136316053) (lf 9150395792063801491480) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691307031) (lf 8634112148975479734316) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332377) (lf 1130514566271811592) (lf 53332287332377) (lf 53332287332377)) (lf 2056371)) (node (node (lf 10404369013426501156891) (lf 98966515908636) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 5033746499) (lf 8412634131997808754742) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 138001460477984) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 2105585)) (node (node (lf 6644097059) (lf 125355869110316) (lf 6644097059) (lf 6644097059)) (node (lf 1908953) (lf 8634040108973627719756) (lf 1908953) (lf 1908953)) (node (lf 131407277777063) (lf 6124994647185017716744) (lf 131407277777063) (lf 131407277777063)) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 8855491109851092566092) (lf 120410416439491) (lf 120410416439491)) (node (lf 1621357445551800420) (lf 6272559594774731063308) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 7527082324569524437036) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (lf 131957436268750)) (node (node (lf 118208171548823) (lf 8412724187497681911832) (lf 118208171548823) (lf 118208171548823)) (node (lf 171531867439128) (lf 8633913994989921583156) (lf 171531867439128) (lf 171531867439128)) (node (lf 16711884953) (lf 1103500665357533196) (lf 16711884953) (lf 16711884953)) (lf 16712130791)) (node (node (lf 15944730714125) (lf 8265060165114212745244) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 123157516910646) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942040) (lf 1130511269750145062) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 12215181474) (lf 1523770) (lf 12215181474) (lf 12215181474)) (node (lf 13758980237) (lf 8412724220483030745172) (lf 13758980237) (lf 13758980237)) (node (lf 61030076801099) (lf 675621310113693716) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 126459138850916) (lf 52232775720983) (lf 52232775720983)) (lf 17248952553)) (node (node (lf 48930482233367) (lf 117658213859356) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998013082) (lf 9150539922645040398388) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224362949183415074970) (lf 1130534358286712852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153058410180968664)) (node (node (lf 2214846491) (lf 9150548916650155622428) (lf 2214846491) (lf 2214846491)) (node (lf 1468229558850871362) (lf 9150539925943575281722) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069)) (lf 3277079))) (node (node (node (lf 42333143932933) (lf 3473755) (lf 42333143932933) (lf 42333143932933)) (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 9150666041026793046100) (lf 14966972619) (lf 14966972619)) (node (lf 7584194667) (lf 8781388851895389683734) (lf 7584194667) (lf 7584194667))) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094074917) (lf 117659287601196) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571222) (lf 137999850315814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 111830139851395718072385586)) (node (node (lf 118757524684948) (lf 9150359765465805717532) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819292319) (lf 125356405981236) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1130494776270176282) (lf 14832853149) (lf 14832853149)) (lf 2105595)) (node (node (lf 999903581552459926) (lf 8855473069064303984668) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1777863) (lf 8855491099955487916090) (lf 1777863) (lf 1777863)) (node (lf 9003056068993060733092) (lf 1130531064717836382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173))) (node (node (node (lf 918828892453707908) (lf 3211625) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238057828838834188) (lf 1835104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1843345) (lf 125358687682646) (lf 1843345) (lf 1843345)) (node (lf 16175177901) (lf 8781650069469870669862) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283269) (lf 8264961083723387158552) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 9150638997438796218412) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 1130531058946473992) (lf 14564384981) (lf 14564384981)) (lf 9224480056518695862450)) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 7896161326730020814902) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 138003205521440) (lf 123710025195679) (lf 123710025195679)) (lf 3195139)) (node (node (lf 12013838499) (lf 100067638165556) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874094915720) (lf 8412697194487219961932) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 127008828350631) (lf 8559964864919107715080) (lf 127008828350631) (lf 127008828350631)) (lf 3211569)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053962173398221003) (lf 136353133035596) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187981) (lf 3473779) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 9150395803058917769260) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 8486529217773582450784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856946225)) (node (node (lf 118209782210711) (lf 123155503644696) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115739) (lf 7822338320538517733428) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (lf 16577781943)) (node (node (lf 85837127663781805736280084) (lf 112160655638556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 8634112154473037873206) (lf 15369609413) (lf 15369609413)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375714) (lf 125358016593996) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 8781325800401094754324) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 8412634126500250615852) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 9150666049822886068324) (lf 52232641372183) (lf 52232641372183)) (lf 974965)) (node (node (lf 2214797333) (lf 126454307012636) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 117659824472116) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1130494776001740822) (lf 6241869909) (lf 6241869909)) (lf 1007675)) (node (node (lf 2080595991) (lf 8486484144393913319452) (lf 2080595991) (lf 2080595991)) (node (lf 13893165251) (lf 9150548933142830039098) (lf 13893165251) (lf 13893165251)) (node (lf 57731139018789) (lf 1130534361105285182) (lf 57731139018789) (lf 57731139018789)) (lf 3195163))) (node (node (node (lf 9887797121270329483268) (lf 3318163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102266125508770) (lf 126458199326806) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040845519) (lf 8634058128869695373398) (lf 16040845519) (lf 16040845519)) (node (lf 7584194661) (lf 8560289131788860375062) (lf 7584194661) (lf 7584194661))) (node (node (lf 99516339626131) (lf 128653061865496) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 8412724198492798189612) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (lf 2007251)) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 1556656) (lf 9150639001836842729524) (lf 1556656) (lf 1556656)) (node (lf 14832804045) (lf 1130512368456482842) (lf 14832804045) (lf 14832804045)) (lf 2105581)) (node (node (lf 10625473221738958618640) (lf 131951865233436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564253833) (lf 136351925076026) (lf 14564253833) (lf 14564253833)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135)) (lf 3227943))) (node (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8855491115348650704982) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 8781650074967428808752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230218758660702340) (lf 7896161310237346398232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 136350985551916) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 666609718919331852) (lf 16711885015) (lf 16711885015)) (lf 958517)) (node (node (lf 120407194820755) (lf 9150404801462079504412) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973726) (lf 1130496975964553252) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260675)) (node (node (lf 15235080355) (lf 117659824472116) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 8412724216084984234060) (lf 58829040083011) (lf 58829040083011)) (node (lf 135805189808295) (lf 1044909887320227848) (lf 135805189808295) (lf 135805189808295)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p32958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c54797802d0046370c1f38cf89e5f1d0c3a0800d06d210846e6836d06de370c1e78dc89e2b07a421d84371b863734016836d0019377605380ad1e9e359236dcf37049a363c6cf81e7025a3d6c12187451e5e36dc13e8dad05361b6c6ee835b05ce08ac3ef88a30f4a023421f80849bbb090c096827d1b5a0a6c0ea81d11bb6354479380850f4a1df43ef82ef1e651b6e6cf8243025a3cbc6db827d049a1bac37782051af6363c7ad87590db6025467c802f1ea207446a88f1507ce370c2ec83f305de28742df8ddc9ea31d1437786ed0dd61b8c1ad808d089a113c1f38053060e0e047a2c11100353cbe6cf824304d23d1479780991af53d167ad843f1e4e02340ea8dda9e5f0a547974f439e8a1f6a79fc1bf02110b7e45887da849b04b412182831eb104b668d82431ec235ec049875b0eb20b7c6d6828f1ea23d0c0ea81d1039a376c6a88d65035e064c126812b026604b47b2424d815a3c9c79a87411e7e021414d8d9f046e0b9c08487b30ef21efc0b5824d13b93d0e1218f611af6346c134874506b60b9c7b38f43031e064c7ab8d649e87024c79a81df0f9a1f3c3ba87790f621e6402d8001003a009c00f81091a6e33e47a18d509ecf04ac09f81431ecb34dc67c803d1db53d463ac824305be0a3c6d68d1b1af6024c79a8f5b002200540f98f4f1b3e359414d81931ea23d740958053028633e27a8cd1b048635ec00a8f4f1aca064c16f8dad0eb20a3c0f98d9f053600640498f350e861d0404581d503a2108c6ed8d511b9a3c9c056851f1ea13d8e45987be85bf090c7b087450e8209ec1338011002a3d3c6c7824304d21bbc36d82df1a3600a46bd80931e6a1d6c6b281af0326016c496879905b61de469b87cf01f204ac0ef4f618eb21d143a0828d05223d7e0fa82669eb7090c1568f598eae0d9a7aac8b110493d460b68f1b810a1efc122c8b30f45090e4fa8f411b5a35ec79a8f1b010e07540e881cd1bb635446b28f27026a3cac05682430126025468d8cf9005e01cc2128437087637346e1851f06da05b420387c3111620da121c7450e823cfc0428243048a2f6a79fc0ad1ea13c7e04c8f5a9e3735ec3ab8f1f1e363d641b34f1f9af604ac09f81431a6e33e401880530eae3c7a78dcf411b5a3d5478d82f91b3e0a6c0f582e71af63cd479f808f03be1f343ba87db04553cfe7a08dad1eaa3c6c17c8d9f053635ec79a8f3f1ebb023421f8f5b83be021479687cc9e7f35ec04980951a3633e40178f3e9e373d541738d7b1e6a1d5c6a8813506ce3c6c08487b10eea1f347ac81df011e024c04a8d1b19f200bc159846d00e53d660c78f571aca3cac0c9809d1a353d5e3a2874303113d563a2835a9ea702b40428f518f421e8c3d287750ef21df43e687bf0f6a07840b6856902153d3e0e68f169e9b1df43c7804c9e9704247a4c0451e8f1ec47a2c8b10f153d0e0a58eda9e831d143a082629e7f023423080729e7b10dc20f4f1b814e02b478d4f3b8f061f8a43ec8b910f93ce63f180850f061ea2114c7450e863cc2110c221002208a279bcd7b1e6b06d43a28743036e06e46b28f311aa13cce0f5822a9e6302e40c64f2f855202143fac7f51e5b22c43d04f2b831e06440c98d371a363ca601b806e9e4f1d0c3a0844708863c966e48ed91b993c8e3a2808706b53c860f98236912b07cc11c47878f0e225278fc0a106cd3c760098019043d3c6e78b8d649e331d6c37686db074612a278bc7450e86063278ac6ef0dc60c1a789c72102320b2c1824f118e0a0e742af84a88fff1ffc4064f0f83fa07fc37b4f0d8e02142c312872e8f131e244574f0b82320c1a784c165033d200645c88009e0f039c77ec70705820b822c8c7550b223bf445b4f058e363bda781cec900353c062c786fd0902218c42284a09dff039c38082c305c13bf645c88609df71c1424384fb0ac203a425547ff91861ffa77cc71909fe3bde3b587338e021cca44ec89d0dad3bd63e3884591562112779c7010c421c5c3984ef190b2219c4094eef9082214646188509ddb1b5c42a88ab11393bae420884b9186212a774c745066a0cdc1678260900722ac40142b185620232772c5631dc93b9e10182609dcb018c0d74ee38e2a13a408384c09dc31c0c2e98763095107de0fb81f506713b7e19c8edd83ea0982263c4cd098e030a76dc0a100a5136e1bc84da9db311541bc84229daf1c1c16f47378ed21cda76ac7db11621fd219cc7450671205e45888169da720ac768c88b0f6d3b3e16182de9d9b1bec2e58ecb8eaa21b445588ba9d9307dc0fc86f69d8f115c2114ec588be0232761c0b709313b0637286f109ad3afe3b587369d7b1c5c39a4ebb816203ea75cc5110e6d3ade38087369d6b036c108801a89b7115420d44d589b61b9c26a457f99de147c67a457d8afe022c2be4eb388a21602758c44d08353abe24884930dea1b7c16f8ead843a085400d4eab8ac61d92754c5410e7a100432d85231d4f1d544288ea5918622d2751c1fb04bd3a86453886b917221aa74fc7550fe2225c45e4e9d8ab61d9274dc73d0a8210042934e998bfa08fa74bc53d0a493a56232847701193a4e060818698d71bc437382370c0d309e6138c3d09c631aa613c4e709da309a748c48b091a006a747c65d151508fe0fd823e9d1b14f439e8569090a148a745c6610a8e10a2395c6f90e55) (ReplayFast.packedGroup 6 0x6d4045875b0e861d043a28095026634940ea8d551aae36747d58f591b02367c6c98d9104ce400400c8d0d035e108c0c98d9b1b33147c49c4d93853e02143d087a51162228c3e687b51b3136060458d7d8e823f7a6aac2ef0266025481481b5205a36046db8d5b1aaa3ebc6be8d589b0306d48168133012a02b47fa8feb0f621edc0c988b111161e2c3d387e1205e36040998095036a40ac6858faf1a1e35f614d8f4a9a4b04cc04a9029036a364c692902d1afa35746d780ad1fea3fac3d8818f032622c4688878b008e3e740118d829afb06d46c98d25026602541508f4a9a4b364c082902903ae04cc04a81b51aae36540568ff5206a3fac3da8d0d031e06444518d251032347c6be8d91053a40c6190834a9b270bbc8184d7d84d2400413f8d931afa0a5c81bc023055201147d387f8a06b40a46ab8133012a06d43a087450326077c81987d30642222c6c8879d04c609a400f805aa06702b40b587cf8e861f043df88a311661ed43e7810b03c3078425985870af940c61768d94a05f008c0224db1803e36c26dbc133012a40a40da808b0e82079c7a58f6f0546217c6b287e31b6d40b60998095052a3d2a6dbc22f0bba1a6a6d8c19300b536060da808b0e8236040f5829b010a08cc6d885dd0d3636da815c133012a06d404587411e96011414a829b0546000c0118d81045e40042ee869b1b5940a60e68fd8a04f022c3a08441088a371c6ed90258bfa1a6a811c7cf03bd408601280469f571d0c3a08faaa03f0a946d6501d81161d0c3a08d871db2108c6c28369203712fc1da501985da368a80bc5dd04713e2e3a087451e6608ac7c58d6a9e973dbc42f87e30456001c0018f4a9edf1e4c3dc8f6ea02b112c7934f519ea208c2809cd751db235ca808c7a7201f222c40d500d9ad63ebc6b3500b8d720aca804d0011a05401e3a187410886111c6a48ed91a8d40163a28fd09ecf3d9c3e04d818e821d146c08f5f1b413ebe0fa8faea007074c2618122905f207c41750018e821d1413e82629fff07d410f47ad8f460212010c021012a064402387ad01ad3ff61ca8eac9f5f1d043a2827b04c935de7d781de9a9735dc6a54ffb807a07cc10f4ff9864205aa7fbc09100b6011c7d3879a9feb02b40844ff38642093a7f8c53d090a15a42924fef8ad2329278bcf17016606ca7f6c7410e8a04b2407c8b9101d3fae04a81b903be04247f4cf670fa104be78b80b3045204bc68e813d1a753f9e4518829076d3f960cb89dc9f3b02741418f9c8fdf1fbc006885f0f013f8e3aa88a7117222da6bbcd771a76051466f4d77827604dc6714d4b9a9635dc0998cf29edb021c7b64fe186de0ed27efc6af0d2d3f76340860a8f131e2442448539172214a454c8ab11513f6e3d48084908722e44214fd98eae0d8a7ebc4231b753f563a087451e6608ac7c58d589fa736ec2228dbe9fa307341ad4d218eae0d82114c1cb045104be099812f1a413f3e3a084530d561a5a3d6c7ad11661e327e6cd590c7235822bfc57f19c13f2e1538f589f93114c0464fc788be16027d5c44708863eaa794c0b31e9d347e0438f28832f065c68f8d010322341268fc19b0326347a0cbcd211aa6065c6834fc58146014a7e1cd75037235227d1cfa31a7206dc69d4fc1836a35ac0db81b91ab208a46a04245810a09143f447e791621f9a7dfc09b00a53ef63a187411b4e3b646d24fbb8e861d0420f8437084a007c02e4fb983d6179c1194fb7810a3d447994fb591461f7a7d9cd411a4e33a47d8c12f02113ebe3e88fa791461e3a6cccfa70e861d0408584b303c6161c2be8d9d097e15a46cc8c991db218e46cd4fad8266077a7d5cd9b1db236627d4c0851eb6043a7d3c0a7015a3e9a406c8c310193e9e7a78d569f4b022c1ad44378e861d0476c841f086e344a7d1c1b9037e354a7d0c74117453e7e3a187411aae35842f38ed91abd3a9636b87551d4a22627cec03900dd3e6e0f58f8904a21f747ccc8b30fd13d467a887de9eff116c7bf4f97836e064c042805d0f4222c43cb4f95807601ca7c9c02f00dd20963a28bd48eeb007c3c18049045a1e2c0058775104a0eda79ec44d1e793cb622284491b891e1641780850f0a1eaa3c1c7db0fc61dd43c1878b105a3cb27c8c7a501091df604287a10f4a1dd43be878b10523cb679680489f1f228c4144f8d8fc6217c4164f8b83ca099a7c4c1eb04593e1e1b783b69e7b1d0c3a08f3c9f0b0dbc25f83bc9eff1d0c7bf4f838bce0eda7c0c01504cd3dfe26685849b631d0c3a08445089236cc76c8db09efb18e41b7851f08193dee76c8dc69ef31ed40844f77814e02b47a78d589eeb357c76c8d609ee702b479b4f71812e04e404287a10f4a1dd43be878b0f6a3dbe022800102113db601880529ed711340464f699eb6021279bcf3701093d9e45187b49ecb188c35e4f5b8f6a3d4645187a49e6f1e9c768810898bf12fc62f4f358f061ff2797cf2f1ac6071c69c4f2f837e070c6a64f2d800a0eda6eec6391a91370e45887b08f87008c04a81330ef301140428f2d0f15093644587c284871d04546402d8eb21d143a08243049a1b6c016828b025b07ec133402d8db61d143a18741005a0d6c04581d5039a08dc6ed8d650032108c6e6851f14dd00b6121812d049a363c13e8dad03d21b6c17382f91aa235ec79a81351bba04243d987790eee)) (q (ReplayFast.packedGroup 6 0xdbc6b58d99207e40ac6d5851f081a15bc5e2816d0ae218dc3198589063e0c6c05784bd1d4940fe3d088b10f163d643cf8fed031e3e746bf8023009140f66c0902520761e7c7f69009036a407c04287a311661fa43df8321207a093c134903f00120dbc0b58d75031e06440c98d311a3e345281ecd81204a40ec190879f1fda40240da901f010a1e9c445881b03ca3fb480f903d046d40fe6c0902520760c843cf8fed201206d46c0901f010a1e9c445881b0f4a228c41483b70bba08f481ec2e7069540ee3cf8fed205240d61218fcd1ac940ce31c840ca0630c6c752502b8f3e3fb40da902a9b331e7c7f68d6b205235640da875b1a1e06bc0c98d991b5640ae0e98fad1a8136663a18d98a03f0a7480f5025a01236043cf8fed036a022c3a18741084640ac6d682a5204940ae804879f036a0a74812c085201b1e94451882906d2006480b83b6a01336041d9879f1fda40a40da8449088e3c9c6b28dad005a376c79e8dbf03a6346c1908d7b1aa2064c803c133206536066c08f589fd704e40854fe79e8e042a7ebcdb71af13eee31c8bda9f3f1d048124405853a0c84004800b02e2101412a4f8b853a35527c1ced91b953dee3cf8fed1b46022c3a18741004607a4006825106d218e47eb4f7991463de27bac1331fd53cb60998ff49e4f3cb46e484411b9936c66de81d31a89365e3d080849b2b1e3c45187f90555206679e8dba8f3f1d5c40c81d106ca022c3a08fdf0f3d35a66ac8d4b83d63ce26a1c7430e82110c2238f749a7f025c3578d6c8feb02143fa82aa8f3f20640e8879f19af335c15182a51b29335e6cf82a11b7d1e7e69f881903a21e7c0da87410e8a335c6cf8d7b1b7e376c79380850f4222c43c58d431b5a099c0fa8d8f028640ba6a1d0291aca06d479380850f4622cc3f487bf0116021c3a18741064207ac12782691e5605ac0b780010a3e373420f84251f2e3cf468d4cd79a7e20640e8879f20521d0c3a08cd71b3a36f46b18d431b560c846a5844508923dec6e54d4b9a8636ac0f581b501161d0c3a080850f461e9445988a30fd220a412a86391b963b642118dc706d23e0a6a1c1b501161d0c3a0874504ce00640fa84231b16372c01184451a19335e40c81d10eae0d942258d3f205206d404587430e82335c1218d431ab23f3404286391db2108c3d28f9f1a96357a6a1d029036a4004682801f1a1b0214685c7a111621e2c0244cd7889634fc40c81b50e821d1404287a10f4a1e9c45888a311161e2c41487df10ba34346a18cd71ad235d46b5900d0a3e099c8178571002a3e2c09584b305ce049266bc44b1a7e06d404287a5114620a46868d430f4e222c42e87a111621e2c3cb87410e8a335c685851f1b4e098c80082691b623452685cd3f036a15bc2c58d0b1b4a0f5c6d44d0ba0521d6c3a190011f5e06bc4e081db032640bc6854d4f8326270266bc44b1a7e06d404287a5114620a46868d430f4e222c42e87a3116620cc40c81d10e861bac37187390e8a0ecc3058d4f19ae36546cd851f06de10345e285710ade324c2cf8633063e0c6c25e84bb0b123a926a7c44b036a02143d288a30fbe1d043a285e71a9e099c0f2822c9a9f1d0c6d3851f1925350e04587430e821d141fc842300320da41338d911f063ef2686c44b1a7e06d404287a71116206c3d288a310521e8445887971032074404587430e82350c76c841f084610941b483731e7a353c6868f831a26064c7dd4d0d9b2e3434012819300b9353e6b48f831ae5350e0da87430e8235548158dba9a4b1d0c3a087451a4a35ba69fc81903a21e7c81487430e821d1404a80970122354c6b78d791af635b468390011e7a35ac692cd75064218e428f8bc290331e7c69281b50e821d1469f8d4d1032401c7f38d4104ce00648188d510546353c79c8097012240246a14d4f81161b8c37685dd0bce17846a38d4f079a0f7426b50319a4a1e7c6a6808b0e8234fc8038819036a1a6c34b85dd206a3ce414a90309e733ce41164fe79a4a1e7c6a690071a7e20640da808b0e820a6c7f38d510d361a5c2ee822d0fc6217c3d48085206b025c818c6af1a853f9e6928d3f05361e7c6a69007205234e43a187411fce3524815c51f0c7232627f3c81901161d0c3a08ed90846351c1b485e7076e20b442f87e30459352e1b48fe68f3f34940e98d3f103240a469c81d51a8a0a8469d8095036a022c3a187410f3e08b42ee902b0d36350c6a885e71a8e3b646a48445010a1e843d188b111661e5c3f48d4b1a820c8431c8254a0571d5c153836490331d043a281e503d6099c6a0479f83aa1d5c1b281d31a4a40a469c8d3f03aa351415081b50fc6217c3ef88a310321e7c6a58d411aab0c841a64d4ba052074c69c8d3b012a1d043a28263200209a46d88d029a4b06d46928d551a960a84178902b2076024481a8f8b1a0e1f7c80088a31ad62064818503b85e20a840da903982723d2a809c7430e8211142249012a06b0d246905011a022021276aced5046140ae1509029036a3f543ef88a310320d3a7d5c22d1dab3b541554d4b9a4a36dc6bc8d5501161d046a5829505360a8c6b68d6b1af63d0415786969a9740a46a982ef1a9536de0ea8d6e913722e444d86d69a9702b408281b500863e2c3f1885f0f723fd40878d4b097e0f5c6b94daf82723fd26c9c269049d35566b48d25a052) (ReplayFast.packedGroup 6 0x2bc21b802d053e35ac0e88d4102663d647de8d830322021c3a1818f0c66064c6878f9d006e347c6bf807100461094022878b116220c42058685055e326a004cd810f3e3d640578d8303223fb40da87430e8202143d188b30f7e20cc7ec81d1005a1eac0b68009015a351c6a08ed9206635223d5c7410e861edc76c8f590f5606d404287a3116620cc3d088b10f16064466c8d3b1aea04e43e7c7cf206533663a087431db2063c0da80850f4622cc41987a111621e2c0c88f59032634f409987cf206634547ce87c31b0d1f3e00280468f6f063c0578f59036a35cc6a3819319b11eae0c7879f1fda06d46b58d410326343c7ce87c31afd1e3e1908bc4849f35ec6df8f2b064209a40b88007049d094e3d5808483c30c843a087451f75075e6a6851f1a910646057879f036a022c3a1874103ae07540e98191086e07843c783fb1db23e7c7e983210f6e401c12947b79aa211146a443fb83a60754057879f1fda06d46b98d4707f602b409987ce8f1f3fb46d28f9f1a0510de21b829d053e36e47cf8dbe886f3fb46d18da51f3e407a0f0c19103ae074c0ea80af0f3e3fb40da808b0e861d0404287a311661efc3f483fb1db23e7c20481e102d6001c05682551bba35420f0c1d7032210243d288a30f6a1e8445887cd03aa159c0da874302d20c840f044098f4222c43e6879f1fda40ac6b543fb9a8e36946dc80ad1ff106460eb81d302ca102404185890322094e8098d7a83231e7c7f680af1a06020c0b2818f1eb2022c04381910326094c22284371a9234c468a81331f3a347c6c38269004607a412787eb11461e3c02342538326020c0b181650e821d143db8f2b1a36100c1fd826905062ea41298d8f1e2a1fac451877a9a073ef42228dac8b1302bc7ac879f1fda022c7cf8d731a8e369409984bd1e9a1faa204c1d703a607543cf8fed1a56102480f8db08813075c0ea81d31a5605940c780af1eb206d404387430e8202143d087a30f4a22c445988a30f9a1efc3f488330f6a364c25e8ed90b1235ec6db8d75080a18e42048253084a016413480751a0d16260b18165031e074c7ac879f1fda06d43a1819103261624099831f096615f42c381e28b1334746818f9d0b1112f60c78d730322064c6978d131f3a347c25e8d849b271e7c7f681b5010a1e9445187b51ad6350409990191fe934ae0c780af1eb21e7c7f681b501163e7c6b98d471b4a36e40c9829d19b3344c7ce87c31b09075e0578f5920521e7c7f681b502c2360c66c81d71b0200b414f80850f4222c43e68d2b1b2635347d68d789b2734ac3cf8fed015e05848148cd903ae3604016829f1eb2360c0da87430e82147c7928ed91aea364c6a44f25815e06d46b98d471b2704cc7a94d2ba0521e7c7f68f59015e360c0da816119b2075c6c0802d053e02143d188b30fd21d0c3a0818f02ca364c6958dc69b2705940c790290f3e3fb47ac80af1b0606d40b08cd903ae3604016829f010a1e9445188290f4622cc3f487430e82147c7928ed91aea35240c881931a6234547ce8d1f04d2364a792c51f011635cc6e28d99832610da66cc79f1eb202bc6c18fed19b1360e04587430e8235f480a8dc7204e3e0a66cc16103a218dc14e81b5010a1e9c445881b19b134ae6bc8ed90322064c6e58d351a3218e468f826904a533667c586368f6f1d0c3a08f248c6f1d0c3a08db91b7a3b6428f8dba82c33ef428f8daa815f40a43cf8fed036a360480480af1aca356466c829f010902be3a181610e8a2f140b08f7d015e06d4695863703aa36dc8038d448c6f3df48048d8120521e7c7f681b503ae00b431b8085053e1edc0568d408c6f34ac6c180ad0c6d34ae7be90091b02058c69581d50f6e36620b0c1611efa02bc8048d8120521e7c7f681b5201a40740428feb07661d0c37186ed09ba075c7bd802ca03b3df40da87a10f4622c4459878b0f7e05b400080ad1a76050c023500d82c23df405790091b021e7c7f681b502d2360c04287b71fd707546d8cda3053e36fa3dbc79f1fda40a40da808b0e861d040eb802d053e35ac6a08dab097e147c18f8da70f6e108c445836910560ed26c1c0af036a1d0c3d087a51162228c3e687b51b06159c0ea81e19b6e36c409981e1063d360e3d288a30f6a1e8445887cd1efa02bc0da8d831f5a18de7be90090f3e022c3a187411a9a147c31b8d489efb02bc8048d810f3e3fb40da810503a236c46d18dbf053e02143d188b310663fac7be8dba9fd71e7c7f69009036a02bc6c08dbf1b460a7c042808b0e861d0431b416182ca058469581d51b0234ac01681d107661e7c7f687430dc61bb426e8d991ef70a7c6a08dab097e31926cccd2b03a23d640c780af201206d404287a10f4a22c4451878b0f6a360c0c98d3d063e12fc68c8f9d0f86362a69ecd0302863e748178d3c9b0706d47eb8d3b097e3faa695c18f015e40246c08f590f3e3fb40da8da31b7e35bc14f8191032602146958d110f463e7468f88b31b0609a43bb87e91ef5364e127825303d2363c6c586392039349e1828f2099b340246c0879f01161d0c3a0903b0c6f403421146339ad6064469345899a82340c69e8d1f097b07a46c9431f8266042a18dc1e904de093a057c79f1fda40240da8d81203e02143d3888b10ba1e8c45988330f7e1e8445887cd0e861ce43a29025207640f46d68cd91b4e))) (q (q (ReplayFast.packedGroup 6 0x1ab430341d78bce3ce20b0c4510b0902be1788f4a80bf02b41788fa880bb1d0c3a0805d02c2017c76c8dc7015e07840eb8dbd080a376c14f844900121d1404287a511461ed41a68d9d06b60b9c17c8d791e5a35321a6c29f08920ff20ebc1e103820c840eb41e1812210220ebc7410e863b646ed8dc708920a7c04287a111621e2c3d288a310521f7c0eb87a71116206c1a641d79bb60a7c6e38449001236740f585e704660edc1dd82e705e200142598d4d008e04ac09340af80ba05846ed87410e86017c76c8dc7089236ac0eb81e11b7a070405741d7884a017e0b0805f012a35e202fc05d02c2376c6e5844502be00243a2805f1b7a07846d5829f0a3a36741ad82e705f235e40a18f2f1ee6075a28ec05d02c2376c0f08dab053e0ff6004874506b635e417381b71f6d078600487410e8a3fb46ce826706b60a8c0f282e704561f8c42f87a9080a021202fc05d02c2376c02f8fed03c236aa02fc05d02c2376c22281c1054a02143d188b30fd2367402f8dab0c72058e19081eb04a9017e0b08d9d00ba376c22281c1054a021428e852119b6017c6da81630d3e1a846eb83fd07b2371a1fec44503820a9404287a511461f7c41486eb0dc61ce41d9836f0bce182c79c83bd046220940f681ef0e2a40c20b1c2a50fe9017e3d188b30eee1e84458879702c21d043a2900104c6099c68c826903ca007c02f805b07fa058c006416182c23d622c4c46f011905860b08009097b113421dc0a5011910de0168dbe869b3fb480f834c884b00240478f6a88071134211405f803e017a125c68313b1058602e851f1b9a092c6d3829f202a070c0b0808502d302546ba416180ba147c6e6824b1b4e0a7c0e180090e8a1e9445187b50fbe05840b48dba82c31e9c445881b02c1092e02e851f1b9a40540e1824b012e02446d990011a29092e3a087451fda099c6cd81f5054610da0b4c35b05ce3ccc6cd82f91b5e075a0b0cdcd053e070c6aa405d8012017422c874102d21a5a02ec4530496372c02e80090e821a5c3578db502c236ac2028293012e1d0434d85dd084a371c7cf8d9d03d63e2479c87df0806228c3f58254884b025c220877c880b06dc6bc40af8e821d147f682671b3a07d415080af1b15092e28f81c300121d0422986970d361a7435785dd02c205a46d38db3012e0a4c15587f90ffa228c42f87df0f523e240428d9b088e3e7c6e241698e861d0412541618eb21d043a2826304ce02340fa84bc80bb05940b4805d02c235340048745080a36f41ad82e71eea35e20b0c45300121d0c3a0869702c2092e319841e82c3058428f805d02d20594004874503ae36ec1ad82e71eea35d202ec0090e821d1402e84051b7a0d6c17382f91b3a114c34b869b0d3a1abc2ee824b1b69101600487590e821d141908dab04c6099c0fa84530b11017600487430e821d1428f816100ba18dc1ad82e705f2114c34286970d363b6434e86af0bba366c6d9824b812e0a5476a405d82c2147c0b4816502ce00243a187410766111c21d84530d0a10146dd8091003e107c211842506d201743cd8799114622cc3bd87a3001a092c042468588a61bac37187410e8a3f3c1ad869b05f2181a21dc0090e861d04229843b1b4e107c34b863388e602320c8c09d1eb1058628f80090eb21d043a2832103220584131826703ea093c6e2844f0b131a5c04686af097b027c148424f8e8a1d0413380190e86116421141918642111c1d9851f0e861d04229843b1b4e35ac127841f012a007c2128f97052e064434b443b88a61bac37187411fda1a5c34d86ab0c0d10de6c380af810a008c68540098e82022c8148009012e02440578d5b1a0a3cf47ef903a88170f5c26b44099e7a3462202cdbd1a22147c40c424f9b56343c28f8f3d1b4d06463578da0815f002404880950f3e3fb402187430e8235ac6838f3d1aea02bc6bd8639049e35cc0c8834903a23f5c69d851f0272244c1fdc3d702b5064600480950122341c79e8d750f3e3fb46b580af1af618e43a187410e8a35bc0c8832106da2f0c6b883fd08762ea2127c009012a02446838f3d1aea1e7c7f68d6b015e35ec31c87430dc61d0437683b306de06441a481d103aa3f5c69d84dd0a3e317a0c8c009012a02446838f3d1aea1e7c7f68d6b015e35ec31c807b0dde1b8c6b78d25064235e40e98d3b015a06446938d668323008c0f487ef04a902be004809501161d0469f869680131e7c814808b0e861d0405780091abe3b647cf903a82df0c840b84009832202bc3cf81b501161d0c3a08745001207540e984370816093c1fd8ed9080a05bc3df88b30f4612f4042416f82da05bc05683211a891016045879f015e075421b8fed036a340c2048084849f102c00481d5032202bc04587430e821d142c4824f080a3b6425ec78f1fa510166b98d991e4d093e2c4840b01161e7c057800903aa10dc0e981911eb206d404387430e8202143d087a3116222cc3c587bf0fd220cc12784bd1db210140568171064235bc6dd81330f9d10166a28d49080a40ca25ecdb9064212f22c4c40b01161e7c057800903aa10dc0e98fed1a06364a205c08b0f3e02bc00481d5086e074c7f68f9f1b4a0fec6dc83210b1100260c880af0f3e3fb40da808b1b02002421b81d1005a0a7c6b58d411eee04cc205816d0f7e22cc811440b8f3e3fb40048d810116) (ReplayFast.packedGroup 6 0x1e5c66f40799fb21d140c9835b01161d040f08f41055e1a5c016875b200206bc0ea81d1001215fc20081d7049e0d3403c83e11aae0bbc69c43e182ca1ef2127c6eb0dc6180c1f0860a83c3090c7ec874503260d6c0ea81e10f4a1eba0f0cfd903261d141ad81d10eea093c01781d50eb61d0c37186ed1f7e10140d6815109ae20cc016843703c218e46c88da905de12dc5c144058e8a0d6c0e8877501163c8c3a187411f260abc34b802d086e18e46c882ef1431093e7ec874503260d6c0ea81b501161d042028d571aa6358c6ac90351a0a0a6c6a1869b0126093a202c1930eb63f640d787bf0e8a0d6c0458741080a18e436d8697055e1f3a202c4051ad51f3e3a187e904922b723dfcfd90e8a0d6c0ea87a58a3e20cc0f041938eb61bbc3718741060e1e940508193200206bc02181d7032e27743de874312711ef6200893283271e9437186ef060e1ef40c9875b035e02843a080431fc91ef605086e30dde0c1c3ad87bd1f26010c0d647bd9fb20744050808d005e1d6c37786eb0dda0a0c0218fbf040a06b4088801b00e20efc1c8838083273f6437186ef060e074402e81930f5f20cc81a41939fb2064c3d78d6a8f6b207c41c41939fb21e9437186ef060e07440c987b4845308a440d47b59fb21d6c0d784050f5f18e441986da8f4f00cc76d40438062010a202c7431a9e343a0c9c0a1011a10fc202851f080236746d58d190536064c0498f971eba007409580528f4b00243ad8ce119c61e9480081af19ba064c4a347a58eea090a3cbc00919c2338c2bf8ce519ba02b401481930126016c0b687970f4322c43de4775801233a431c883319f1075e3ad875903ad07860f08daa897b07cc111440987921362122c24504a9093e2ee8d6884531a0c64941e18c72376a0ebc3e7087902163d3808480f301e47d08683174905a6052812f889e023203cc7430e822e3c5cf840116e1017605286368087052c02940098e8a0024021812f00ba0d6c17382f902d23d647d1807908ae1ff20b4c75706ce075c021805d00121d141ad82f905ce3fb43fe816900f2117c01641d780860174004874506b60be47d1812e838b222c3d74169825e090c7e086391f85017602e8f5880f31d0c3a28009031a029c7ab818f045204bc03c8f75038e35e203ccd3b037a353202ec12f010201e403f804300ba002437786e30e8a05a41ad83070452355c6a981bd1ac63dfc6af81d7005a07142f3877483af117c0f0412f9eb2002425e812e82d3010c02e80090dde1b8c3a2835b05ce0c1c1148d571aa6050c026878b11621f6c7ea829b054635641278d64825f010c12180090e861d143d08fed06b60b9c17c812f02d21e947ab818d0812063c053883303ae18e4016412f80861e84004874506b60be47f6812f1eb21d0c3a287b5001206340538f57031e010c1ad82e703ae0a7c419802c8f6b01740e28d59052620cc6ad412f8f421d5c3df83670e861d14004818d014e00547ab818f00860d6c17c87fd025e022421f8f5d010a1ed469d47bf80861e84004874506b60be41738fed00ba35840e28d391066356c7b8843f08823e7c6af47a180861bbc37187a10f4a1ede114830720091e9604a805d1aa51e8602180090dde1b8c3a287a106b61e9411483068f4b01746ab82950546356c4198d648f433d64021805d00121bbc371874506b60b9c18382291aae354c3d08085087e1efc3e747a18f421e9445888a30f161f7c3db44379a063542021c0431a41102604a80971ad9010e02e824300121d0c3a087451066010c6ae8437031a005c2048639080636ea204c8290087010c20447fd8eb61d0c3a28ba8838b017481a4043808620cc7f681c504521d0c3a28009031a005437786e31a0d075e6a08f751ad5071602e82430012359425e8fcc80870174228824300121d0c3a08745008620640e2818d002a099c3fe8639097a113c6e241c5889e357a021c009097a01740e2883319ae090c00487430dde1b8c3a0874503ae08a40c6830b002a029c05982670086025462f8d7b0c7235d262fc6e30dd60ecc3058cd918bd075e21f805d04861d043a28d651aae3f3480082671a0a079404881d699b702143dac2370f4a0b9c7bc4043887e090c02180850f4a228c3da8d0b0c72366c6a48cdb1a61342e6a88d3719b6367a021c43f008636446a082f1010a3d6c7d94d07860a08da681c6391a81336e1788fb099b336b42f38d9098bf36446a082f117411dd602e90010eea34125d4cf57031a02340598ba897870b9c11b4ba9813a06ca489cf550f1520ce2298d7c9053017400487430e821d146ae8da31f0206320e2c1c5039235341148d62904b3d8c413481b8e86326a40cc453089e37223fec44f1b491fd67f481e28fdf0dbc81947b18f6222c43c5804c8fd31d0c3a28bc48fc712fc08547cf805a405422284bd1e4e3dfc6e547bf80121d0415886968f6f050c02287ab800608aa3d4cf51010910160e184048f470a6c799479f876e002c119479b8a9e3a923ccc8b310651e3e175823280bb0174356c74314dd1a7e00280488d0b023c31bc451011918ce0428f5b0215148604287a10f4a22c4451878b1052011c28ec0050769017602e8f58884b0be41ad405d80ba1026004843a87fb1d0c3a08422869b1d145d541e18dd61b8c3a081e080bb114402e405f8382017a0f0c6970d36)) (q (ReplayFast.packedGroup 6 0x37744ec4ebd867a2d6a75cc55d0b2d3ad638b8bd49d3b1dac1b1835b03a2145c0ab4e9787e6056a6eec0e705c1376e07782e09baf15646954dcd8ab212a26e5c71b0c4e37263b387309b8f123c29941038166061207ec103001e03f23e2c7c510c137162548dbf8de2174a6dec4891e2136ee24484a89b731dac3b24db78cd61d926dac59706ce33641b14db390da21fa6d8c7670ec936be40d87870d5136b604f80729b571bcc2ec4da9909220a26d3c7190e65369629e858e9b47154c24484aa9b43210c43585c30da2127a6cfc6290ba5367616182e29b370b0c1704d99875212ba6cbc65d0c7f207443c863e9b271c8426e4d918e420c126c7c4870959362e1d184b09b0f211424f4d85903621ec3204d83890e12aa6c0c505095135fe1d485d89afb0d4c6bdc72102320c126bbc7711aeb1c1c3b24d738eda1d926b8c5a70c9535be3b883629adb155420a85309ad7155c6b24d6990c216326b3c721023213ec26b4d6582fa14ca6b0c3a31dc1357e42a8d5d908a12826adc65d0c8135663b787649aaf03cc2574d558b5616a400d4d5390f220726a8c4ed094203140d94d4f8db21d926a6c6df0ec9349e29f8d269a9303a42554d47855e0d9a6a2c7030ec9350e12d864c9a83207415c880d065534fe7f1872a9a7b096c1994d3b85860cca69cc2b9065534de07a82e49a6322a443f4d2f8b3a1902695c7710ec9349e24185269a4b11144334d21801e087a439cee501191f562aa85368bd717ac43987d49a3f00ec0384d1d86de346e1db89130091043e25f889d1da6043a02dc19b00b534560128d13812e0122688c5ad0c95343e2ae81b29a1700941db8913008d341e0e580b90309341633e843c99c30acc1ae8ce09a0702fc161818499f3048409484c302b933de1108223058a0b820c4c1850312030429845f98b6a10da2f9c5f30bf21bda122c29d0642091267ac3f102ad08ae0f3902f1e8608aa679c2c11dad33be22d83cc99db07440464ceb83a60482674c66f0ca1339e2d385d299cb08a41a746bb87ea055a35ac6bb0d6a1d92671c51b02e1338633a876499bf0d540464cdd83be016a66cc1d500b9335e0ea8ec498bf0d743b24ba981f6040c05a8ed6973f1a6434b85ad0ca12e3e27b84871e211a36346808c970702c40944b7183a23f2250cc45f0d3124e617e82f50ded1a1e14a85e10d421a1a461c66b0ca1230617787f0917f0ae419246b78abe12aa358c6b70d621d9228ec86704a61e2c417851c917b3b24111451d8a3a012245dc4bf021d22e63af83668eff07dc10f41c5838a1dfa113c6510b4e16d411348b79d92089a3f5c44f07991e76058812086ef370c3f841df8f3a1f4c0ef437586ee0dd437b47d9808a3d1c3f8420d841a1f643f548b5905221942c648b382661fc2184c12b00990c0618086e9061122c67c683b691571ca418b48a3a01e1ff23e1c1b90f8522860758eb4913f0a5c1554571889615c202fc2a100bd22762218f84804302ac01048998ede3bca18fc1b9063d225e0dc902c911b0a6c7cd488b8e023ae231fc73b0c7d190639d86408c7b1cec31e463b8e7618ea291c73d0a45171e37d85c68b931bec2e442dd8dfe0b72252c6fd0949128e37e84a289431bf425043258e7e0c92293c73d0a4d149639e8524910f1cf474b432b8e7e0caa194c73f06510c9e39f8326893f1bf424f45cb8df6172a2e1c6fb0b85171637d85c486a31c041a84881915622720f8c8ab03e1213e455884e90db22ac436481f9172207a41dc8b910751f1645c87c48ef7228c3bd47d991461f62433c8b11b2d1dce4588772906322c44434821916220c240ac8211029202641088088fe720843f947cb90421f2a432c86710c9216643388589093219c424483f90ce20fa3e4c8670f9121ee44b888090e7225c439483d912e20f2437c89710dd1e06461878090f3230c43d485f90be223242ec85f10f120e6445885c9017222c40547d391161f4a3bbc8b30eed1f5e45987d68eab23043aa4829917e1d5240fc8b70ea9207645a8754903722f43aa481991761d5236bc8a10dad1f5644f86d68f03226436b41f18faa07c2006c78100191dfe3bf800c8ef71dec00647778eee00323b9c773001915fe04a857e8ffb0c840e0829d06951fc60568f3e8fd31cf47f847df8e2e3c3239bc7010e6d1f6e3808ebc8f9f1c0475f45d58e061752171c70705c519363a0864c866b1d1419a472f8e021cba255c705095514ce3a185328ca31d0432845358e8614d229bc7430a6d14c63a185308ba71c0c2e945db8e06176a2ebc7030bad176638185d889631c1425844ad8e0a12b2254c705095112be38284ae8c9f1d0432746538e82194a325c7410c950b8638382e085cb1c1c17247318e021cc239ac7010e690cee3a2833a866f1d1419b43338e8a0cca29cc7430a7101e61fc80788f7f1c1c7674009801233d23dec00919e51ede0048cee8f5f002467647a5801233aa3cbc00919d11dd60048ce68db7002467b457f9aee011221bc5b30035101644b87f087c31dc474e435189fe1c64397434d852e0264154424fa0220d42121c5810b06123c29b422990be20720f0c0972071075e3b0836083270bbc7a540799fb21bbc37187b704863f640c9874506b6022c3a081e11e820abc34b81b503a207547d7900104d2075c127802d0e8601e411441d78012) (q (ReplayFast.packedGroup 6 0x74c67c424583820912837c45920f9043e0e3810e83c30a540f050458cb24262784c3411e1140b6338906ea03f15148224fa38a7e3e8a805c1c3205940162aa90049fe71c1480f405b814a402a013c02700b53ee614e8ff2913f026444f47ef88821fba2b8c1c90ae104f614f8fb8804304f40104ff7803e3fda6c0c5591b0142e62ab90c8a117154c85c50778082422a830c1cf20ed3fc60e790609a8f1dbc6a34f438cb23d0a212c1d108493d4e32b8ff09acb183c7a947378a8a1cda445c5571ac91da63b4888a9ae319b46b8452b839e14aa868c5ed20d93b9e3228ee6a19f006413040758cee19ac33a90bd219e022403a8073218e004c21050cf8cee19ac33a90bd083e1074863801300ed42f685f90bca19b107c20e848906e612ba865c6d10a4d43260be8534a18f1d8c862c17d218714cc860c6f5067142fe04482610032107285ec0732177004413041a18eaa1f2c0d0436586620d9285cc17d210d42de1648302a16b13dc25450b38c1a1cc2858c50109a942be00a800f044942b60f9823aa157169c33685d4a0af04cc82b50a98dea0c1a853c2c3066942961b583b8a147049c5c1815ca143027c03a4d1b84d60d3234ac4590c8e1a523c1cd1b0f05427e22f909d83aa1602119c1eb0465426e01e8100978326e41a08bc0932b14fc4ca509987123d0a84bd0972132198432f8c08a133425c65c8665182d425e32b865b0cb2302a84acacf0cc631424cac54d0a962652849c345068e2a7a6f9ce371be604c46f450918ab212aa388c7110e1a332a847c71f0b4a1802295c0c10a5542364a689510712253a845c27b0b9e42260fa8222a10f12242995085839e040a784c5431e11420e2d8801aa10323ec478830f125141fe19c835aa0fb191c7bb507b83f6098283cc143012a011283bc4570a5a160283ac66f0b66104c3255073925624f4105892ca0e3181430082ff0e3a04a2837c25b051541b637286dd0dd61bc4835cf0f04713d9e7b38170a0d3139427484eb187d419e33285c2a07b179c81e50658ac606ca831c53f0906127a830c52d030d066e0cd8cdd8126337282fc1c70fc50c2e390830a9f13174c6f5c6f1095d379617888968f6f1c7426e47819bca179c6f5429b85363e2203cc0790f6d07be29f8fa083db07bc0f68780a0bb167432c85c4a0b716942ea50598de21b9426c5057854202ba304c76f2049181630486e50c093666243855f1b31415610586670b95414e33a866b0839346e00580031a35414633985d2a09f19ec3b2504d8e323f5a6f6c481093d342e1b58d0a9bc304d46f04de39bda04c46f14e378286050409c8e369dd71514775504b8e363f5a824c5570ec936ae33d82191b563b5a823c5a50c0d3bae24090451dd63b8a822c0cf0e6d410e32386490c01064e09c81928f071e0c116504184ce0b2419a503f8aae06ca81ec2a3045940ee2f88894a0731a442d68600a06b10e4819c373083514ae295818ca0633c3c11b502d8a3e05c2119c29b046540ae0d78d0f01660632814c4590c860dfc20e465384820fe4329463b903621ec31d502790f6215a0d2c059068e0692812c7450ec9408e385872aa03f121c80ec7210ded40663f583f6a02b142c78850138b3a170a808c75f06c900b63a0869300594036368849d0b913fe61a38ff8a0131d8c803c1af035a00dc0395005882a10f27e6c5a51f99400641f88709ff319a402c842f903620f42174ff58e42134a7f8c6830b3e18ea7f6c67d00da0a327f5c395074e006a0d2c1a51dea128a7f4c03b00ed3f9606282e49fbf1c5c7ebc76b0e613f563b5850f0e653f4e42584c09f9f15a40834275841609d27e6c61f0ba53f0e389859f1d4939ce38b87309cb7396c1778e729f831dac1b14107820e394c0a18df49e673ccc2c74fbf9b521cda27fc4ff1b4d1b5e36b8fbd9092127a7dbc50d09553ece3798ed69f631c742044d838ab213d46c14faf8eaa1f2c0d14fad8b3a17127d1c4ef1f43120c2504f9f890213942504f9d90361e1c3514f9b903621bc2e14d1d888234726a9cd530c791e263c484a09f2f120c7c9cd5d10313e2e6d4849e9f0b1be439588a71def21ac40f86cb0b89140e38c85031ded3e0e0fd82388403080410186f69eff1bdc10183389efb3a3427385691ef7214c430858e9ef3029423e4f77883a108c2aa8dc69eeb0a840e48f90827704ec0864f69813a09f40394f5d839a0cc40c24f5b84f63d660fa825e9eaf005c7968e9101f53d4e32f8e969ea30f0400d4d65891e35927a1c59d0b913d06711813b1c193cfe01e80fe9e7b17f411d4f3390ca20a2056c66f0c9902a605480ad1c1d3cbe020801a9e5b16bc795c71f0ded3c9e04486969e4b0ab433e806505193c8e14981e904d6094278ac4490bbe0eda786c1cb017204a2780c1b91ed20432779c33104bd3b861438edb813a01ca76ac35305920cca767c56300da06ca74eca0b141a185450245158a2a1c6c74e4ec599b20d9a75fc5170f9d145628a8a369d7b0d144c84db58ab236d228ac515067a283a75ac75309c23c0228ac515068228da74bc59b0b891cde24084e1094114563b586e91dae03bc6ee8eb5018a1c6c38c870906c60d6c0e88515132226e449d89b1067e1d4c3a6874b090213844ac89810942086415d884113aa166c3c045158a2a3a5c39b4eb58e2e1ba475a83411d7a) (ReplayFast.packedGroup 6 0x9044c24f97a1ba2752760c34513c12e661a99040930b11ac76086ff1f2e26145cc8d5d868a26c24c2c6ff1aba261484cc3451395357637f90990cae35744f084ed1382120c4ea859d21ba190486ac87f2147211416c84a09abb1cec37f834501aa2e6c58c881909da1b446ae509993be1bfc1a290dd19813e5e62a8cad199e277437f834501aa426466884ed19321cf47cb50998cbe32f2760c9b716a62d845eb8b39169a2d8c5b284ed16ae25bc2ce86150c8221fc44188a9108a21643958b450d923af669381990941392e30e85a51b7136c62268db09c8f0d144ec42bb8dfe329c65889cb0b3e195c15d4e458dfe270464983451c87167c58c4e418c3a3f7a71ec345128d37a62b48eea9b631dac6d84dc786b20c126dcc7170c0136c61b382ad011a0d541b14d9389261bda6c2c4831a4e3bbc24f4b478b3a2d1c2e14d4581620c1a6a0c493023a364a642c7011b61118e3b782af08c60d942198c849a0f1dbc8824c858e8a3564370847319be0cd2032cc8500c932fe27684a49957428c0ad4c85990a103c6554caf8626237a655c06d0aaa06bc0bb8267011a07d4156829099531c046dc4c8580da15545e8c17d035d2f2615b8fc296bb1dbc1b04b479b66190234ac17d0a661b7c6ac40658aaa019429986f116ba2d1c59c86ff21d61a525afc683189d1a5612083f90d2a2e6462a4b4780ca2d742aa85330de21b7c6e3874307f22f245a38bd10d2a09046958cbb16bd2d1e5e88b46990307d42ec4b478dfa15543a1824107f234ac3b2876b0d2a2d4c5a38b65167a2f5c4b590d50b3a1854320887f11522f66395870d167d2f5e86e8b5697a31dbc5e84bc980ca2d742aa85330de21b7c6e38b6117ae15543a18d2b10221dbc5e486958d2a099a5e4cc830dfa277465e8cad01aa43f45e44bd78dbe2f462aa87430ec92f265ed8ccf0e7e197c4144bb199da055a34ac1f50d292e6e86e8cc2973343746244b5f8dfe43744c28b5f173203544ea4b998e761cdc66088490cae20a25afd0dd18ed2d762aa85330dea0cd420783550b110cae10d85d880cb01943b8832a96b3220443f49b78df21bf459b49918b4a187c2ea432b881e4404207847121d901960af840f0482019419590ef1a0e43e409690e7169a102c3b7876b132226dc37f86571a822f324dbccaf061e0c045ca499199560c3c1808b92930b4374652432b80ca15543a190ef1a8a0caa34ac39f0bb10cae20790f921ce0fe4120815f168e102c882832b0dfe32845e490f31951102e19e834513090cae87186ff21ba35045e342bb868a2c62032c06502be090488190ef05762ce4875846d18aa43a462c42bb865643bc87d90f5081e43e48738d07086214bc0af8411057611b47e686950ed6102c1e68cbb04822d644db812d16ba264432b89de96bb03545ae49b78dfa13b427089b7177e32141a286571a812d664ee8b5901aa04b45aecb5d21c2176a5aec3f307de37a47258e231c86391471e8e491c82391c04882a1037604cc22584bf0a41102e20586e50ba60f641f784d496b3137c27684e11902135476083d90ba52c6639d8d8485770cac877840f21f2439c096843104820fe4869846d1f9a0aec4e789db963a0d044b749cf8dfa2d8c4c5c657103621ec7a98b5a8577341c0af8b1721922d745ac876b16be13b438586130e56229c40782ba865743bc20790f921ce14bc1fc815f048211b45d8812d1a0e057c1208b19065632ec39d86fd025a341c0af824121ba276c06a876b1316195c6a0881910362f44422887b09da3af4250498b997e0c3c1808b9a86570cac408c33d068a262a195c6fd1a0e057c4e780d50ed62f64276881121be197c1954811861e0c045cc432b99722f5c15c832b1022200c42282dd0b82129258cc6fd21a62d4c887876b21b24264276896b21aa167430a864110fe22a439587090e1a102c5e0496b92d60d0458c50d98eaa206c40a887b21b1443e86986fd162e43243aa881505770cac15d83011609438613d835e976736cc2e24bb1a1ca1bfc8758bb321c243746a08bb0a1af229c3954ebd8da219024edd0d71a82261a4e7c98b139e43cc4ed4cbb867a3af2466c31311992f665ec8cbb1a8144360ab83eb02a5442e112829096632cc459991098df64372881d0ef2205441e187897aa20b0abc1b05103881e440687c90e706c543fe10082668817102c26e50fd90921cda87dc01104cd43e60438267002a061287bc30f16f943d6059810091ff139c47f49918dfe2642879c65f1a8143c64d7830f12e943be207846f21d9435e32b865913a1361e6c3887e80cb103c03290d6a1c7195c32c8ca2968f2c445a3896321a6438c5a450ed83020232874c65721d143ae19e8345130543a637f8d411771439e0e6808ca1c3195c32c8c4697671bfc6288bb3188a197c87050e59662257c5868b3321a6438e37d86590b3a0d046c250dd8e76196486e49919a822642870c33d1a81437e6a08bdaa1bb16746c24d418e7e35027d7c6fd068a03547d74cbb999a197c65d50d7a1ae05fc04650db8e1e2c2286cc6410da616741958b12a1af09f47ae835ea1ab2c4c1a08964a1a71cfc39d8b16967b13b42708b3c8c7f1cec31f50c9962e0d044b4509992da0d0458d507d8e762d825a9d07d16a2195c5a9507d8cbe19645ae41a58a9a0692815c55d20553fe62a78ff899f3))))) (q (q (q (ReplayFast.packedGroup 6 0x409e54e8b51164e19a41c48faf80b220a441f842c840742ec101801917370dfc1b9821f0bb1080e00d820303ea1a520d0ca9d164e19a402c81a08d2b18a42ea40658d2a01945cd4f97932e35644c98547134935662a4854f17c5265e2a585450a9a265a34ac69500ca3e5a1b2c03900e10196032853b0e8a1dbc1578d590dbe0d942994b258c22408a1b0c65b0cb22c92032c0650d2a0d847cbc2af05160a3401c8eee9de3057c7d74eef813e01c2760c65b0cb226626dcc849094934be311860486c30d84032844d1a5e10726aec5a50c361752629cfeb0ba5226624b81830a650d863b782af11323b047788db9055e1dbc6ae8c5306c243da6aec6ff04821a541fc8d5d21b93b06157876f1dde226644c862d1d813bbe77880650d2a0abc6dc83f904821dbc777836110223342777c6ff21ba19644c5834510fe220c436883f1dde3e064ce83611ecb0c3c4b94ef194f636e412b80650d2a303c778834513a93bc632d873b0dfe0abc1fc8829107e1134215841d00aa004c885436186a60d826dcc24100ca0fe483e8db916ae2ce43a880651de22d827afc44d08393bc6157824107f2262c43f888310da20fc5968eef87124114216820700aa0a42760c6bd089a1a6a6dccb310dfa36e48848b270712199475ec829085320fc2144db98dfa0abc3b78b51169e34c43408f64900f201c40488490eaa1b342514b4f964a2d446d88b4e8c4318846dc4e458ece390e3168eb69b63196c7214c9f993e13846384da99b5212926c3c95d12ca25841c4898b0902138c6c34b4792ba25941c48b4697af1bf45eb4d698e3a18026abc74505923cb2698cd310c7d35461bc8455083934e658c8d318cb6442459246958e8a155c34a4d2f86fe0dcc6cf49b389c626ca634c4e318d101960328b9a988f1cec2ce8659179f3b2c2e24b9b8aaa103c3a28d591e4a1b7c87685328c771cec2ce86590c752e662af8431089a12a4245848908452d4e38b860a965f3a4425484ab06e62c5e070801a96273d4c69890ee90270c3c5114811861e2882231c8f106222c221f0c55f0756355a15dc6f90df62d52032c0650576158c036846307c23e040c681ae87c3022c1f0464190a635a2238c0130449118e15d806508c62c5c546881104822964036847107f21904537881315223d4c59784ed21d6329a320c3f90c82204c4c58ca509da2cba320c6ff00da2c4c3a88c9b0ac63244647859d0c2a13b4320887f1152211439586c91aa12c5e58b87450ac632a462d4b418902220258bca8d10221d142b1824119522c5c64e881307f2334c7a990eb19952cbe241806d0ac63b3c0d780c502be12847778d26962f1d142b18ca90dfe0fe45cd8751162e204c320859d19852c5e3a28563195232724e8c4910035273e64f891709be138c633871d09a6135431186f10926045c838498b8cb234ba4c2c1192161204612088110ea226145b08b4516720fe440986410b3e437a4c2c8110ea209041fc8b61168a26144098b38930b19042ce8b56911f21e4447481380da158c1fc888310b2349c0af81ae88e3158c23881af02ea3daa408c3f91022204c5b0907d167243ac4e748138ac61d143818d58902309041fc8b310dfa2f5c5b0432982ea023215dc2bb065232ec4ed46c190224322194c06505761b040968ed904820fe419486ff08da262c58b89851026277c32b863f0d0643e2409c73b0dfe204c32b85270c7e2c640b286830b322f543058e4b0e3e2f7c1878b66902728d40b28d39102621646938c58930b1bfc86e873b130a3e5c32b852702ca2f4a4c2cc4713a226145e74b178dfe09041fc8b1314da195c8758e4496274374648498b85760ca44c589dd04820fe45ed81651a72204c42c8d2718a929ae38c84d293170194535498582ca349c7788d3890b7128c361c84910e11b0622c83e086530aec032824107f2434c194885b130a2c34597895f16662cd40b286570a4f262c36086c30c82409c293498b903a2c6442890ca930b019415d832910b6434c1fc8b61139e0e7c2d28f5f0bb1216e3148267102b080c0fa85d4865309041fc90e50dfa262c5eb8b53162e2d0c4b4898502ca216c40a83290692341a4c5c6fd21a62074428898521ba43645898b4102ca25924c2cb17168625a40b28d2687c3099c00c84228577019412083f908c636c44c2898b0576357459c42bb8e061d145cc8ec11d7a43cc1f0834513820aec24190d521f343ac4ec50d5a1aa3d4a879c34513b9428e85188549d7b1d143818ec116c20f845a2896f169a13b475e8f5321bf43ac5ad4ec19d822d925cccb63068a277a4c5c46300ca36c412b824107f2262c37f90df18b2316c529873b0cae207458c8c3510a21b44293815f061e2e645c050e98926006a86fc98b0dfe118c6d889850e061d1412083f921be2a44546873b0cae207c40c8b19114e21142cc86c70da243a41f082bb89da43ac15d50ef8c26408a86fc6ff04820fe46698cd10e76195c40c8b1913c2200c42285990da21b4c06a90de93172ce41fc824108c636c44c289b716ca41f4381874516c20f844c550eb873e3f324c5cb630cae262c40f881916322d342d288a7108a1b1c36884ed21d31cac24f860d0706174a873c30521c7072c05c8186a1c31b5425050df85ba128c10383830bb13af6241887f1106211442c8ebc930b36c4231806507f2) (ReplayFast.packedGroup 6 0x19dc33a899b13aa0c6c4d58a9900ae195402c854b06861cec37e83f90c43206c41e842a8637015c33b867513360c6c33a899e863726ac54c80570cea19cc33b875f0caa303c06a854d06861cec37e862110522064424880306352a6e6dc88709533015c33b89f4939f0b2476a83530e3641ec18149ab80ae19dc33a899b07f226ac54c8a9b12de152c39d89ce953719d45964a998ce62d5a4e7c34704dd273638f874519aa3b5429790bb0402355c00d49ab80ae19dc550499b8ec6109c86349978a9609ba4bcc54512f1264e32c865d153525963858b0292b30c3c5bd494d8aaa05f429986f10dea3b7c2ec8439035d22163798ede91071c7c18348078dfa3e2a3f9ced506a609da3b6d0e105b9015e02b840f0ede155430486df0a66060436ac2b106cd18fe38e83c909a509de83d90b6841b090476a419f885a40042e4406580b209da02bc19f04ea083402b806512be14ec3a28ed5195243c2106c057033e01946ac876d0a9e2c7c29d863f041a2faa31fced50da9019613a854b0a9a257413a89970eda15342a5853b00ca2674106c701204901962a6854b1daa3d9202bc19f04ea015c4d8805718aa0194106863e8db30c3c5c0463f80ae019431f45c590da17143068fd68c7f0fe459c86ff0c7d1b561878b688c7f1cec1398345105220fc5f68ad30c7701642154057833e09d402b89dd00ca0834032819f04ea015c39d896f07f225641a1899f04de2752214c6e91fad09be1c4865b0dfa20a440c90dd107e21b4216826f208909d62ab90c480af0194106806500ae09d460480d5068a0fe457c8c1b00b232f413bc6fd04160e24403842d05ba20f4367881a84eb0fe483e8a9d068e0834813405780ca083402b42038c363574302908f1e41015e02b819f00ca09cc06a834507f209d413b84290ec218ec1018a80885309dc39d834504e603543b784290c771bf4310c73b04e61d544048c1f181e2d54105871b2166311a13bc34504e60fe45638aed04071bf410142758dfa1cec1a28273105221243aa880901aa0fe418782770a520ce4164827506362e7213ac2730dfa09d213bc6fd0e760d14139875510120354187882910920fe413b831b1daa2dbc214d0c300b23bc21b0c4e309da319a18dc6fd0416311c16e86d50e52128213bc6fd068a09cc1878ed504eb2aa455282038712080a139c65921bd015e0328057041b3d7c00c80131735080e39d8ebc80af019418c83f917ae2d5c1b08b2d00ae0d1c550405787121cec37e8829103218ec41f886d053e10b4822805900ae07a4106831a833f01941fc82412192080c0cf853b04e609d4310842704ee26aa213d0bd17a109de3a78753129e264c4d3820b131621fc442886d0fe63d0c213827684eb11d46ac4273833e14ec31f87450a9615142a6842904e6266c13a8c008c7f1c043b3902488531d144ce8c0504eb05f43b68d4d0a6509ce1fc824100ca42f48648203033e14ec2a5854d0852262c44287f304e61d3c3a987230ede1b647c0894d054e09d2214cbd1133109ce5e8895c833f01948648203217a067c13986210c7e10a44d5463f84820fe43b786d9129e269c1a191088c43019485e895f0853155c5e84273833e0194864820304e6315437f907b048235441fc842884e70fe403282412192080c0cf827288531cec1a2910917ca2b346d88d9718861a04697427395320d1c598419f80ca4324101907b048235441fc876f033e1b6421489dd0ede1b6413988830dfa18844c5910910fe0d0c436894d20e64112310cec112a226641a18b190c7e36c42cc86810c422732441c99d13a636cc4ab46dd90da4112139cec10dfa25744a489650712262c43f888310da20fc822842d04e6434a214c76f0db2067c03290c9040641ec6a8842913b91b662ab817d204a1b7c299442984820fe421486d90a52155c66a910722120d0c187894a8db31bf481286df0db21b74299817d1d82273c884898b068621fc846886d20261834308860712a5273e760895113320d0c6d8863f1fba2732214c24106c210a42ab8d8712ca2d1c306861112ce181438e8ee70c0d10a61b090250dbe1b6436e853302fa25945a3860d0c22181c4b3419f80ca432410190bb217a41ec1208d51031e04040cf8429139e302406a83450dfa1d146688cbd195214a466a8c1b0712201c57c8b4f1745273e12083f9139d2d565638b75169f082c575c2b705b9273e39d80d5068a1dbc37e90dd21be20a458c863f10921664368859f0d02128426f89cf0aa22bac3108da7193d2bae6978cb4939f1d14654902515d6303402c8cfc88530fe483e90d50dfa35441fc89cf06c20fe41a38a9b152e262c1c484291105273e6988d3921ba1a042cc8b4f0c422d520cfc76f048235441fc90d9139e302406a86fd217a41ec6a8819f0a52348e1878ba319ab0b241a98334833f0d1418c90250dbe33546968d231a6633f42998755088e057c19887cb033e34a418781bd01260a841274c099812199c3328ac098132b9c3348c08939f03541a282410e761bf486e90df10522c6431f88490da2167c34084a109e213b423a89cea1bf197432d8abea1b341f45eb90d5953a0d1c8134bd793c60d1c5eb50d39a6234e486e86810b3225945a7855702fa182c37385329b67196c2ce83891316082c6d985c8a1973a7c13b50278dfa409a864c01504c1)) (q (ReplayFast.packedGroup 6 0x15843818745087a1ac42e985db0de21bcc5958ede9b7319cc6424d9786a642da58bc5610de216ac2d48b17095d22162e988850bb51cb625884af0e5a36fa6acccd51daa057c12085269a131d7c1b14cb9890e13e42544b2f8ac21c0c339860892330e8c30d419f833e115c83085810f6f0754774419f85a6067a20fc67921d50aee381867916a9067e845819f0576262a0cfc19f21162bfc65c8b02833f2cbc8458ed9151a1cec37f819f07f20d0c32e87b712320aec20f84591c9625fc40d881d10f621446ac42bb8ac21c0c3a2867907520aec3b285d30e5a2e623dbca8d165e365c32e834321161cec37f83f91b92206c3aa881d10f6202442887b71d1a36e23dbd08b1db215840cf83f91c563d4c684841f0842022c00b837d06e612bc07481210f6e0c3484047b797161edc5d04d098e8a19e41d482bb0bb2081c1f082b705ba0c3c0628d9919110f863818b8b1742121c38e83e11a1138ae5d28cd3190e0c4477d89269b9314f46dccc9d1b670c3c5c84d97a11632e26accd591ea6324c7468c7c9ab3326c7468c86965f422c2b087451ab232a433c84210032004c2858b2e9b0f2e342a08b6c9ab3422c65c8cb31a7f0c3c5cb4d099d92087a47bc31311ed32e676a8cb9219e108265cc3a90cf22dbe5b78ed4982f0b2469f40658a1e01925c9c35304ef3b54390827696a31cf464c4b478c4a3f7a3edc6250fb5253639e8b4684eb155c13a84270cf22532591c7030e8a19e42b18b230ec92d26666866315ed274e4e98cce96471dac6684af58a8a14f46184ae780b23422560c71f0fe52a762858cd092ab255460b866915e929ae1a9836293a7198c57c497d90aa213c771496986862be24aac6610cc62b0248cc48714d5231e42788548f93057c66a47c78f8e198c32f8ae68f8f32e43338af485770dfc20141a1a0f60c020cfc05713a5019607484b080af11d402b8553091214cc0af908b00ca1c143a283f905761d9c3e38d87139e32a432a86730f92067c476896916922c8c54e8b5120fa076c1a381a0833f067c4be830d118d067e48c85490aa612241a2819e92332e4c18689188f93143c72241a18df606823e3c2bb1ab2015a367caf90cce32f215dc0570aa61224299815f2116019438283f908da182432a86770ce61b3c4b48b2716462a7415d907d068e1f22367c7050aa6182433b908b0d9e0d141a189548d9f32b484589dd0aa61224299815f0a921c142a986090ce619dc32a848907f2067e60d86ff15f232f402c820b0d9e03142578383085a067c41e86cb10351b3e37f81a30f8e1f2c40187550d9e0b726c3c677204922663a28898939b0d0c10589cc80cb015c03287670a16390a6acc489202929ae27c8a6a9aaf200c36982dc9a9b0d0c57f4d3f84ee0cca69cc2b7174d320638f85b10ded30165a2853d16992cae0d384ae953f098419c406580ca274e02b899d131525fe4bf853d0a8e2ff24cec7050cea157c304497f980e1504647489985923fca310c6f91a7d01d6379833280cb1cec02b870507f212242a9908b0a66057c30486550cee19cc33a806500ea0aec4b68b2b153e424c2a787c880eb019402b84890aa61c1430486750ce619dc32a908b0e760fe437f807512ae274c1a1820b0b3a11d44ce88192212172412082b71daa25fa03ac06500ae154c38286090cea19cc03a86770caa22648458620939b20642e4c80310da0b7460285c88c43154c24483f915fe307c661820b0a9e01642ce819f070612a425785050a1a32cc49480f903b634b47154065941e015c032908b128d019669c8057068a1be424485530a661c1430486750ce619dc32a815f11321cec1fc8d4d00ca273437c83f90c4234ca032c7050c1219d433986770caa0d1437c806504823b54640862196060d1439d862099031be460a8c81158d353660787c915d934e623a80570aa61c143048675211634ba699c30f16e9186e33985a50c36174a698c71d0ded1f2641480590f9220fc21681a3180b0e0c06284ae933b30144ce8547139130162a785491809266669885470a922662698cbff0a9e270a697cd2f180e153c4e54d2f8a8e15244cf4b239a5e2c8c2a789629a5f151c2a4895c9a5b154c2448041007a12ba694c6ff1892266c5694cb58c5a37225b7cb6f04c1327e1aa833296f32de429e8b7a990318444cd4c638db22ce24d1c9a30a7a150c4d249a3985a15244d14beb89ce2faa621c667103d30367de887097ef15740c3833897eb120463149bb8a9a26ea5f5c5691d1a2154427888105d213025ebc53f0a962fda5e4cb75179230525e8c34316052e6e1878b9c96df16ac64045bb8b763a924ddc53f0a8a26ea5aac7451d552d3e0af824106712d1e2418806954f0c3c5534b31861e2e3258cc3891b412c0e1878aac9553057c0d6499b8686266a54cc53f0a9615145fa49ab8a7e1514647405788da015a4cdc20b188d015e02b898b889a107a032d109181e36c465b405780ca315402b86770cea266c032898b1361265e25f8e249317262c1a2873b0dfe015c032865507f2265c4d5867517d926ae2a7862180b218824cbc67715a5262e0328b3886371cec4cb426f8482262a032c0570cea19dc1fc899b04de277433a86730cee195465e831b15f2306c1a280d50a9a019218dc54d20fa4352137c3f90e7626ac54c83430636152c13780570ce6) (ReplayFast.packedGroup 6 0x29a40f68db300ca2a64104848117263192104cabb09da2b84403838306a60d8c3af8b6e83db019452540c980ca018c54c820d157a07b406441f18ee6208c1c741ed86862c0c1a184ed090633540af8af9158e428c74d40c9957a019454c80c882d716942eb40c989da120c39e86ff031e0c646ae8aa51052207440c830f129a34cc424885907060e2c1c284a1018a033c0648d7d02be30c415a88fb155a2e8c2008ea91d1a159c2b58b8b02d614043e08b730ef63b0410485a3048e07b40f84d7d89063a6c5d14d5d89da357439682c909061cf437f8829129a212442c8383094203140678c3102be221c3f48e9b124a159c64181190a0242c41ed81549abb1cb416484ed09061cf437f8829129a212442c8383094203140678c3102be1fa447e8d7d17e52f861e48d68957b2af41a18ae496e73d9430f83c90e3a181c269907b21812af669f806515321cf437f8abd10522164656848319aa057c74d8c068a4f1c7c2934ab98ce63572555c6730bb5149e1e48606841b019436c806515722a64569834319aa057c106852695332a645f04aa5861e2a94334865b15552a965b9865d15492ae655c86690cb62b3a55ccbe70cba2ae2618cf651dbe17643b181ac985b349c596840116c1221e2418886861704641854c019a4e307c2008cd097c7120c74d4815902a0982293cc3117da30d462a84010a4d2f865f185470a7a2f825f1cbe30a8230b25a8cf651dbe1752595c7030b4a3caa570c73b16a12aee595865b0cba2aea55ecae10cb6197455e4ae1980219a45704ad1a12a195c32e8ad098631cf439d8c308eff198c31044039db2134a031c0631eca158c33c839f0bb21dfc034803d0361018e0be80630ac619e40098069075a100a7eecc4109e6241a031c39f00c53ef686d872a80c7018c7c5c5ab0b523662031c17502fa158c33c85d9043e0064201806308c202327c0c30f14493d9637985ab153d3bc63858b5a9dd311442c1405780ae1edc773c0571dc3115c2c14cbf8a8a32fa6c2c53f1b093b260d68f0d02ad239e18788e69d831c3c3858ba09d5733541a9817502460c02032c3a300c92c162b48b490b1a1004431884f160919063f485690c812c1659d88ed160a3aac2428ee29d7b167c341863c96871cf439d8b4296031c3c3868b009d572d0c2b48b3a80cb15840328489211605f425485370f6e115c27b85829c8303d41704b218ebe174a58bcb45141315a459f40658ac220f40328a0901ea283a504c561095e1bd417080650ac212c47208b4d1642137c5048a0113f62c5c4ff4e4b9dc20d9a721c09d056539062b086791c82392c2e985db0de616a47214e4b8ac2390472583ef0951392e33c85610de21bd42458d7f1c873b7c0d384029c8319e42b084b1095e1bc41f785d29c573c340a94b218a8e14f45904dc999720cd26ccccb9003635660bc8a9e99730b3c168801a995316ac1024c978e7a1cec64b4b1788022d22201c40308792bee386870f17092b6e39d8b8d1b0e2db44e9c81d10a23a6a032c56100ca1224845817d0a6e115c3db858313a642d245ac5471169274e1d48373083923de18788f68d63121c2b090b4833f143c75b4065833e01941f0872d07521ac2396c72d0cb61974563472d95f219a460d43e193a6197432b8afc80cb29dc1d183e10e5a25fc56d8c9d00ca24544e7830d172101962b0806495b71bfc2b08adb09be12a4258848701d203cc57d8b1706862b5c27488ea962f137c25484870de211fc39e881d10a232a458b8c891d363a440af81f70c56175a654c56909d23aa447e4afb990613a44924adb8ac22b6c1a18af915fe2b1c65c840116922b5a56dcadb0e7a1bfc2b0881b105221ec4328afb165e2c5c2008ca91972321c7a98e4118f932a66698c891ea63bec665892915820c345d34b2f8e7a20744288819109e15842b48e8d090a1fa4200815f19aa06b45ba80e91dc623f258bcc1f19722fca57dccd11972320c575c5690b192b6e39e86ff0ac21d143398db915b6307c668881d080221447468c89107b121c85a472d87c2067c16985610e8a19e421e872d107a2b6e1a18ca915fd20f629e873d0cf2158421e80690dfe1d143aa8829101221946e485691952322458b8b6f1b3235fc5d380c5040e2baa396c069057619e42b0872d19390f861d18adb15f62cbc1f0897f107a0d0c56e8ac708022d2456b8efb192b0c4c4754b498ad21904746483d95f61cec37f8819115220f464d90ef19262b046d9483d8e762d2464a84011ab21bfc40d883d0e460b4c2b0842b00aa06cc0748313210132565f98efb062623f25a4c73b0dfe207442885690fd21214754815f061e33545ba43e18cf20f841a18b6f16050f8633c819f0ac210f45978c9515b61cec37f82d3103220a445488651b920f842b48b4887c301a433c8afb0e461d1458b8b6f1afe174c715860d21de188438783e0992b19e429e8b4996de36ca57dc56109be139c27984a90962121c074891095b70e8c6df8cae92ab255432d865d0cae2b0a56ccad9192a197456d4ad98cae198c56c4af79692197432b8afa958b2bdc32d865d15892bde57b866918311cb658b872d1afe069c3bf4dc98ac219e421e858d09be12a425886f10dea069c76f8d7e9b7f1584074850d09612fe666a8ed502be41ec3f490b70e421c7c63c4b2b95b219a45fc46b18ce6))) (q (q (ReplayFast.packedGroup 6 0x19fa213cc8317463f3c49241078e8a243421385690fd2215442287371702041c48344279856321c4888fa3108e21bc6b28fad18fa18347ef426d80ae09b42134aeb8ac624324b4c60d1d7d109e56e8343168909b602b888502ea0b0c17080f5018a3b5c1038eff0ea6319464c8915186a3e7c423886f208a16245fe40578ed61c04031874502fa155c3db8885204a11fc37886f506720cd41aa826d0cfe109c02b82430e270224804426d86aa41ec120817d110a155c4e787451dca2434046840f2172335c22d8b530e2609b4447c96916c11c4e5b1834315f909b62ce87510e9a1d2c136834315e62ab43898683056e2d64476426d8ea22a845ad860f0d0609b444788ec84e314f42748f7b1d1909b62ce86a504da09c45d988ec8f8f1f1c32b865d0cb22ba2562cc9b0fd2321a55ecea70fd12aee2a28b788a1f03a428784aa80ab09e402a81ae92fb031407487371671243633a8c8491db167431e48c78e8a3dfc54f44278aae05f421385348f6f155c0be8d6b0a6e1edc770487b81ca01a40d848638a8a14f46174857873a36fa411c8c70981162623085888dbb006424c46418dba2062137c4010712418c6c2884702be21ec13783388ad71bec4cd427384e63022106c6fb188d03fe26b84d908b6160206bc1ad035e00dc07f40c9967e23c45848b171dc50196044858280c703240be856b00c608342b580c900ca035c031817d1eca155c38187450c821c64281848f0af21bdc29b82d110c519062ab876b02fa1edc2c184570a6e1b9c31587308ad7032415dc17d1109091e2488eac819329dc15d87230192091c32082bb0e4603240328a8d14de29641f0867921d60e7c2b584ed090614f41618a890c261a0c48188930d4515ae241853d05861f047c5856b0bb2215476f821502be36643f48d27190e0fe424883c10701190654682bb0e46032416187030c8218a43398b51121a1822320ca6f00ca2a6415d8723019229645488a4709da10045898b4915760b0c381874514ce25f4544456b89da240a1c2c2c31bb90aee15d8a7105762c8c15d8cd1193218ac0328af5070a15ac5938b330ed6273c75f835111da2cec2778b048ad718ac0328af505863bfc62a892509de1dac1a88ed719063b7c0af8640857729bc53b856b05761dac549456b8ad62a4a1c5c38b1f4515ae1c280650c561dac4e78ebf06a215ac58b8b3909062cb459f8b0911e21004411456b8ed614f43a282c30e623b5c17087cf0e2e3b7c06284df02be06a46dc86d910aa215c422887b1f4215aa123c629048d2aee16187c11f15091e16187c11f1619cc123838f0baa05e47fe4aa589221bda4bec71d1d5e1bda486c1a905c1240e422838b094122161618edf0f7d1f060788429843a0b8a1c5c0c505c10e1603282d3070a0e2c3e0817d0aae10a454f81ad0022005475f80fe90c71074009881581fe06b23e0c7c10686019416983850ed60e2c53b83511d7e2054569482392fa3a3240ad04b15ba2b5c5568de911d51f0603282d3070a1dac15d8a99071629dc40a872d15c21bfc40c8845103e218440e884b0ed6412c64c87c10f9d2056570881500ca0b4c1c2876b05762a641c58a770dfe196c40e885106a229bc2008e8d14cd205603282d3070a1dac15d8a9907161dac15d8c1b0ed60aec7ef8ae120961cb440a8343158d20565f68bfd0dfe120c5e447c189be0d4428b87c1090612840678aeb12191f065be8c2512061dce24285691dc51b663f48bf317c630aa2b5cbed186a313c62c84011ea510ae1d385d6871718ac03142758d06329a106c62b0cf20e7c4424063870a2d941c58065019205f40318275070a26dc7b2855701ae159c66a842b0ea62ce4276858d10c622a47de84630c1a06b40d780e5041a1d7c725442ba0fa255459c854509da207c40c81ad035e229c42280c5006e3ef425280730c1a0e0c04e88b90ba50e2e501838580c601940648275071632cc6a682bd0dfe25540be855718b61514414883f183e0e142708c89035e123c02a853707f210aa1c5c0c902fa3354031827507162f440be8cd50dfe25547b2855700ca1b642a284ed0ad61cec40c8845035a06bc0628037094a128403983830d92027431083670c1a2c822b5c17d1a450e2e064817d19aa34fa1c2c81f10c205f42ab858d0ace06bc86190bd0a690af639d8cd084eb05f412340d782fa155c13a8534819303245a280c901ae2d92104c5a517c1035e03180c900ca26dc5a68b4315322d842b584ed01ae2cb42008b6316922cfc5898b5b03db0f242d2861f1ad20716229869681af13b4241818f0ce618a40f689fb08022c24123870f02be30b46c2885507060e2c1c2884504120c4425082bf057a071406b456b80ca2ce21c7c6731b3d0b3e0678fa2848f18a4339820d96a2221416782d11fd5082644285d302be16647768e9a83db205476a40c980c6032464e8d4d00ca2a6464b81ed048e334426f84830dfe2b14414885919661384600815f0412307c7548d390ace32241068ba68413325c562882910b230040af82c90672090460f848308023aa46d8856704123222123c1ed00ca2a6437f8c97158a20a442484830942033c062894d070621646688cb31802057c61882b50592307c2008ea91d1a159c6448ba712521404106cfc304132dcc66541ed80ca316a064c063019207b41a18adc83db) (ReplayFast.packedGroup 6 0x20d43598db2906b1acc5004823859e1f3c320882309ce3192411c77b0c820b3c3e780630e0a158438b8b4515ba3264632820b0e1a0e34187861117222b04649481589ce13b456447df9fa62292359c17d0d662a7a3e7c4890f6d1dee72082ce8e2f195430487c68d9f19641c6431b8622234a0d4c62303510b3e32086f900c629642a284ed0d9e0c6c38b8ae10db20d4c1678c99111e207c40e88a710a22c945fc42cf8db233540af8ed520f60d4c27685450ef62b742418b930602365c56b81050e120b3a3bdc6d919aa057c76a907b06a613b42a286f904de266c5a2848317260c046cb8b17167e0414384824284df18545378a9104de11b4523471786361c5a3a6c30f16c11c665818aa08e2f05f466a87138c821b667c08a0e8637018c3678a590c820aec18d46cf8cb21b3a18dc5c51bba0c6c5d1838b8622249218dc5c51bba13b418d86d90f7e081c7d6838d10e21c3c424838b11f50c6e2e2870709da1854389826f148e0c6c54847139bba1b6648a831117211ace0be8019066a0d542ab888b091e15e429b808d1dca1072320c055152517ae3908f0a8b93015465945c58586377413a850e8a4b3b7469d450f9daa0d4c83d8c170e423aaa18dc76f0635140e5c9895889f32144443440f8df61cec32044058cce1964567438d8e563a847d6438789e2138c484431b8cea2d52167c56904850ade10589f48487208c29240c980c6329202ac05500c63294064805514e106a61e4860481933be4064859d0cb21cec02a89cf04860adc064876b00aa1c0403182c3110a0b8407a81a9204a0d9c33f86b30f9e137c6478c0704de310215bc0c9139e167432c873b00aa0adc121c6fb191e2b945cb8b4d04860d0c40c82bf06360c3448f42b78e8a158c48680c900aa0b0c77f8ed705c2081c06280f5056e0afe4d58c40856f19646378cb1123e31047cf884710de3eb46b2860d1fbe329a13ac0151ab109b65a790dc84872e5c63785eb1699067e034906481931c043a2817d0aae032438c888b091e231c2bc857b04860b0c16482d10a0613e2083c55702fa104443d8cb88193155c0be859d0cb21cec37d80550e02018c3b589cf110a409406487b70cfe11fc37886f51dca0cd419c8355048241ec046840f2172117c22d8b5300ae23b45cb8c6f169a0e3443f405784ea32c202acef900ae273c031805504da041c5708c77192232f45768b57173a12142b4853d0cba1bfc15b881f1f86213465b8ee30e2e24843a68fd51891041e02a826d00ae273c3b5870100c605f42ab87b70192409423f86f10dea12243e3867f066a0ce4772835520f6023420790b908be116c5a98cbd16ae2e746248cb70e761bfc15b85451f8503260be87b70dea0cd41aa87010ed6155c81287451dce2bac85c87130b05015606486fb00ae273c3b5870100c61d140838ae100aa158481286550636067c575897f103e206442682cf070e1c043b58561204a195437d859d165e0afa167cc990b3a0b3a0cfc19f0a7a2e441868914833f2b8437d881f033e213464c838799062e8c3b9892486371584287419f8b3a1bec3b5881f10362064426886f059e0afc242856906360e3455688fb133618340cf431b9dc62ab45d2820b1aca1f7c5d042bf95ae0afc5c542cf95ba2e4415fc20b056e171437385c880ab2b8437d89cf0e8a0e1c02a8aeb04e60afc37d838710322074428859d059e1c5436c848306361d347548bf2863715a428f8ad706362fca02ac38715c21bec3e38055057f32646418c550ad21d3202ac6fb070e206c202881d10a220643b5859d057e0b3c1b382a70e2a120c4438ea902be1d3456b8bf30416158c02a474d903e2184270858c8e2b30ac5c085eb890a0e3615b871511010e1e2a2853d18690afe2ce86fb1032211415f82cf0ad22b5c4b4899a859f31945c88c35056e1c545a042bf857e15a448882cf18550afe6328c35203e2452083c0c900ae1dac38080630aae1edc812847f0dce1bc437a8489092e041c7eb86b306cd041e0be833920f60cd41aa8edf0e021dac2ab90250caa1bec4e7867f1dca023420790b90ace117c22d8b53020e2be46418ba318aa331c10582b70e2a3bac2a284e10b363a9449285171b11041e4e7833506aa04a476f86fb0e761674083854518562b4c62c8b81189e082c15b87150c1e1a0c2f582ef1cad041e39d87010ed6409432a8819108a1ccc7eb81ad09be183406284a11a51032637d8057139e041c83e8b3f16c22c2432c82bf168a2c5c6028485103e207440c8ea9109a21444228b2d01921fa42b1897d15510afe59f871516c2167432c907d0df6146c0be87b708fe1bd42448339153e2ce412081e50a8a13844039109103a3a941c48387071a21e415f88ed0ef6111441a8406820f1bec02b876b0e020b0c44282e102fa031407a81a915c2409432a810718ca30d42a28fbe80af3be402b44f9824221cc38c8d51083a136400984f91029015e031805704da1ad6576834316ad09b64e7876b00c60b0c77f888504da3b5c0be857d06ce1e9c6488c77173a3f3c490426d9e1a049400a82d1153d015e3a8805704da041c213450f9faa1b9c28742e98e9a1d2c59f8b09090a1fa438a82e91dd9109e4fa8343141d041e2be89cf0ed61c04031874505863bfc4428ed705c2057c7868207018a06a407a902506ce1e9c21381070d6a)) (q (ReplayFast.packedGroup 6 0x5e46e44aa589220e02388c721154918f6388863c91e308744784aff843e2bf60f985ea95f70b0479647a59f961e9242ac74510a92bd639f873b17b52bce29e8b4895d71cf439f8bc495b71a2c32646958ce61a5243fc87f1882152c6034ad783aa0cd2567c54514b12b263a1888115792b0658e8b5b16c22a842cf82491ab51b560bd86d4957b123c80e4abb8eca3c5c0d74aa98396048a463c5a70baa231c02085d284cb07d41324aa7839a0632538c0151a4128261b9801a93a7283c4e7c31311c922fe19e88be84a318e412849cd802a3d3c7ec49b786fa106a4d5c6f505c12676183830303a2048a48dc6f10bb1091e381891b0e0623b412342bb810e0aea4cdc6ff136d25f624c80b705c125a611c85ea92b33b8429b417382e606b247bc8f715fd249e73f8e6f1cee382c44b8e6092370b0480e49178cba2a3213ac27517ea30ca486c1770a6523c675688a511e1242e38f88810ded242618388fb817a1bda47bccd104922f7a478c0df05c123b63908d9291d73ecc2ea48e78baa1bcc2d485ab05c6232e06f801a918f169c3288fff0ba9229616282c7003522061658880911f074c0ad488b82220552442cae515ba15a456b4881859a006a0d3c1a702b921fe2a2854717d921ee0b981aa90e71c8424982cd0ded21562ae8d72909f0464180483581ce0b92411c6f506052046760872a900b24542b489108f9f05dc29b47c9816a02dc37b47b78ac63412392c5570a611c5e5758c850aae106a122c1eb04891c5603081ae8e271c3453346d5892e14ca35ac6610c4118f63858c7c8653096c2d386710ca2193422c863d19be0ca419b46418aba34aa31ec061055a0a3221ac4350ec9172626c8ceb09a517163868c868b3b1ba4399457989061204630450f861e27f2231c3c909fa0fda21cc71f0c050ba62358054857702242c242758906121461440c98ac212aa031c91709d6319a02ac0550192018c02a8275197909de0be8cd484eb015403182750c820b24161826c84eb0ba41a9827705d23b5483d82bb04ea365c373856104863aaa174c7131c820aea0d8c4e703610aee02a80630576151462442bb85762e4c17442bb8c821be402a806305760ba42e28cd502be1cec5768c7719221ad432e8abc85d30154031864104da018c02a86411bba0b465ce831112410aee03180550c8205f466a82bb04db2e6c5ab41b189e6242a0d0c70d18ed035e2738c2280ab0ba40d0805501ae32ca0d0c0d703420b2469f40d78342035c0d8826d05922042136c0d700aa3342121c0e91f6d06c60d080d705862d8206bc1a105920ad437a86410872035c17481b104da3bec12141b185d2035c32081a105920ad4581859d0cb21cec37d8343061e2aec4cd87251b663a942418b8081af10e432081a105920ad437a817d0aae222c29b857901ae06c406282d11df6155c121820b06860b74402886f1e860e0c85a42d185920b0c77d846281af068432080d705d1041e3b786d481af05f42ab86590e760b2416182d101ae06b40628b0302fa155c37a853705920ad437d820b06860c3c16e88090eaa15142a3810716d110e632081a105920b0c15a86f50f6e0ba421c871904db15842ce86590e7609b429e8db288730ba40d086f50f6e190416482b51606167432c873b0df60d0c6d9853d133620643928ea509061c52174c1a10586283a137c4e715ad09b637d89cc8363158425781b1087243320d0c1a1195a09b45c9826f04da3bec2e481a111ee0ba2136c1a115ca018c13787050ac21c5c2e482e903421f241368ed520f609d46cb871f0dce09041a9850f1d5603a425781b306be00ec7b4450f841616744ce80570c7a21fc4368fad06261854287426d954e1bec1058343061e2e145c684850f9e18545ca899d16da361c56d840104d91f3e57d8561071a23dc26f80e91d9117260d085c88d671cec2a089d28a1f11b442b891a8a071c7437b82bf8b5e420a137c1a1195a1acc137864105d206843e78503104614fc28782be90472e4c59846b384de19040d086b30f9d0afe5c98aa684df208c32082e903421bec6208ae5057e09bc4cd48238c8206840be8cd51a7e0ba23e7ca4d09c631ba3e4c6b30f9d1dee27888d8859f0b3c46c44c189d6247a174c64103422d346ee891f0b8a0b3e1888b968343130432081a109e6139c17488230a7a0b3c2878ad71df623aa287c6fb106906860d084c185d2208c3208063059e130477d8cae89831584382871715f214f439e86fb06860c3c414885919061fa43e48ba284870c4c47341a185d219043bd8055059e068477d8313172642020d0c2cf0ac20ba4411853d0c821dec26080e9035a057c2878ad70ad21214386871904860d4c76a81050341143e32c853d0e7a1bec1a1882910b21fa453344c1859e0ba44118641192a196429e86fb0686266c30a8a670a7a1cf440c884f0ad212143868b2f09823ccc4ce8135124d0ba632082e909e61dec167850f1df623c2287c4e7167d0ba63bd8b61104619043bd82cf0a1e158407481ad02be3bec29e851b05d20d4c76a8c1720f62c5c59f870906021214082824285d3167439e86fb16022824174899d13f627fc200848517d627da174cb010b3a196429e873d167e2d8c24282430c2a0ba4310450f84ea143c3bd84630c81213618888ca906b1ca44cd482390462e4c320877b1046) (q (ReplayFast.packedGroup 6 0xbdc17f81ff047212640198ef705c605ac502904b14fe1ca41898e23029e236a24cc23905fe02941ed8053022a04447df801b08a616bc30041ff9c4e00440ff81f300a63bdc2eb814f1c461cd43948a7e88630bdc37b8375017a3a4424c41bb837206ec1b9ce0d05f2386a107c20f0146377a107c1e9040e17f470f85ef1c4e177404780890046012468e878b0f1a38843f380a50fae38641358f23041e18c477b83730862107247dc0bb11f53f86149826b206d02fe6808cfd002a02fc7f086f711da1c7411d4fe1802a17d411c4fdf9c46183439a81490e52238a7eac08f01460f5c7e9ce111bbe388c0a2804c9f9f07543238fcb9dea1612295c3310a5607541ad8d0119fa0bcc17d86f70bee3e0a7e1c63104cd3efe050808c8fe30b9c17c87f11c19244e1db891300993ece14e8f909f5b3eb40ae843f023204541eb8e1f088e3ecc7124fad829e3eb27dec295087638627dbc4531f6716542c14fad9f5a028c0ae4fad822a10fc0464f2f86ea3cba00ecd0119fa40bc0228e13003a07cc012801b06ea38727d5c1d302450a2670b8e131c320a2413589ee932f335c4cb4c67888e319c7124fa3869e386a3f8c1350fe121d61298f390f6a002c206461987e6389c35085e708920fc471187290c3221d47aa82df076e3656005903c8d0f0f6c70f40038d420a54343844b1c4a3e8c0018c671b2a377a7d1c6a10bc20a547d54fa1837a38420f0c1e11c1902be7068f41015d3e6e0db8e109f17361470b469f905a1e4c34f8f149b2b36540244f8182d23862030c0610365310e2558c4302053dfe76b8efd1efb00f407d4f7b8cce19945634f6589a21bda7abc8811b213d4e39084d6921b155c4864f4f826604327a1c1b90972043272dc041076138de01f81008f87112c3e141818302429a60ecc1d1cb5357e379864520fd148e2418d5f0a45378e05f8184827f38dc09f8de29e670f3c2e94dc9873e372265fc389197d3cb624084e309413cae1d1883c9e2f15642828d8a9e170e0c41e4eff8a2e1c6c39a4e078bc6381a739c7671ce53bde70985bf1c393bd62c185510a6d209644e88252015365e33c85d28227037408984fb02b1272600b84950faa365c29849af935e15144e44eed8a9215144d343af93821524647432b8cf60ebc1954eeb84b640b4038c28f013a01c2754c7bf1b3600f47544ee78f4e0d9a772c4590d313a867508d649a2f3fdc68b4ee3878a1362770c25b1da93b762cd8f9a9d9701cc0ae4ec9935e033c4b64eb38cca10ba402c805123d3aae33885ad0c993aa612d825d04453a9e34186a29d370fe46884e8d8e0a0c0c18381d112123fcc0914e7f8faa42142984da19b42435a737c2c51dad398633d821920b5396633d85d49caf157c1d484a896872d0c00d4e4b882a42e256bc1cf15ad390624789b69c57121c705c721023213626f5c7050e86154c3b24de98ec60a32039c02f00e536b601c8dac9acf121c6b343378ce2096c19b83330de602fc7f886509bc3117c34b49bb8b5a26ea6e4c6790bb536ee2b084ae9b731a2c6884db385d60a841184db188220e02411c6e7104536962af84b09163387470a8e1f0892079c1b588b0950f29e453f8a8f0c1e2a1a53ccda514fa184c53c4da58c2218545424d9f839a0cc40c442018402097a6ccc5052121365e0e78184827f04fc71b8de09b270be41af47f583721fd40844d898066089410f867b0ba5361e0e98eb29b0b07ec11b4aa981722aa26bfc45506f20f326bec221097a35ce160803d05c135ae3c283b71ad3002c79c4d5da1a222542ec458d889616326adc44b0d11356620a87d49a9b02c4092412783a2049a2bac575089a14c26a4c2a70d51350e08c815a9a7f0f1c6764d398ad23692699c8a50036036c1704d2b85822bf657e89689a53185432f8d278df63e1436386c5179d348e077850d0959348607a8efc99d71bd437484d695f71c1c57d4cdd8dd23b5a666c08d198f0d5c1af4cbd883214c2657c341103d100e7638402992f32145458a418cc22902642c6570cb6290a633c0a303aa18da630c4411fc1316e0df810a9177071c45d40918aa6421a00fc091003e1f62623c44903ce22c2621c5611a9130ce2a3858c986305943f442438ac2090a193c2b9067a0c9a616c5530a65308e1d1838e983b0bb41758e5898333b2c8334c098a9a12925f1c50d17c5301637986e5060d300624087898f121caa35ec6770ede0abc35e4bf98a2e3c125fac67b1bd617625f5c6711a852f8e1d18b9a97a30e8c7e64bc9840241025e2c5fd04712ece77e822495b714f47be41e185de07824ddc66b15b51ede03687b6934726ec4d14ba18cf235fa5cec66f2009009e04980268dab155c36a4b238cf62c8a5cdc5531b752e5600c8f5683bf04fc0ef4b938ee236d2458c5e7116240f25c6c6fb18852e1637d8ef696fb0ab40464b798a8220625b9c2c705c11ad630986b496df150c24180cd09423bd47844b6d8a12165a5b2cb65199a198460c4b658cae196c60e4b5984ce0a3a5a9c8d3062627f25a8c08b0d2d2d3e08e8306968722044764b41990632b42b48c98813704441834073813601ca59dc5a90736174a4a6c53f12992cce71581aa96631bcc3728304965f06ec66e45fb8bf61bda593c71f0c0d2c96244848d03192c8e2d582130ba92c863458266961316ac34a4b058036) (ReplayFast.packedGroup 6 0x111c3f28e25105e074c1dc84b91c1909ae2f1868683fb001c0a7c3f31bbd042e0e98e0c800f001c713810b1c360754712814f03a238340e680a91c2202541f283d91c3a387c0128f4920bd042e0038e27006a38540da82a1021638340e98e251c220254459826b0f9a07f2135c1b510ce111c118c3d91c3d07f60f1858b07de388a085c0351c2a0a840da8e11012a064a02dc27b00b5001e00380af812a3842003c007006a38540da80af1c3e178c6b582a11c36053c3d8810a815f22cc057414f83a23392057c14f1c4a001c0578e2303fa40845d841fd806a38543c58fa71b863dd470d81d1039a38344608e0e815f00d470a814f1c4a01343c58fa71b863dd470d81d1039a383470784b70152316a003c0af1c5201f40a78e25088e387c003878b009a0f5c804414f806a38540da81d303aa38340fe8e1a815f01f404180351c2a06d422587c31c4a074c0ea80af1c35022e04180351c2a178c22382311c4a074c0ea8e0d05e2386a003c2df0f42370c04180351c2a053c2ee829b045a08c470b81e5000e022c70682f11c3607547088e25063e12dc7db408b836a022c0e581d31c1e38942218e2106f2191c0b1c26708460c64671414f9b861f9c03e80351c2a06d40b18e1b029e38940e98e0d03fb415c708416383a207340ea8e111c1a02a4712831f088612cc6bf8e20829f01f404180351c2a06d40458567088638841bc8d7f07ae02bc0e58e0f1eee41bc31881631c2d051e04c8e10823f389c04b8e28821706d40e881cd03aa383405487e31c49025e14c9014808b025c14b9037069609a41358e1706323a8a01ac0351c2201146ef811f022a23940a383f11c4501167088143021600d4708809503a638940e58e0f03a2386c0da8087008a1e2c3c887931f4e1f9c4058f35029e08dc6c281e503e6385c7098d1b1f663ee470c844b04d20acc3578e28829f00d41738115062e273c18a410b806a340467e8023004a384c70e81f3047208dc38f82f702363cba01ace0d006a38a40a782ed0215053e1ed8e1f07d60fcc08f82e71c2200d47148e0d089207f424c8e1901320a640a78f0083fb021c0088734827717c411c410b9c1a06d46ef88b31c2202540858e2303fa1ec409d433ba076384a01ac33b07d600d2290c1391bbd0fae7068359826a384219dc08700221cd47088ddf1c1a04cc0858fe71c45042e6ef809502660cec714803503e6384c01180450f16370c29081b5039a265c054810a8677377c0998095036a1f0c176833b0002008c79b8e1305320a7c2908e1906b2385a19dc8b3036a025417687d90ef2383c15281cd1c3507f66ef8e23201212dc3dd8e24829f0fc471184b90d0d047e04382371b0a00440fe83db00a6387c67a8e1703a2072c0e98117029e386c707833b1c4a388c19084b5145500d611c85ef178a387c2ee8087006a047c1f58ddf0f7638942238e11012a342c1f18e1c8f77074c0ea8e0d0a4238421f5ce2700a60fac019816b1dee236a08fc237022a38343dd84bf1c4a0754708811f0a411eee11b81151c1a0b9c11c85dd036a04343dd8ed1105e1e447a18ddf009600141dc4f43846e045408fc499198d00d611c8bc51c3e08dc17385dd036a388c01a81151c1a12e408687bb1da220bc3c883b9214a001470e804b07ce377a01acbc51c3e08e4711823705ce17740439027023e38940e98e0d1c22148425c8f4300a61eec01a882f214a387208fcbc51c3e08dc22384b5203e235408f8e0ca04f388c0e881d51c1a135471284b711a93f9e6ef81b503e6384c01190271c3607440e681d51c2238340548e25012a12dc7f38044a04f38441a48ddf03e6384c0118095008a1e443e990271c4a074c2908e0ca04f06d42c581e2a03f12dc0da8239046e2f142ee82e71c3e04341d9c7bb105e0eca804ce23028a3842672c1391c1922ce0a18e108f8711241eb8e1e876712fc1dd42ed8d020b9c04382371b0a08f40f98e171c260a7c17687c30766377a176c2ed1c35148670d82ed1bbe02540da85211c26008c3ec80451c1e1e2c0e78dc31c4a3d3c25f90088a4333947148ddf012a386c80f8e1f0a420134712878b039e370c4598e0ea027377c70d8297012a3c847098023206e09a41358e1703f63a6411f82611c3e17743238d1d1c4133966ef90131c360bb470d8095036a33947b7501f8bfa2252290c095036a021c25f84470a420a9414b829d1c52386470b86af203b09ec15950158d420aaa809cddf00f60a7c15282991c2e386c70c81d1039a07547088e0d0152389409983591c26008c022878b1b860c7c82f9009896e387c7dbc3d71c450d6679083591eb52ec61e88e1c8f87075470887c31c490ece00880530766387c1ef83c717610ece00880530b6200541d98fb71c1a07441f990709f6f041467a46378c6e38924cbc1fb1c2e07cc7098fb70bfa083c4cb8e1e9f6f12cc00c90051c3e12fc25c8e251c4607547db500588ba0f32800c293014a38627fec5dd04793fc60e8812894ff29fc70d8ff11c2e020c03d860d014a02340b48453089a387c7148e210bbe0dbc0ff8ddf1b0a244e17c8e0d0272244a0ffc1fb1b0a07fc24c4a7f852e0a9453f4ff185260a7c53fce190faf38a43c6c0a51f911266050823909321cd667a80528933389c019803502d600d40198ef71c1a384409a804f11b507fe1f380a51c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc470b826b048a18c43238e251c42111c28f887487e3070400280a7002e07ac1908d4b053605c422087dd0a3638847cc84230c620952122c26b0c8a191c37b871d1dea12620b7c007011a0ecc126823305d602e470781c10692083c70a80bd0176029c00b8015045e11ec1228e21084a09ac7638e170a3605ba122c017046611ec1f88e1f05d602e470780050382083c70a80bb017a001c046822f04a61ed41b7869b000e340467e8631081a146c24c86f70c8a091224cc4cf0b0911ee11982eb0172383c00281c1041e385400b80bb017a001c046822f04a61ed41d9824d0692029c00a8d0119fa389423d8e210a3e402c1908e1704d6191431886f7081a0dbc70f84d1200911ee7078425084610742aa8532884b18c43238245848a385a117cd0119fa109471284470886387c7109005045e3d92212c0071a0233f41f88e1f084a110471044258d3211cc23d90290dee133c2c143f1899a40121d9c0bb04661e4405c8e0f038200141078e1505d60214003843f011a0ecc71287fb0fc20d2400a805d1c320aac34e8fd51c3e110471086990bba0a6c70b864704d50ece2238fd51c3d0bae003808f1f9108ce05c8e0f03820d241078e15017600140538015000e38a4119808f011a113c228844d1c3e389471085e70a3e0bac44488371ab61fbc178c63104d6385a175c4511c4a1134710851f00fa093441c816d0ade077470842339c5202e470781c1041e385400282f107663f6c0428f911e7620e47c7823309660bac70f85e7077a002c3c742eb896602e47078007099a38942b8851b0a3e38842c484da846702e470780050382083c70a83b31fb6217c1758e250466179c2f08e1f07d70f647134233800a356c318823285d7083c70a80b91c1e00140e083b31f223e3c7ed8f3b002e33bc70f85e705d61e7a1d9c0bb0172112c22484451c4a387c71084c71afd0bc671480b9000e1774178871d04660ecc21f844b1c4a3a542c143b38c6217747148e0f038200147ed885f0d1108ce05c8e0f0692083c70a80bb002a09ac70b82eb04650bc62ee8e290172383c0e08349041e385405e80bb000a00546808cfd0dee16b41358e1703d60c8417882550c7238846a58017000e10fc2c4841c85e3001405387ed1f3209343d681710892111428d8e1f1db23882135c33504cd08ce11988a30fc1083e05c8e0f017a02ec0028d0119fa025417382ff05f21bdc70d81c1041e387c03f83170b5a38a4178812d0892385c190826b053b3f6c11487fc84d704b470b8007011e02342268fbb1c41083e04a80bb017a340467e82ff0dee047400b85f70fd5053e2fb85ff0ded02fe20683191f8501ee79a8096800b0054135823700f638a405f8e1f000a09ac04180a7000e340467e82e7059a053c2ee85f50d220c5c47680bd092e38342c28e25076622ea0a7c26b00ff005411c407b800a09ac00a8681054a0a7c70d8e1700f608dc11c8d110ce20d4c12f407b84d6005411b8005053e385c32482991c320a9470d8681017e387c135808300fe01ec053801505ce0be417d8e0d04721774300814f0272342c0848e1d1da241dc3c8902f1c2502fe002826b1a0233f405f8e21053a083c714429d802e005479e85fd0c860b341f8420f800e0a647c040bf800a09ac00a83f9041e0b3414e8e1b05f20fac05f8e29053e385c12f86711a2208e205fc0170bfa401424980bf01850a76166800504d6005c6808cfd054a0a747148e170bfa19141f8c8ed20090fae18c820f05ce09ac03f80a705f238341f58ddf1c2204d408487b31ec60fc422e845b1c52389414f900b1c2e0cc470743f1800e028c04643eb841e09ac17c8e0d05ce01fc0538007027204247688791089e3f54046434b978a38a2107c26b012b005411b400584d6005411b826b000a38a414f8e17025a0a941a98e1a800b09ac0538015000a117422f84591c3e3894710820f04760b9c04a8e0d097e22ec7698c60812b0054135820f0476340467e80b9017a0bfc17c8e1b17920252178c2cd01720be419a420f800a117470f84591c420dbc22f8e2504d6020c0538017001e340467e85dd076e209c7b1820f063232e480583170182383a107c0050bba1164710845f1c4a117470f826b014e005400382671c2e0a7470d835b084a0b9c0878e0c800b09ac041807b002e003c00a80071a0233f404682f104ce385c149829d1c32386c7df8ddf1c2208e42ee85f50bfa083c70f8e131e420b9c48582f91226050c0608e0d000a1f6470742f184d6005c00780151a0233f465c82f104720c5e2fa85fa85e3005c18c826b014e001c05e84970182124c70684231c1e388434d85dd0bfa387c41282ed8b0a3892150cfcf092e1612135ce1504a30a8c714800708a63ef2117c4590c863dda0fec62f150e389a0f3c449036b05a470f4095853a385a023c095028a011a09bce1703ca042e14f8250813304dc711408b83ea09ec13040358bba1a62003c09903fa389c0038ddf006a38540458e0d03a2386c1358db28117042c0038ddf0132022c70c81fd1c4e00d470a810505de055c3d38e1303ce09ac117410b800e0fc46ef40998fca20bc0fe8e27000e377c01a8e1507e20f6c1f38e231c3e38742f190a5096a12e40858e24811707f471380071bbe384401a8e15036a0a5404c83f107b60f9c7118e1f1c3a178c1b58d6b0116) (ReplayFast.packedGroup 6 0x146c24780a91c1e3d3c3d987b91ec608a479a81710ffa0c6470b820104d20d3204acddf0266404a042c43f0129017e7088ddf0106385421f8007011a021402f8095a0c238842208e1f0bfa11e434c405f800e10fc2c184b3026601f400280a91c1e017c18c831f06b63b4417982fb0f220072042c0071d29020e03e80810106064a02fc081087e160c84f84b30a363d9c18f4005802e025470f805f1c1e001421f844708823894710852d083611ac83040058132389405f80851c1a058c0428e0d000a3854177808503ba3832002c0991c4a02fc0428e0d000a029c00a800708a2384404681b90146377c0998cda817f001c3424099802a026470a8bc3013238540428e0d038e025470f84bf000a029c7d48015202e030a04cc099012a387c05f8e290bce021470681c7097e001405380c31f5102fe70882eb010a38340e380951c3e12fc00280a7026a18ca05cc5e700ff1e146b483bc80bf017c0878e2900fe38540428e0d037e001400382eb01723efc0c98dde8173043c71480851c1a06fc04a8e1f000a10fc22c845f04a63884712882f06de406a02fc0851c1a01fc70a82ef1c3201fc70a80951c3e0214706805f1c3602e46338ddf112e384205cce19028e079a02fc147021e38a403f8e15010a38340df80951c3e001400a800702de1eb402f80b902da3d8c3cc84b3097e385c18c8e25017e099c04686310c8e38841b7840d0a360aea0b7c0851c1a001c21f808d0146377c6f28e10821f025470f807f1c2a179c0428e0d021e0bbc061410f810a383403f8e1505de025470f8449010a38340df800504a620bc7ed8f3b00fe38542f3879e8187025470f80851c1a029c003808f011a11442268e25021e388203fc07f02be025470f8085002a001c0b7823705ce0b3406184970926079c21f844705d9079e0428e0d037e077600280a706b23cda0e1c7f11c2105be2ee80951c3e021470680a7002a001c047808d08a2113411b8e251c420b9c087416d810a38340df8005049d02e60428e0d037e001414e4099810a0bbc70640958132021470680b901320b9c04a40b985de385204cc44f010a0264768879107b6377c0b68e15017238640b78f4107a2345470e416f828e013205cc015000e02e40f3834a82db0f6c6ef80991da21e443dc8f3b000a059c0b68e1900fa02e20b6c0050f5601220b3c7ab1a2502660428e0d0132058e0dc8e108133021470680a7021214841ef80991c2102e60428e0d000a029c003808d1f7e023c6ef8e11026606e479b40859c22070c70f81671c52001c0b6808d010a112c71284cd1d2a0192042c0b91c1e06dc0ee816f1c42059c714800702da0234047820f1c2a00140538017002a02147ed824d10be352c3448e170c62058a0eec1c31c3e059c714820f1c2a17841f541c382ce38a4003816d011a023c1078e150172383c00285e7089209aa0b7c1671c521114003816d011a023c0b78e1b0172383c05d8005014e077470f822f023a131c1ad8e250632070c78d900a845f077470f81671c5211141fc800702da0234047816f1c36083c70a80b91c1e02f400280a7002e0f342ee82451f9638920eec1671c52083c70a85e705e1059e003816d011a023c0b78e1b041e385405c8e0f017a02ec00280171a0233f418e86310642388419181dd045e1bdc3228d5f1c2e0b9c08e81eb0f461f747da8f990f323e4412a8167046507760b683230d321a7467e8d01000e02e405d80bd02de386c18e83211c4202340478e0f000a029c17e81dd06b60c641588e1905561fdc7b1900b1c4a133c150432399fa340400380b9017602f40b78e1b063a0c8471085dd0be60bc470f43218c86191c0ee86f6863b001c0b6808d017a02ec00b8d0119fa1a6c34b85dd0be6387c1788e2108e61072178c00702da0234047820f1c2a02e47078005088209ae7cd8d6a848b070c3d4808505ce09341ad8319201508ce31885ad081a40141b78e1e83bb0bf483f416d83ba091470b843f0172383c002816d1c3e116c22a845d1c4a388471481c30a3e349431c82530f161ed4119416d841e38540ee82451c2e07ac21f80b91c1e00140538cfb19fe09ac714845f08b2389471081c30a3e0dbc0428f9104a63ce41268f8f0f6a17942f4900b02da31842068407063a0c8c25d86350f3509ae0f5843f0172383c002903d0bce1f946a5882f038609ac712836f08ae38820eec20f017202f41758451089a14e40ee80af815e377a0eece0f089a38842288e250a3e113c71481ab03ba0fcc30241dd9c2238542278e1f0bce26fc0ee84651919091605c8e0f1f3610fc1078e150172383c00280851fb63e44129824d1e763e3c3da80bf1c52091422a8e1f0bce3654135c43f076d091605c8e0f000a10fc1078e15010a093412987b5017e38a47c88f8f014e0054710826b04ce0c64805824484d73884714843f000a094c3da8f911f4e3e3c31882330a3e0916712845b1c3e179c7c34233887e10341b7836d1c3e38741ea83d11fa50706804804c817f10fc053801508ba117c22c8e1f1c4a388428f900b06de02fa0b7c0b91c1e02ec00280a7002a0d240e0823305d60ecc126816f087e117422f845904a6387c7128e210f6a147c805836f06420bc4206416f8766093411982eb0172383c0e08349041e385405e80bb000a00540038d0119fa05bc2ee85f31c3e)) (q (ReplayFast.packedGroup 6 0x42c6ef8e19003a385402484b3004a023c0228e2509860702022c295088e3e84012808f021614746ef401d80920094047810b1bbe0014003805b02421c8417b80450f1622cc00e4045808a387c0858ddf1c32001c002805b02420be470d8297004a023c02e8e2700f6011c71190031c4a111c0b8886680f7001c002812100921c84259810b1bbe177403d8fdf2006389202ec007000a048417b80490e4212cc6808cfd00ba17742f6807b0dee1324712405d902e001c002812105f2386c14b82e7112a384c02e8e23200638940b8834e80bb042c6ef82e702920172022c10b1bbe3864003800500b6048417c8e1b05ee012439082e7004a023c6808cfd098a132c2668e23029e38940a48171003a1e2c02388171c4e011419d405b8092340467e811900b6387c26584d12061016e024811902560094047810b1bbe016c3c5902f1e42384a02dc049023212cc02d8e251ffa01ee2238f550775016e085800519f10126012808f0216377c00280071a0233f4094812302563eb40248e1f0096386402d8e1505f20bfc17b8e1b003a1e2c40b807b1c2607cc7978e1d1a16177444a407b82560b9c0858ddf00bb01140dd8e1080b7012470f80350096386414a810b1bbe012470f8005000e04a40918fad004a023c3c1404b814a0092024c3d7000a001c091810b02b90096012804b1c3d00960028007004a020402d805d0966048c7d68128804b012470a8035004a0a540858ddf028e1e0a01ac5e70069017603d844100ba388203dc0250092385414a814700fe02e401ac5e3006a38a202ec0071ed5016e01280491c2a042c0534049800e3dac710804b0092387a025c007025d01260038637088200940a3810b1bbe012c71380351c520a64024877d1a1a1774011810e8093042c6ef8005000e05c40e481c71c36383402481210f160c22025c025028e042c6ef8007011a114c714807b0d3d009670c802500960faa012c16f1c3e012c0418e270216377c00380350d7201742268e2905663894710805b004a0f9470e405b84d2025470a80851c26016c70b86391119025604a878b0fce205c7aa80af113a026470640af846e361409b409982e2026417c82a51c3502560858ddf20f23842042c36f188d020e0418e150096389c01a8e290bce08c2041c5dd0096389c44a8f83047a1ae4159828f0cf607f41f78f048097001c025816d089e387c2ef87d68097020c71480070096077470a404b815e020c714810b1bbe0014003808d087e0f1c70f844d08a229fc7108e2506de3c544178795012a3c84709802303c6012c042812b024102560858ddf06de3c54415900f05ce05c43be8095010902be00381e11c2a05b444a8e13015e06d40f1c10b1bbe008c68e844d1c4107860418e29000e077604682a30216377c003843f015e1e0c0da40af815e042e0858e29000e028c7e4410b87e6389c08585df0d0d042e1ed83e7021607744588e1283bb0f6c70f844907ce38741b583b7105a3cec0858e150146001c30c8e1903ba0a6c70b41dd811a09ec23382b2821707741ed8e1f08920fcc1f38e1d06d60edc41780a31c22001c7c18e17053e08f40dd8253028e3864046889508ce08e40858b23056507761ed83f30d02001430281dd006607cc00d85af0c021c7c79041dd8d020fcc1ed86051c3e11241f38e1d06d60edc7c78e1102d6042c0ff8d851c32051c0dd82991f21042e1f98e2707ce3bdc70983db1c3e112470e836b076e209c7cc80a3000e385c14481e9011a11342338e21056609a408541c3828e078a0b8c1c703920dca0b7c007011905b6003843a821b385c70c835f0526050c0dd82e7028e001417c82fb05e638347b8801d087e0b9c003878b0f22370c3e9810d03c612cc2c3856d0b0638920b4cf4d0ff1059e7f08e16808f011c3c8880b029208f417388aa808f011c087c8951c25011e01180471c21030e14a8147000a001c7d38fb5009a059c0958f4105ce048205fc5a70bb100d671386ab08a600d405f8e14806b389c1f783f302ba38440418e191bbe051c7118149009a1e2c16f8f5507ca38741ec8e1f06d61aac2298005000e030c706812102460b9c25987a3076a385c04082e7052a050c0a3868119f633fc01a8e1d004a41e42bf87910f261f4c4058f3503c60c5415482ab0a920d143318f9c806b0a540a1814705ce08ac70981f5000a0104504801b1c420dc470f8441006a1ea2061c2ef112d02fe2f78698814f07846ef409985ce025617c8fa2810b051c70c8007010a0174712408599ca38340a38e19000e05a470f8085105620bc768879520be00040254085800e023c0a38e191f9238a40b4808d1c3e113478a836f1c41020e003878c80931f9c00380831c2e18e40248e1f2076384c7918f80810711147c18f550bba17c47c38e1e80931114410836f0fde146c7aa80490bba0eda024c6391b861f9c0028007047a08e40f28255063206340e18e0e80070f3c70e802507b2389c2278007011a05a42c4808f1c3235440248e110d4218c43c5879310623cd4001889f1c3501f602f8e25088e387c1eb8e111bbe04cc0828e2302aa162c46c405f800e01747088ddf1c3204cc03e8081087e001c04680831c2a017c70d809505ce02142c385950fea078c71180010fa23e9c023408585ce38446ef8081087e001c6808cfd0b06160404284b30e42) (ReplayFast.packedGroup 6 0x1dc414443bd8ee23ae21ddc0a1008502e607b80b8877309f472143b789f638aa1d9c7230c790e363368ce6870f19ac6dc41cb83963cc21bbc7410dc61bac349860708ba1a5a1b9c70b0d690dc637e86d686df0b34484436da0a61c5a1b5c665081d0d662a4863a869f14245c9434d8aa22fda1a5c74315790cee1658c80864700f478143218dce42a2101c6730d1e0f1c10141e98ed607a214bc59b0c22138c14b431f8a8e0e242768da0863b1584074850d1b150c662a38592862f08e444a85ab0ba90a5e14b8dec862b1fa40ca8d388613122412142f781da0e9425642f19f060cca176c6610d450bae2d28de10c010b7e315904c840b08d410242bb8dfa3e4a15cc50709550aae3b88ec51add0aa61c984a8854b1f7c39542a38a962c62150c3c90e3a121c269429f8ea235241b3429d8cfa409214dc703209d0a5e36185c28527210c79642898ab22db213cc1d506c509c63a184891a5a22f2135c61d2095095606a8c0884a7082c74b4165993605944ef42519996334c3418cd0849f1c7426c424d83a20be43ce42479a6603ac77e42458af6243211fc34700b2153c74f827884670e7c1c74231882a39fc24b80fb007e00dc5ce422f985613c4488422d8d32192a115c55f095108a604486990d2e1d0418b420f94e2426a100c2b9067a0b720ffd06b060d07f678487c51a7107a62ce8ed680e701cc0a9419d90b2214c4148861033a163a0f3c2c1048d078e3378b5483c30d4c1648d7a813b027467040bf8cda02fa0eec1191e3a025c4408afe839f34ac67941c989ce0e320e3c5610365070e1588b5c838317e446141bb9ea63fd408e8f5083730d1c1a08ab4836b1bf46d4418b830a062c0e785308327004400a80fa82e303c406f82be82df1cfc657416d8c5242aa0b4c24900c1059e40c86cb0b85058e05b89d082270f0439084870e0a0e941ea83d311021b6c08985eb1e1e006a0aac0b3030d053e01b8eee8293053c0a4850b09ee32220a4c14f0abe05242858c1e829315642a98155029e05240b184010a1632cc28689290ad2076c13841638a1632720aaca9d029f05242a98559029e32b464c850d124a076c0b1886110a605541888ba30fd2057c0b28cd517b5058e26f8d3902ab13dc641414f82aa157c0b184a70a1a23f41888313029e2dd20b1c5530802058c286891482c710042a984a702c505562ac85530abe05240aa865b0df2129c0b38c8f09ee1434637891f090a0c4c5a6816d0d6605940b4416d8ab20d040b4cd9b1799059e2a9814902ce14ec26f84f70a1a24545a4891082cf129c0b3831309ee2cfc1888efd1715059e0ed855315b6058e1898b4506223bf45c8415597fa301c27b850d17e623f40ed8ada829f3bf4596414993ba15642af899f0aa6270420089cb0a76137c27b8b491371051e24b84951d5905162808408826f19441478459206904ce2bb890c825f006412f412989da1882090c5b50069047e00a800f0445043e338825b051d04363a08db6821704541648dc68213175c37982e281870e2483340b98dea10a2057c5a50c3e10aa054cd7319e5029e1608ed71b22085c08e801a81331b24362854d1f25025e01e803302b1025600d80db1765023e16085ea810b0f248234083a0d2020c27884f31841020e8348c6d20d213bc61440818ad2321a03fc07f123a2414270890e80ff01fc1c3890080ff13b447f407d80fa394c09c8dfc80fb050c09a8df480f71b9c37a830480df0d1c3348fae80d30d1c33480590a9e432a030c6571d79017e1ce8da480bb0e8c25686f1071d016e33d85d8809b1dbc6ba404b8dca1b9c6b0404989020e242a5849e808f07542c140458ce2096c3284035882a33a2012c21701ee0b8a011c9af0a9a152461f401d813e01ba005c6f30dca0c0a003c76103650016349869908b21942001c0691609000600282e700063854000802520023e2a002c0031c2a002c706810b1bbe38440998001004a023c00280070096386414982971c2e386c0fd804d003a1e2c1bb8e0e803b0cc47ae8ef3031a155c030400384a20006000810b004a008c7108e11006a387c0058e0d1bbe007470a8477000601f471440238016383408584450886008a00ec00b1c1a042c6ef81330096386400e8001006a387c012808f008a384c0f9903b1e7a389c7148169008d01160058e0d0216377c099804b1c320094047902f02ce1e4c79a804b1c32007400080351c3e0094047823f1d3217c408f401d800202040058e0d004a023c0858ddf05ce007470a8e1102663d2a00ec2e7006a387c040800b1c1a0094047810b1bbe011470980a51c2204cc00e8f6f021a02a479a81fb07b2389c1a58025014a386470880351c3e1a84225889f1c4a14ac70d4047804a023c04b4045804a00d470f903b1c4e07cc005810b1bbe08e40258e190bfa38a435087c31e82055423c88e0806b002c706810b0892111c011ce2900be3892000c00b1c1a042c6ef8139001638340b180351c2a002c7068025011e042c6ef87790002008c79b8e1305ce3c8201ac00b1c1a0094047810b1bbe38440dc8192803b04247a3902e8017009405280490016387c262810b1bbe386400e8e1501861f44024800b1c3e133471284c51c4638640858ddf1c2205140de858b0385002e70c801d1c2a0a5402484b3008a1e2c7aa82df006a08b400583b8808b))) (q (q (ReplayFast.packedGroup 6 0x33cc6be83028a4f1e741ab879513a6341c29347c58912154c3e1c18b016614da3cec7bb0f29149e38f860d19e602a408f8d7d04460afc293879c8f771ed423381c28f7327e419f89e280cb021c032411b8e3e046a3dac3570f59046e182811b01191ece38286f70eb612aa3d8c7050e86122437b407980f21e92300c7051d22242a1fdcb3107f618023d6c467020d139627287ac81af035c61b47ad9492139c52643fb87b60fea3d5c11506011ea67618df310091e8e0098b948f430b0409180b105c11e3e07b878e8757157c1d584ab09520e5c1f843ab8abe122c74883f1075612c23cfc5b10de216bc1f884aa89e7264c5b0422f845e138c27589068983130463784f31221130627384c08d1f1a3c676478389121e0a3cec015059626723cdc3c90e4204642808145130a4164247807b213e18021b8c2c906a60dc466a464783a2191a3ccc2c906a6439c66a47959502185454841c781d2071a3c9c4fd05551e46334823e8f1f038c00d45778aa2165c2bb8e948f170e4c1f8409b859a026a3c2c51305551e0e38287431a5a22da3bec5470a8a2f923bcc71f0c062c9c39ac3c70d2d0dbe1b7899c8e5f0d5c04647179dda15344e146fd85823bf44508ed68dbb058c69846d78ec612a2363c0b301f51b16748868489eb156436240cd89ea0332362c4f50b2d1b0e1a38b8c8987039c1728d470986057235cc0e705ca351c26181528d6b1064325455b80da158c0d743bd8ab60ba2155c2ab07791ace348808c88ab1a4481c84551a2113e627c8ede8b2315a42c844dd83a213722dec04119ed16ee0e681ac8b73064c17144f9830e055408f8d9c86e32aa418242e98cfa35d214ec48109c6240a0f1c29d03c60ba214bc389052d06260c48534863f16ec2dc85bd06e106762a58389063e1b1c3648c0d20cd066615190d6832b15a40cc81ef1d6a21040ca84f8833306640ce88868d57211c437905c8c9f200c100428f8cfa01b41474473802a1b72198cd591ada105433583310c9e11cc66b407584b601d402246a38d460cc46ac46a38cde105401a864f0b5a286234fcd6d1c961bc434f46a1818a366a34fc555082a00d46cf85348d37125c65e801a8d1317e437b46878ce21d92342c397045519de07888ca887308d421c46758162048a323c8fb0245191607d82e08c8737dc0a18e548c7b04e409a8dfe8c771efc1ad46398d8a1b343c44637843219ec47546358cf218ce2ad8d76895f12bc17146318cea01322ffc5ff05c518763b883668c33081c7f245ff8dea4242257c6f5095d17f639e8b788bf701b433e8290863f199418f45bb8b76201a2fbc6650b3630622fac0f5135636ea2f9c54302dd17c62448e928bd30cfc1a089568bcb1bcc37486ef0dea40c430345959bb614b637a85950a5901ce78680728b3b2a8c1a389708a5b0bdc69983930a5916561628dda8b2719e41d4855f1f11163e06081ac8b1718ac1d1850b0e5e1d7c3b08dc48b0b189c73945818dca1b9c2858d608aff16ac0f985d48ae3205456a84e3159509266508249178d147e58b8b4c8a0f153c10644d38e42136482c86ed0dea020a203c70d080d1346282855909610bee74884ae82a3152c1c48eb281071c445a1407f810601fa0a7c3e703e6141c1f9814f02962254268851e829f07cc11c814f03e60f9c1f9851f0a0e00cc79084d3078634ca0a7c15103e60f9c1f9851f029e141c02880331e42114c17d8fcd083e0e343af876308fa37842cb42fb88a607cc25e82fb203a20cc142856d173d0bee2298ccc82a307cc1f383f30a3e141c0a884d0829f0f9c283805107e60f6c233846d03e600cc44a851f0c3612f42b88f2105f60bcc77e8ddd029e15fc35784d28aff19dc0f9828d09a602340858b208ae307cc1f383f3112a147c11b871f0ae115ee1f884ac8ae30b0418241c98e1a07222b7c28506cd15b628e82468acf0d0410645238e86148a296ce911a45148e37b8497892e148a295c145092243a2291c495003514862768a548a3f00cc11285a51b1114761be8afa831b3b540c6450780663f12277c76106cd139627184ed14b5134e38f81f3211e180411285af048d134677e8236899f052c0588f6d02451336022845917d5132e1a0833d12d9132639f8bde898f187c847432f839a0cbc6f141ab81b206aa262cb3f09c62ce2261c03319ed12fe1a38aae897712ec25f88f909c623d225fc4e509e22e2225dc8f316ee13ac5bf44b9992a2a8225ac4b5035512de0d581b30aae2a9a25ad03f0395129e2a583891536030a24cc6e90de6180a242ce570de22e8223dc50d00bd11de2868dbc816b076c2778b6e8063140408c81570062005424980b5028a25a222ec4ed03dd115e628865b17d1112e1e483b6888f005c0098100806304640ab8d4300620402222cb2318a5110e1ec8f32819b121c6e640cb88863b2406680cb166d110e48288c901aa23ba220c9b10a92310221dc65f165110ae5f3865717d110a637982cd18a5109651f84238cbe290a20dcccf0cb23302205c6e90dc2102a207c96b067a0d144c6440d868a0d0458740bb81763fc2205c6ef0dea43fa204c40b0812258a0c5c18b0a6d102620583411621101e3878b8a87e30374076801a8547199415141498ac205220a2c71d02890fae29f852287bf10444e443d38aa215d215cc55905710bde28682f68513) (ReplayFast.packedGroup 6 0x68c18789e28347007c4f241518e52193c39a88050c9e11b40a8850d2142201411086f908560c3c5b0892d13f61cec02c8755105238b43e5883f0b7e10b41fc8401140212242a981a31b450546287874d0df21cec1878a05125a27ec02c81508c9f11b43ef801f0e52193c39d86f9100a2064422886d0442007c41687f50a1a428449789f7143a284c10580591c5920b600f882d20e625ec8228972905b007c4fb8a1d14260e2412a480586861ff61a3892c8feb007c50a47df803e28823eac70d0e1e2e1a27ac57309e914de3ef828a834714dc062815f03451ed63e28da282cb05945ee40738ac23bec07481b300e606b23d4c54f0a862daa3bcc64f0e6b0c3c42646d78f1e0b82327c8cd13ed191e4a1834713e5180e2a682ba8c03016406a80008ba30c3c507457f922e27d2292c54d0a8a272a231c3550a49115e2a6897882ff125c0bf87d4889f0d0419f892a88630afc30143cb9dae0b9407587070c1a17941e588a488570c3c50243fb8732365a1e7c23906dd0b4e3e480fa8097012c30987a882b310ac3308456828f00e401e81b28097012c39a413f8042184c6428a8a817b1bcc0ff40218042331432d8c128173193c40c404b8cae198c57740218cae1984608401f87f6183400f80bd027e008478b83a30a0a36042eb804b0dea122c80c814f099e0c1a010c0bd07f6051c1fd87b5017a169430682d30eb200841608b2b091602e40ac860080430fec3da80bd003e0b4c33d860d1e2e0e8c0b58ffb00410b4e5e883fa828f19b45e8413f8ab23cac1fd40bd900a04fc160801f0f6a0fec306871f017a1d643368b2b0862008411a82d3028e0f3c1e1897c85a71694381860d02d602bc17183750a463b0a05ec7b507f6007c09f860d20b6087410a87f1089e0b4c11785a50ba61c7c1ea80bc88b3418c24f854b17f5113e3fa843085a70fec09f82c10f6a18346798215043a113c3ac866d165634cc1bd908f05a61a5a227c13f07f618342d28cf3043a085438f801f0ba6144c3f883d501b6222a218c60d07920f3e84784650d2d0be6528861314a904fe3da813f0ff90bce1b1822999b2165a0acc235004104fe179860d003e0fec22781590ba21ed438f866d0b4a08a4218846307f605643ac844f0cf629c41148f3f0c1a1ed438f866d0b4a10c4381836f1a120be409f42f387f605643da866d0b4a1d7c306836305e61de2114c44f07f6056433d866d0b4a1ed430682290dae087a114c44f007a0fec0ac85d10f6a08a400f83778a2605720acc7290e3e113c1fd8fcd00821ed40ac83771fd618341ea83fb1f9a02f61fd8395017a0f8c3de40bd87f6169438f870312161f2405e813f827e23921bbcfcd072a0104440841f0b4a1c7c381860d0afe10e436b8303060e0ddc22c864682b3113c00f851307f63f341ca80411102169438f87030c1a0f3c222872902b10f3e7e680410e3e183410f857f079e411a175c16b07c60baa227c44f07f618340b5838320b619e43b187590caa169472c90ab0e3e007c3da8703015e0e54485888108fe1b5c2918feb01063b0c06081ad153e20b426f82ea905b1ee45708b53132a201a415ca390a9e24d2413c54b12650bae82d87630ebe05ac8558597079e0baa227c3fb0f6a183482d87590b4a05ac855871f0e06113c36bc2350ef1052e0a583208baf175c2ed86f10dad14862908a72821318342eb81090b5216ac3c748258cf61112410c7fb1415164e6cb81230b25205e04382b282471b9437986eb0de21c0c0ff80b1024607443f5481591ba184c470480b940e0cf4518401f803e20163da87fd95221fee3098a888ff31cec54647f78e162a223f6c0a505651ea674789f28e6b331432e8af080431c7c82385a50041113e1d3839500361f24221c111221910c60198053029e3c9c30142298c1a16942eb838d0e3e053c82380218e6a180a00fc3fb0b4a1c7c3da870305ce1c8c30682d3004219ec5918e590ba6086c1f3841f088a2f442218429072a0f8c23e908f208e148c04f80871e4e08a47e387f5016e02f4060888b00fe1ea46f9801e804318341fd82d30f6a1c8c20f80210ebe091a169c44f08a6423a123cf7906cd008620f85a50e3e1c0c306905b0ba62f4422183d5074e0e541f1908f208e220422982350d2e11f43f88523043e1d043fa8065045210c416982470f9201fc3d480c11cc639a472480211c1108fe52389f5047e251a26bc83d09ee154c3f684d68feb1c0c3a085a710e5007e7188e091cba007c73147f18c1a3fac6aa85d288b31c84381860d0e82169c1c68873088a1bdc1d388c71ffe390422c864c8f6b1dbc3da8362823b04740ff47ef9fba1dee276877a8fbb0e8c28687dc8fdb075407f47eb8b561fa611c800a8fcf140477147ab86ae1eaa3f2cbad09ce2eba3f1c0d911150f561ea814f208d05660888307029e1ef43e481588fc326cc4d247df86ca0a323eec60d1676174c37885ab0af5091e10a82468fb30e240da478b829e0fda15dc34501aa0aea3b2c50d1b461e2c5cd42f185920bc2185c5510ec90bc6178830a8faf006400982228fa72aa418047d196b60c4c49147bb8a9630da1fdc3fb0a4f2a043088a8882ef155c0bb9006848b123c12243fb8f2a0fec3578cc70f750fee3ca87b50f2a149c306871f0f5a04541fd47b98f720d0c19e89e68f9b0d5c1b1479d8582)) (q (ReplayFast.packedGroup 6 0xf0c1c884951b610e2e14e804b0e9a1854000801f0622045c46d429d8096000453c404b8c9e012c1c5860d074605ac15a82151d22348c24c404b8ff2012a127c2150b71012e025838b083e21fc2e8801f07160ad4069874d0c26093c025829d1bba003214ec6f91052212440c85a50e060c4446988d905c23b5c062829d042a117446a88d70e861b721c5c7fb0e99093e32b8a83083e1eea025c64f0096093c17cc3a31e2e360408480e309163ab2127c001049e15e424c424f8e9a184c12783cb1511093e127873b0715093e000824f010a107c3fe854d05f1093e37c8819003e0c4440a88d3056a034c14e8ed705c2235410a80fb02c613f41e480b1049d16861878e9c8067007c07387070c1a377417285e501a60f240198039166515e630680e71bba0b9431b82c5058e08743f8875f0ec60d9c72181b28a4307541ad448394460c44470437b85063b6a09fce6106f50306060813f1d590dee3f68366827f00641bd8c6a809700043068483027e012c10c8dc88907107c730895487a714145cd8dbd09120f4c3da839308390a8627b82a08797007c000864f001a045e2898d6f0796056c11b81171d290f2e30e860d009e034c1708ed7029e0f2c02883c311420aca1e5c1c50c0908de65581d102b50036327801f0c1a003415a80d3079608dc03743cb803e193c00682b501a6107c000860d1cc225542d285790df20b8476b80c501b608547568feb078631ac1c083f90ff220644148845107e0c7c7968a58863f24dc51d8a5b06b227b2069c7070c1a034a11bc237042a3b5a15ac21d015d003600680c78c2a2a02006c5790c9e000415a873b0a42031c4a1800d0792183400f865d0e3a1be440c870714aa16fc1e582e11206085c10880db09060afc2918a6c801b000461382b50e761df438785dd14aa003453142b580022a2a063c001018e29f2069c5e507862292063c0010cb22a2a006c6f910322114240829d1e5a0ad406380d31d4a0c7c2d185a10c2e217400647fd9286184c49f463f891e15cc31f44018802252419f895a8feb37b449b457980023e5c3fa8579083e185421647f58af2184c3efc7df0a8a15344e247df987215244d4454b8fbe257c2a5895c8fbf15342a78b1e8fbb035479647d587c61ff455047cb8f960c3c50547cb90262c1a3ddc65714811df600f8a228eef269c79689b489f3204c30984f88e9b000454845798af226b42a48c3c8af315142a689c688b315e422c465b97e2196c63f4735846e01ba396c15d0162056a38cc3a315551c5e1d2803d09610aa628684ab0a1a0aa41f846e183de3cb463246b989da139c61246af8c1a18da000cd470001197637085e48b93045c56b90b08a1f18441b044f989f20c3c50344f9803e287a279cbd717ca1504617436191ba0c4450f40d786c2035a26ac70f12c9013638587d48003000402686730c1a193c26187c111ce08543f8801711e1130e37982c5058e05267f5838e820728bc3088a3080bb1df43dd8bfe809b11d4081800118461bac339805d0292013400081030ce61f744e940018002149a02ec60d0ce6308c59d83a300ba16ac555803d0f1e087a233c46712a60d045594467868e0cfc4c44103839a040a1f1c345068624aa081c00108da149c081864e865f24bc1a389e484f31efc16184f8839b29dc2768a58820f0d1c55b410388f219cc30688eb043a08543f88017058e34cc1708053016602dc081804d0aca1dbc2338f5f0a7209e408341038dd61ef41f1838e810f0cbc0e6807382060b82000c001010e01cc07a85f505c211061d28393114901ce000808708da007c0398778810f11d4236887f08ea021a1b5c6f5058e1722171ced705ca03c445241778cee0b8a05dc1d503a21352043c46d0002015400f80870176080c30d8ab9011a0e547ca81c30f721ca400f80bb1572000402a80870406023430d839508da3e540e1817707061cb400f85d118c625345c841c3842a3ab433b887a8177000402a801f03861ee405d81a38932068c19f850e83870004236836b0c9d021e043808906b6070a05dc76f01750dae3b78055003e0dac05dcddd0d72130c1b1850101750dae57a82730df220a44248499003e1f7c3fa84f3143a11041b5464f803e1b62300c8a50cee0b8222bc45716f615244ba45bf8e0e18342f28ed705c2047c01e84bd057e181a2bfced705c2047c7be452584c21492000c57f000116e616285b88003000411f44998622239211fc76f06cd000623687f900021be41538499040e08fa24cc707003e183476b86f50dde1ba481886af093114961aa8d3a8a1f007c50844f3803e284a220c01f040e0b945098a1d1436031465f4405803e2892200c34706822a52107c50d1735079639d8ba282a31014566865d188900062ee81511232107c30d8ab907060e9c7f4820f043e0794000801f07ff0ffc2008441061e257a220c54f061e2c7a200c54d0a960c3c4ae43ff87fe2da42a7897487ff15342a58972810b20ac2a688268003007c38c85b70d3a0002037c71d0109000600f861710ee100437c830f16c224b44fd907d13fa0164037800107fe031c0698776880324bc4fb8a150c02284a0a8c40102a110b67768717186d1006200846d061e24b42a789fa885714942204401803e24bc2a7846d142505460a884f308020c3c0d144018cba0c3c3ef415182a2) (q (ReplayFast.packedGroup 6 0x36282800d105a006416280248bef0e242fb478b94aa298c14b8a84804b009476b82110bfd1106332842484e30b1437482710aa61e2c220483798d230ea0a4c215029119a641b89f30cd2290a42cca3914aa1984426c72b0c42229c39f86cd1086127c514484789ca29d453284e114ad05266aa8148889b155431840a387ee113405145438c1a0e3400040c7818e150a41bc6630cc227a2353c46311d106d640d81b50f0e1a9c62b482f905e20da3e7c563092e104439287cf1dd12016402801a90830ebc01b810e8d8b03dc362878e8fa703bc77e468d8e56229c421886b0d9e3a5c63c8c110092312a19ac7d306691936346864c900b125c40248319ef620c2097c5f9025e006a35ac5f90d6a006a3c5c78b0f1d20f639f86cd1756030c5dc48398e1a1c2c638445f88be08b23f2c7e509c613b45dd48379946198c56f40f58912154c07a87c290671a2c2d68be09063303c3348aec81870e2442d80c2895f04cc0464441888212ba1c9c3930f1d20be333865f15c520b607b87c49057223c6554183958a32c202bc8150a8a015c0c145bf8dea16fa413c7432091028e051847c900f206c0da880710de4032097c12f0db920860448698902b31645af8c548c87190c65347fb8ff61882409cc4118562bcc61a480588320e022e4c3c10b910de61bc83bf045901c6038828a8ffb18540ce47fb9f0a18e462447e18c7202623e2ce91049d1f0634685f486171d0c18547a98df62f3a0c5c0170aa610640c5478b88321f123bec26106651d361ef801a8e97300c2768be88e773fbc64847359eb610da38ec25f0009119e3958621114e21ac23344dd8dd21bd40ea84dc8e33094474346dd882633a2233c04b1aca119a169ce9105a51b5e3418cb68da32564299437587860dd43c586068d7f1d840d746af8e7e2f4a327c64f0cc6198432f8abe8c9f193c57486691815193e3328667158519161aa90a68c87324c2b48c7c8c7b32cc64e856919110dae76b82e519e60dac27b8ba88c7722e42ec45e98cde0012171c2e30422085c30040b594b228dc53b88e514de02d44a341b98bd206e44c7463781120aca30bd0330459184e32c865714f91776679863a8247169409144638622284a13cc46304f1050e2e881430bb9183e748822a8bff229436b45df8abe10f22eec5dd1c06177c70241438ba2050c09c85e39ca2178c7274005800a193221bc5f5086e00122fac5f90c9917963b583668bc333747eb45dd8bc2381a2e8c63d0c85013602686208b8708dc1b140fb802e004c07d42fb97520b92177c2fb103104d609a82ef1bf502060408cb08b7f1bcc1c040818102326a2deced705c200f475d45af92820d04519458d86ce0d8c40b835a894f183c2cd84a685371d0c2ab829a89d731dc27589208133026431045418e1a139c31044a38f5225cc2a0897682cf229c454886b02cd0c6628683a30bb21bc4256429990d6210c2e186d1094506f633082ed063230cc354858d053206f478f45a389c60662039cd0300e5168630f87348b1f15442b98596875b31242718c76873319e476b86f3058e0b142ec8399075a006a060c0c110c614fc64545439916150c4e14581843236ac76b8395074e2292268c339193e0552006c4d1001a08442ff45799fd6016a292ca7b0cbe2a2a079c0f30a4915361fc8b1287370cfc09440f38bea0e6c1d240e181e603846aa45259a6e03d42de85f489f31a0c176436b8dd20dac1e088a4897f19ec2ea86f30f82239a0cec4ed0339078e2b181e28413187c10444998c521c62037c61f00dd10e62d88438889f18ac2c043df8aaa0f7a1fdc5a907f50cb6196840a880b1cec6a94137826e193204ac0950449059e37d81668463155411840998d7e0262094c54502510ff61608f7e84e31c1413843b1964a310a1d7c6711dd50db61fe836c86b319a41ac43a591e20b8a1c5c7e109da139c4d042fb85f60d0425f42fb93060cfc4a741259a9a2dcc09242f98682252a15ac375007e0ec2127c00d1b01068e3a1848f0a05060e656854518a904fe1d7853d0a86272a063c53d0a9226f2060c863186d00361d283930f1e3a446cc4001803e0004063800d01821abc27c8820822f2cd419e8bb48213282c19e8a3481831834063800d1cc2193a006c64f018e0034000801f018227d41a387fd0af2120c00080c7018200344fa83470ffa15e400f8613143e0c4440a40c1803e031c15a80d3083e169400680010c1a042408b85791dae041c17082151dbe118c06d87f11fd6006c06081550ebe0f0c1c583808213031c000860d02121dc409f4109801a042402a81a28213007c06382b501a60034083810905f2093c54f82fb0306191217dc00d020e007c06382b501a6042417c824f153e14940aa82e082130034083801f018e0ad406980010c1a1c8c084824f0e6a146454f82fb03063fac00d83c31f8a0fda17dc01f065e0c4417d4107889e041c49842fb845e1d4c3a8874b0df2235446988d7118a065446c4109856a107c2d283a317a204243af8763042a3a4417d878f07860e044c5838b882e091a14ec7630eb21bdc3e4858e818f031c3a641b181d215840d640639d22090a025c04b130e0d1c558404b867e0d044a8400d880a012c00087230b4200342ca8498806706c4031400d801a012c00087230b4100361c5829d093200cc00643cb8b5e) (ReplayFast.packedGroup 6 0x1bc437a848b091a10840b080f9002208e474643cf81a6274c2c0824b01a600c407b42bb8fd21762125c03b0b02034c381824b074615642828f2b1e2e3c646c0816b17361b9c37886f50916123421082bb06a60d5c0b080f900220f3a15dc24b07463604378805b0932100412583a31b021bc480885d8855f016c1f48e5884970aec33d89910c3a0abc153803b0b02034c0268d6f06a6092c1d9803113a5092e0428af5192e1cac31088ad0d82103c3c386a50d06092c1a08bd488b31a5458487e8857700ec2c080d3009a35bc1a980b515ea11d44aa80850c421b24384870b0e5a313c5ad82bb13b1100640b8e948763016c2d582668653158466380e9076206b2163c0e91d96071a07fc3b701fe35443da429780aa1ee212ac70b0d523322102c5d90bb6074e6ae800a82ef1be4414862110921b2424f8a5882e70b2c102416d9646099a0b0c50905121ed40b040ff890e13ec390811901fd04de1a98266816b0f8c200403b817e0e8c01d409183a60242041d0230fa100ee41d85a7017e42ac336858101a61c8c01d84df016a05b404183ed132205cc12a807f0fc6185c0028feb04b218da041c72301a602d40b6803b09be20ec2d380bf215619b43a085810e0626441f683a7072a22040bb8297026e3fac04187e300fd0a5e26f85a70e821c0c391888b04aa01fc239835f1272056a12ac4df1a861dec5a940b5807620ec2d380bf215619b43a0858101a61c0c39180b50c5226441d38395110205dc2b28c5f0a5a01fc3908297060502d62d380bf215619b40b68177016a0a4468f80890c3e185a05ac1770b0220ec01d816d017e19b44c883a7072a13942d3888104aa19b40028ea30bd602d212ac35302f73b5466a8f8321c60c020bbc581107600ec05f81738b4e1c0c1d383951592139201dc1730fee19b405f85a7215618a44c8803b02f61d041d38581072a2204381813701060ca441d838301a601340bb417b8cda169c14d800504b209f47f5817b0d7d05ce3fb803b065202fc1d38581072a2204855866d132218a441d83830b4e1d04069804d0e060a2c12c8feb010605cc0bbc3b310fe1cac45382c702ee210c22c885882e721fc19485a70e06155c24b852302f61c24368872b02e6229c16380c51086129442c403b8fee02fc1d38581072a2204855866d132218a441d83830b4e1d04069804d0e0600ec038825901060ecc39588a710863e5c163868910b209543fa47f78b0202fc41988870cda26448558629107602fc1c180d3009a1fdc42f488b910e169c444c66d0e39221e1a98ed504ba1a9a42fc87f0cd21ee442648458aae0e9c7f5849702f61b4241dc0bf074619b43a087030c8220ce05f90ab01a614b44e947d9940627f43dc81288e5b187c17546a7874e0e54582465d96c20cf451942c78d12042419e865c82ef229c42182c702ee29348318a688d13282c4fd8177140519765168177144d18262b0805b01c22fd2302cc9b20c631622fec67b0b5635540338b5882ef22b43c388a7107605da2c0ca25061e034c507452d87da0fa40ae872d1c6d143e20689608977257c0b78b0c88c7154c30443ad81a6274a1ccc73f146d00ee1d7803b021d0dae52385fd14dd0b1e51c9063147905de74582ed07f21a046b840d38b021efc069416b8c3e05aa069c2c710f633cc069836b0de616a42d5817686d71814163c0d3072a0e9214bcf83000903de52c84e314cd034e67987bf01a503ae3b8830a81a71c8c1cc804980920b1c17280f7018a041c5408f7b010a03ac394861501a61cfc081ca470fb2296207bc2e50b2a03dc1b540eb9062289451b84e90e1e1cfc2ca829714b204a453b40d38002183408188331469013630690ab000101265498ed7058a0124163804d05ca031443380eb0452034a14bc4750759034e08380d3146e1cfc41882970786197431183ad09ca217a1d6c7710b190a5e418885f04e20eb2114c53b1f2e1dc430e8d6f0a2608a2069c0d30a4d09c65448a59148e0a5c533404d809214b476b4049858e0134168882d0d120b9439f80c504e2021437c8819108a143c1888463142a12ec0248a168a1f234c79688d489d323941888a2484e3199433386a6809b0b1c20386f91dae0b1437a824f04e201341688d2f0d120b947bd881f01ee229c06984e90e55013676b82c704e21bd4162824f05a23dec69786890a1e0132344c82d05f20d042ce404d89d20132138caf504e22baa163c2c71dad18162ec875f0b190b1e37982c7058a3fac2ec875f0986163226dc68b13760e1c6c284db0c09184e3a086888a3b037c1608707042219dc797851d0f6d133e26783f6826f096409b42a58e1a0a92292c6130a4921ee3148aaa90ef0b047f985b50f1d21d627d8d8e90e713446cd44e98982238c53284e914e9219e06d80eb00351ff64f68f2d13d513865e58bb709c22efa3c5ca35145228bc51687fd144d12de6ee80e705ca0b1c1b38363096e0dee01c837a888329f43c58a42884b11042128a7c90c724f449d8935033a24ca2cec31111890be62ce833f05f12186525812914d11096330842490bf1be440c8621108a1b24386870f09422dda42ec61f1cc1216e5cd83931b4516e612f8f590b7113e651a8a33146213e4513423b847642b4737482d94220c4446745af80021cac4568787114e1cfc37c881f02de16bc49f8ea71285))))) (q (q (q (ReplayFast.packedGroup 6 0x11d43e5800b0df22814096832d09be00bc32f87710532224414f402f90820ebc087802f02b90a6625d816f1f4a33b41c48157018a0a62196c4750f9604b43b884d50e5622b43c3829e825b11d43e5800b140a197c26a833d0c3a0a9c1ff86f9025a0cb41988dae825b002c502872b0ef211d43e586f9025a059a19ec3ff08ea002c391862f0df2283c18783e313ca28545098a1f143a082c6c685f686631cf45a2432d89be1dc42a885970ae61312193c3450bed059e453854b0cbe059c25d838902dd012639187bf00910c661c284b6831712240c542ff8752183a0bfc00f02fd049e0e8812685d71d2431c41738b6205ca165c74308990abe10c84be853b16cc36e429789161a12143c44f0b15065639e819484af0ea42c9411b859a046a12ac48709ad092e33088b48227044c1db41c98cb20722107c3ed07a9049e3d08126840b0cc4351869e837f06fc7b941ff859610a20f6c33d0f1502ce3b18287035e06cc0598aa683a7298c6c78a5482df25740b78b0a8307199421d4177995a067462a416b94b2067453b415f8cca108a0acc55d0aea12ba096c3af1082043c0178376822f183429380010f2a1a2c35e410d939605bc5e64109993227742f98bda82031c143a086711bad03e628682c681c31c14243872102320edc17b81ff01bb0f04440404d8ab21c1402640af8e0e1dbc1c389bb0cd6136c0868deb0f5a209c2dc85290c89020e52c8a77033a291a030cae5158e0674569405b93de18444f8404d84e6193c01dc76f021900867d5859680231b94379906d0605002e2c0803b0022002c2d2816b0c3e02bc4c8871f1cb2008402a826302e60e543818881053a3faa010c71f0c3e2ae4175400b8022002c1d1860900160e8c00886b1063a12642b0803b0b02034c026806106920d4c1ab83b31d2a1304010872b00b625fc45388ad0c6e1224368880f0f0e160c0af872507f2020c19384f8810721f4560405b8022002c1d1805b0c75018600580110746016c68485d880b71bc40708dba8017002c1d6402192aa015457a86f901061ee47f1400b8b0200443c2805b0076034c02680dd0cf6002c1a98061054e0d7414d810101f20e0c27283b315321cac45388ad10861e1c01040f98cf6176c2ec8d5d0dca026c2fe402187662bd4010862101f2418c6f68c6482031c0c28087210232350c05e82ae80c31604005835301ba19ec02d80110f0a00ec080828b07060904196812d0bd60ecc27280d3009a1cac43f8c97114e213432e887d10160184084400b8b0200443c2816109ca160406e867b00220d7c1028363001605841d9804d0e56229c45688430f0e013401d82a70b02004402d878510fe2bd41d987610eae034c3818383074e0e5444080210c4203e4252849f018a11fc00381ad221a09f40e58111022a21142fe8ca905fe1bda07cc8150d4a045a010c75102b200846f6865b06e6195c5f7400b8cf63b5466a82571f0605e4353800b03a6111206ec05b0b0200443c2803b01a6013406e87030a021c8408c8d43017a014415782b3117103761d984e500aa2bd44aa887f052e188202dc3b10b01004601d858101a61c8c07c801106a62bd402d85a5157205ac30f899107060e8c72c86551f2e02d40bb80dd03da01fa06ec581007603e402d816b07463e5c4c88655070600441a98af501a6169430f8e59016a05dc55c84e5023208241e48de12161016e06989d300b612641d1858100220d5c1a980f90076034c026850d01fe083c06e867b07662bd437c8955016a092c44888a70e5634bc40e885110f205940c18c7d09ce329a0c1c4f913ea05a60b48a8c82cb05940c140dd87460c642ec80ed01ba355202dc3ad0b02004402d80d300620ecc15380f900760d4c02683b109ca3e5c57a872b115a1e1c64b82550c410ec634a887b161208e437285a9074e05b604d801a80b7016c1d641018cf60ec4145405b8b0203e402d80d30062139205ec6f10dd602f202dc0d313a6160400883570f5a0d4c07c803b01a601340b6867b0516099c2d5810100b505b67cb835315ea255405a862100620eca080c581002203e47cb83530076034c0268383020219ec145852d02d9040657a8955079d00462c08011074605ac08084df0bae34240e9c1d30bb10406069810113a5092e57a86f91a5e092a080c011074605ac24c80f900761604069804d0a1a083c2eb83d1054e05ec1e98d2f02010f4e33d81d300b50f460eb9011123612a2008c0111a122642008c3ad0b0203e4008816109c905de02681768023034c00889d2855f17641f685d48023160401d801107a6169455c816b13220abc1e89011098e18dc34b43d38022160407c8f9708b2160407c803b01a601341af82a707a604043f582ae87a70d7c2808ed519aa3e0c3d5882300160c0415790e30c6e0acc1b18583217e1d8429840118b0203e47cb803b01a6013400885a502d6187c4c8871f1cb20e0c6e88655182e0f3e05a8176802303e42c084591f2e00ec069804d0df20d7c153801115ea05841d9872b114e22b43c38c97103e0956354840e82032bd437c8955016a092c310889104a9004676a8f830f56002c18081110022095c2bc40118c6e09847df801102020572125c955016a207a0b0c84f1e2608e207cc03b0b02034c12584df1ade0d4c1ab83cf074615647958f171e320f4c6c0816b0dce) (ReplayFast.packedGroup 6 0x1143878a37128e10ac39f83410c42197c3338a911a8e27d2022c6d909d21654000846b13022d9c22b8b8106821cfc0228d47174a197c69486190131011636c84e90b2a2e04000846b172e2ab403a8667025100d62d6804500b610541ef803504b2006c0bf858880eb1c3c512406b88c211bc66f8181011900ee161803a80b701ac1d08b9c808b105402280750de2081201dc25b1a7a13347928cde800316dc523816b022e1b640b5805b0c221854000860d0076126c2ca8101015e0d8202dc0010e7e149c3ca8a371d5226ea01dc16b0e521b640618d2f0c221854332802f040e1be401d8a550712191c403403b805e047c0008707040e1be401d8565047e06641538f5b1376016c3c8893e82d71b640ea80c302d506661618d9b1d5200f40e08529067103de653819d189d030e52380c308ea1e52061c6d903aa030c23a86d90352095452c870f0ee200bc0cc84df01ee251c30e858f068209ec1298a3684ab100430e41a98db2021406184750cca1c1c01782070352095433880eb02263b341c48a5884ab199401782071a4e137c39187d71cb629641c48ecd1b82044c317863f01ed06a63fc8311005e081c0d485950b3a141c46f41a98cca00bc1038085041a3b341c48a5282271cf453740c388ea1b643b8802f040e030c08981a904aa084410b898109d20d046998d6f0a2618745b3801704f60bcc161835506990956383867f05f203ac13c40c38db21c1c01780c3065e19c40758981068218745b3827b04a70b0c43940c3822600bc36c8207018607562ca84e881870754365873f0d9a2e0406186a116cd07563328ecd071228520e9cd9b1d520b0c26841a9841a2882089c54f125d033608980cc81ff1c14244833b0ec901de3a088771b0501262d6890a805f00bc0058a80805f01240178e3d03a901a684c8a02806f218c1a0878a805f291c034802f04aa01246798d2f006e03fc4e98253003e150400f816b0896299a034c1a9005e01246798d2f006e29dc03489fb13d2290c189820b11a20a246944069801600bc01b804919e634bc12a81a914ee274c00f8a0f00d2060c27384df128e05ac03b8a6680d3007c0ce85410306137c03489ed089627aa034c6f9105220fc40f8891103221b44018541033a082c2b590550f520e0c2cc86d305ba03140e982ed0d0201a443a84b1063e29843b18e9a80d31be44318a5306b2194c03441a99a8e012401b8255005e33cc697801f14ee06a44fd831303062344144c4ed09ce28e42258a3a835300bc01b804919e6007c6978a7704aa27d4507816b0ad6060c54684e70b5a26ec3458a6711323a8c0d44255801610946a388308093002c36c80491a8e1e5401786d909d2291c2ca816a8203120c2ca8a54806f00bc0058037020233cc6a3824f884a34bc53b89d3049e094e39f87f91dc228da127c01f0a82291c53380e102d5040601b800b0e461b643df80ff1a8e2a1c21283991d8204a4274859514b103fe0178a76806f00bc00587230df2040401b8a870c5e193c14c8d2f03aa060c53b84ed09ce03fc437881b056e363207fc24f04a6038608c872102c2044c12a4037820200bc00586f9053233cc00f8d2f006e20c40c184df14ee13b427380ff10de206c39c8a5901c2299a07fc24f04a61c8414f87f301fd094e4f6825314bd093e528825313d500de697801f05121c9c5a684e713fe00dc1a982f0806f007c127828909ce007c14484df006e27fc07fc3b7090e046414f83c105ee03fc1ab8f56853f1d040704037806e1f62144c0371de20a2214cc0490db10a260c18621049f093c0874101820201243bc40778e7a121c17b807705122b745cd811316050a261058ae684db17c4154424f8e0a1cf439f907d168a2c743358462845b199432f874a82df349c1058060821f2d3459c819d165900be087834f00162a04005802f19e6043c23a816f010a10943b88a6b197600c400f80f703cb1c4c0964183856e349a0b7cb5702cf00c43b88a6b003e060c0b3850f0e1a13142a586f90e56229c25d82a302dd059e018877114d6007c262816683ab33cc50741678df22f640b38b62825b188469386cb05b620f2087c02f020333cc4e940378cce199454b402f801611d43ca84e9005e165436c402f89d200bc005803702021c1c76b8d6f0a261bd437786e90de608dc81883db07e6181a080c26d02020c3c2038a13142e168c50a410193fa27ec580819909c627fa01bc02f0db23b5c3df8d6f079213741ad402f88ea1dc400586f9005e3b5c17287bf0dea0b14062824f006e18746b7851304520a9c2ee857703aa07445758ceb00b210943548daf1122224c42188a9102209c4527877709c60d045de4059884a110201bced70dea1efc162824f0de63b0402482e50e0e11d4005877109060b4417d80fb105a197c01b808500b22d642d787631172137c17940598ce20c2c758864b08a608b2017c4750ee2002c37c87790f9600bc84b80590512043c507830f143e24bc51081e509461a0c1a28f9c80b300bc00586f907fe283c1878a151426287c50e892f03ca0c9a017c47500161c8c317802f02024284507830f1606284c50e892f04160164717410f8a1213d45cd83e7105500be23a800b0df20ffc017830f084a28545098a1f143a24bc1c4859b068a035476e86cd018500be19e87790c3a0ab43b8836307fe)) (q (ReplayFast.packedGroup 6 0xe741d5901903e6052a034c5b71a8e093c03484e714cd085e3ef8d291c8e2d6a0f6c79f0e3e01d438b8095110208d418383031a7e2c9a0a5c22b029612c20f2cd67076e116c27d909d109e053c6a140eb8e821a1a059c55d0c3a35bc07580b31aee0a0c79481ae81870b042ae80df018626720ddc7e7011902ee05d81a38ee20d8c0cac3571d2904ee39082c11dae16f444a830681ef13dc42d848705823b5c01e87070bfe06ec1e08d8709a5025e08c8075012e220457e40bb9a8e16dc391862f017604ec07b8efd19e6085c108819505821c1c1e4816303ca0fbc06f81a309a6361c0dd41e599e6084410b8efd02c60b042de83ef1f61069e269824d1fb106561e4871f09ee121c150885b1b0e136209dc13b19e603da09dc0bb0b6e1c8c317871f01ee0b0477e813b00fe14640ca80df133a053c3de851d003e020a0cac2c10e0e1c7c2de83fd110602dc2f6814f0f7a1bda09dc0f71dfa08441608723017616dc317871f01c6267409d85ed032a0fbc3624195842e084477e871f05821ec407187070f1e0e4c74883810c26262a07bc9d3017716dc391862f01ee0f2428081191c16124c248807b064202ec11a81950b1200bc1a9804f0035065604b801a81ef03dc1f783f302b6040e08a8588806b1c7c13c842b09ca007c2db825d032a00d42928af502060b5c4ed4195832a139432f85c10b8a1cac45388430c090656575842b09ca1bec0ca81038e26188207bc0f7005e069c0e485b701ee00bc78387230c5e069c00f84e5084a063c095871f04d23b541a982c91dc209dc535835f060a2b843b083b9036603141dd814d03ca21fc08782d7020507967168ff71c0107262db802f1e0e21fc00f84e5084a072408782d703c9072627281ec834f14340d340f78b6e1c8c31781c901ee08b677e80db0b2a3c1c103871f003e16dc45083910796061c11681090533197c20d41099346039c69386fb17821c34367872b0212229a073c7e50716159c073422d88260a7413f827b09de341207bc1c90cfa04ac2db87230c5e1c7c13490af00ea08b42728289031e158c03683ef07e63b3c04c81af01ee1ef4191822508e614bc1f2843c8513081c38f801f04ba09e6085858884bb10ac27285b704ba14940e0425d89ca00d412e865f0b8a1cac453885302c909764d184e50df6349c0cac409178232ec59c896f032a2d12116c0750c5e11ec1f8823503a71eac2c441c983a6072427282051daa0d4c770808b06bd08167838207003e07b62db842510fe043c0f68d26809f019c072804f096a054a02dc05b1a4d07262db84250b6e1c8c317820703a608fc10b82110e0e1c7c1608efd01b60afc2918179030e08147cb801f006f00dc693405b8392016a102c7070e3e0b0477e80db057e148c7cb801f0df608b43f2838b0682083440e87a901ce203436987410ce2184c2b682051a2209042f783250692208a11fcf97040e007c2db842509ca349c087834510c5074e28681d3034f071c6df83ed034e06c20e9c5b70b2a1c8c31780ff02f2109403a90af0a1a081c38f801f1a5e061c11f875f0ec619c40ea84b107063b340bf81d2830f3354085818681ff1d0c07f423f8b2a34bc2db87230c5e109403a8705040e007c11f81c10e8216b412d820505ee242a12dc71f0b2a42bc03a82530a1a07d412d822484a716b43a0870507e20c8c0fa8204847f16dc391862f0b2a34bc03a850d0e0a081c38f801f04a61d5c3b087170f3e089444086f703ea08fa129c5b70e4618bc2ca8075215e0754286825304b7013c0ae42538b6e1c8c31785951a5e01d4857850d040e1c7c00f822511020afc0fa87b3047f08140bfca8d041a05fc20442059d56194434889b683ab1c7c07683f1057e08d43d5836716fa0f1c229860a83a71b040e4c6cf0e1a2f020e0cd2708121b040e4840d137106f62af829d072e104c13f843c825b0ecc39588a710d604b416b8e97008906b6421865f0e9e1d1c3a881ad0b3606f42e082db094906f6421880110d61bec2e3876d05aa127444d41ad98f6275c3ee8c4c8353007c39588a710d63a5c5c286cf12ce0d045b08ee1162905fe2738bc082f32b847708aea815f158c057417788be192a057c09902ee02ba003c31b1429000627481790db200042db8835000e05fa0bcc6d90b6e00040bc84e8833f1edc20982e2833b15f431786431d0903ae3b887070ade03aa073c6b9106d001e36c800101ce0e1418c80070ec20a0c1af85bb06b5066684b868c8303155c36a869a82ff039c18c8cf70ec2051a0b4ca8902d228da0bcc0e7106a02647678cf682df20646ab87a880c30184087834302dd05de0bc80d9035905ae2b19065035e0364553411787860de2080cb510f1903de68b8cf081871b8c6a740afa0ea02b412e801a813303940cf403f88de1aca001c5b50b66000c5828099007e419204cc5b50b661bcc33785630666000c324843c80eb0064238406b915e219445687870379016e0bb8c1a808b03dc60a40018002185402d8a9080773a84811400180021b64274846b0b2a073436c84e90b2a000423580450f7e366c103803d018a036c035870f14b2251c21582eb0e561b3c4538a8d0d8617e401d89f480d71b640228d9b018a1efc10384e90b2a000423585b7172e2e040358b9103a611743558ba280b711b400040458db213a42ca800108d6) (q (ReplayFast.packedGroup 6 0xc26f80290086139408c8157018a350c0f087210df601143dc805100a62bac3aa880900b22d342768b3880b30adc1008a3680a7091424781ba808703a402f82c68007010c014801f008a018402487b906a6335402a817500060d7c3c680ae8093060c5074045959e29da021c02910ae03e201fcb4d167e2c7439f85408077220c058899c806f2e3c77d87d30e42007c066802f0f06079201ac66b0c9900a60d18029006a33cc1088efd007a0b0438380bb003e1c8c0228037007600fc300856300da0e442378d0500a60dfc2088ed90db60fdc3888518807f00a401a8045006e33cc1088efd01f600fc03a80a6807f00d401b8029058216f405d8045007633cc103801f00921c7c03a83048077351c67982111dfa00f4770803b0c020e440cf403b8e4633cc1038efd007a1c1c00f85b707fa03ec11880b7008604ec03f85190afa0674742803b010100de022867d005202ec01a8cf30422081c77e803d05821c1c00f8d210bfe038c01b8b8f007e0122022c01f010600a405d8d47006a33cc10882071dfa00f41608707003e34842ff80e31d2203dc1c9803f009219c4022403f8e3e1e8c01f899c80930ecc26086cf1519011600f87411dc217e430987a30316045c38483810146137c39588a7115e2194429886b0df634bc0af810d1a4e3a5c5e08c93062a2762021c741009100de10881bd0bfd00d60148cf3040e3bf405d80ef1a8e00dc01a867d0ce20a0476a8058806f1e6c6954035805202ec6a38efd01b603bc7838cf30422081c01e801f008600d413d8ed5008a0164116874d112a1eac01b40599e0e007c2db8229212e039c02d40458e8217e421b856d0ca100d66638589006900de2db8299006d00d6663801f017600a477e8cf30422010c6a380ef1e0e081c01e85b7006a425c1b38761006e125c368807306a60d7a01bc01f02aa3354084403580523c1c77e80ef0452007c05d8cf30422010c37e8d4701b6081c01e82c10e0e16dc3a08ee10bf20d9c3b08035008a1c7c1ba84df02be00da022cee11dfa03bc7838cf3040e007c27283b30e56229c429804500760592021c0db007a0b043838d2b011e058c281803f829e1b6a01ac4970d36106435a806519ae0cdc3e1402993a600a401a846b00b100d601a871f005202ec6a3877106c60d5c30e82ad14d6007c103828505060d3c5be845508d600fc0b38cbb010a08345464035805200d402180598f0a00ba01fc55d0ee200fa021c46b005100d6014877106c60d5c30e82ad14d6351c1428283069e11ac01a855d007f40ac55d86df02b100d601885b7084a021413840298176010c3cd803f006a010c02c84e500c602ec0c7871f025609a400f80670cfa158c147806d01323b3c014814d00ea01a418283c3072216fc1649043081501d61ab8588805339ac6e98e711b9e38cc62f8029165e3a02033c2ad0b6e02ec02c871f1a8e07243a282c906a63b540858a6b060a0ee4046875d0ec206cc1e382b5029a133a031c043006a00fc02c8d4706be17ec1a981c880b3071c033805904fa05cc03140598a1a08aa01fc04301761e6c2db8043006a016405d8d4709ca01d413d8ed500f602641128439046a04043d5803e80f716dc02c8d47040901d62db8043006a01642728d4706ce0d7c3b08353028e08940fa8fed0409016638281c701d206c4033828304fe2ecc4e68cc71daa2c9419d4035808602ec3cd80431a8e016403a8035005d01d602c80431a8e0a2411f40698e3e22041818305046a3d1202cc0430176351c2868059005e11ec14b83f1087205cc12c81c480b3010c38f80ff0a1a02ec6a3801f0b6e081c8578075030e01a42128d2f00b20ab414281ed0ec207541b1815719da11540bf81c080d314342af83ab03da07d4792405980ea42bc28680ff0e3e351c02c805106ce056c0ae875f1b2603b41298f270861016638f80ff215e061c28681ed06ca1d8c6f481f504b6099a021c5b70086140404b8d4302c20d5c02c8fbf078a11444c24059823214046a1816106ae01443908367011a1d7c14587e71f060c82021c0431a8e01a403d810f00b20a3c7c181d280b316dc43f8058821f043c153801f0766010c0a5410f808613946a3801f0b6e0d7c2fd835310fe1094096810e80f7010c2728d47003e10ac1d9872b114e210c03d82a701c2007c1d9814b89ca1cac45687870cbe1aa203dc069198e01ea070cc591286282c3ee8a6280f716240174069808613946a3801f0b6e081c857807507661cac36788a710d601a403d828504f63b54027801b03f200142928e97150501ee2db83b31a8e081c00f83670ebe1d840a3822503f207d40028fed033101a600f83b30086139439588a710d6351c1038069150a3a5c1d98c59035a2d8a034c01f0076085a021c01f01c202ec034814b008600bc0e38dbf01d2090c184910d036209f424681150319010e156850d0e0a19f423d855f1e220e7414b86ed2032317c021807a82971434115802f0cfa157c1ce83ab052e0a2c80c81fb029501a605d8d470b6e081c03a83b303e61094034827b05063b540e38d2f049e102465d81a909ce143a034c0bb0b6e01d40f9850d1a8e331c115824f00d2103c1a98ed519aa075c0fa826c80d302ec2db807503e6351c286822b049e34bc21283b3040e007c034803b1c8e06a2115c35f06a60ca20f9c50d0abe) (ReplayFast.packedGroup 6 0x19ec11c87ab02560b9c1d38feb022230141908005026e14b48868e5921ea09ec13f83670ec21b440bc857d0c2e10fc038804d003e09d44238a45151e198404c4071885618f428f80810c86139465d8373148d01367328e351cda39d472f8e7d01260a540df40058cf603e421581470472026c3848111180a0e9c1c18353000a01c457a8207221a031402682a70172027c00f814a817310ac4cd84e50052138401b8b650171052e215809f0e56229c42184a514b1027e57a899b006e09445b281b4809b044460280050a6e027c0264147964614b408741458d4a334a09dc2390602044400d8feb043604ca03ac075027504fe349857d04a218f4493413b803a03dc1cf810f025a04cc10d801b0222225418040498c7a0122099c10f0cf60aea02fc07f0a3215f44e9805e823b1c84440811d0035043611c806082130d8c1b3835716f903fe00e80ff01ee19ec381810907463c64087810d055215ec3b085a906c624e40ad83f31675049e09f863d0a3e020465d87bb026629da087c67b0b56084c2ec410d8de20cac74841098a1a03fe03480ed93a62a4a030c72100c1038639e8590803b007423a8254816b06843104099941a25143018a56803b007408680f713a6140407681dd00150076096801d00062a04093810e803b29dc00e853d01ee04b4022810d17c603fa00ec10d003a139407b812d003e02d4334841f07661cac4538843073e107c32a83e113ea02fc331809901c102d6086801d084e283c272801f14ce2964386854102120bac08980d504ee251a00ec10d01ee04b400f8be3003a0c7404e8aeb0cd202d4099c54114cd04b64e9810c81db0e7c20f86790e061c8408c8501017a07742ec401d8a1a0c741d18679090a11ec2af8a710e2e3fec00e80ed1731049e23c82031572186c5388feb011a08d43d54121813a032a087c6730c520c5c3d587ac813329c404c8fff0bea3b9411340ed8a1a11ec2af84a9075603b4411832103ea17d42378b70821b019c54940c79332031c23b842c8197334447b80cb1995042e2d3800482130e6431040fd8e56229c4298c7713aa2f4c6188c908197167c202405f819603f402f4101a13e3502066c411019903fe4bf813f1402215c18988d681f318ac77f40e981d2316207bc003150103ce63a86d718e503c64fa8169152103a640a82ed17d9039e4ea8bd3194a32444908c7703b607f2059cefd19e6025c05940e38e0e0b0437b80a905a63bf2066c4950aaa3ba4298403b8e3e00ea061cd471af902ee3ce8223097a10e444184790d1d02de3b7866b118637ac7584059815201640e7407b9dfa05c438f80df1a4233cc16087070a3201fc4ce807b029e0b8c3de8374815f19c420c81770301029e5ef834113c1029640b8cc68147132477082bc813b0d4c0bd871f0f31025e16483711daa0d4c38f8f830669000e0338003152502460488efc812b2a64036816a81230b0438d876b209613fc3128076811f1f1c090864e810722544ce407b858233cc77e80f101be12f44ce4079832601de11c8d45133901a62858f0480cf3c141f7904a80c719d425a4061859a2d3a02fc63d1c910136146829103ea04da024c6930e3100fe337811708260e02010caa90122008201bc4cb16360d144c7402996962cf459b40218aa6008200ec01d0bbd008624486d0800700a42db8003007e008432a866709720b046798d7d006e15fc235804c806f3bf43b882ab09fa030a010c03f0ee2000c014801f0df616dc01b8707058233cc0548ee7040e047c84482231afa3b540fc802109be0aac2bf804900be26743738dcd1e220e0c2e5886d020e0daa02fccf30152088c0fc8d7d0fae0b04390848700ee3fcc201807880930d2c0244021805216dc01b80a919e6422476a8d7d023e0b04383803f0006016c010857f0c3a0aac6b7855d09fa0d5c4ce902b0dc602741bd40218b6e00a4001803f006e33cc054822303f235f408f87711dce0b042ac85050f7a3fcc010405b99e602a411181f91afa047c3b88ee705821c1c00f87230e8615441a5836f0dce1c7c02485050afe18746b781330aea0ac4093862f00a7174447240498aa21dc4010c021032a0c0201fc02900b600dc67985b7005202a411181f921123b543eb8207000600fc1608707003e1fbc26080f3171e2b247f981071a5e2bac3ad8f0b1d9900fe01b8cf30b6e00a405490891daa081c014801f007e348453b8a59146e27d419f85451a4d00fe0838a77128e1524693403793a6000e01485b7000633cc6be87ab006e017c30e4037805216dc0018cf31afa023c05490890fae02540fc8efd018a165401f80370cb2199c7bd8571110a2b7457c8ad307d60fe4674403f800600a42db8cf3015242243eb8095006e3dec16581210f8d00de0018f07005216dc6798d7d0152422476a808f040e165400f84e5020e10ac6934003805216dc0018037044211ac01740378052016c01b81cd000600dc2158048806f00a402d85b7005200dc0018221005e019c26f83ab002a018c09f806109be007c3ea847b1e2203143738187007e2bac105805280cf000c031813f009300a400f87d50091018e2db80290006088423b802e80c309bc57240038f0a000a02fc0a5011a11a415940038052000c02dc66713e9016608c81450a5608d419040538df605ba021c75310c214f429f8a4c8007)))) (q (q (ReplayFast.packedGroup 6 0x8c00c8025002608540628021006600443368261010a3b5412a8036802300cc002801d00560ecc00f8023003200940098215018a008401380db04523fac0088255005e00de4238036805f0b04017403792aa041c39588ad0f0e188417580e8804f0ecc00f82150042048c014871d15ea02141178026806700ac00f8023003200140128013043a085401080ef0f8a0e8c01480330cda0042019c3b315ea130469780268063045c4024011842a00842d3801100521c72017c3530ef9004610e80db1aaa174c10a80210022201404e871c80570074549402985820d4c11c83348047006400280250026087410a80c5003a008401480230056036c23588670292007c05280cd013a04bc2728aeb13460ecc37c872b114e22a442186e115a20bba015c679043a085401082c100f2048c36386e304660ecc00f863319aa01fc38e8af50856009a011c029002600640028025043a085400e80210056036c23588670292008c05280cd0afa18f404e812f03721a4c57b82511bb20482015c21d058201e409186c70dc608cc33c8215004218cc66a851900fe008c053871d0d262bdc1288dd5019500a60098019000a009410e821501de0bfc1f78256804f1cac45486f9020e0f8440c402599e60012010c21919e50076009800500321c6c14382c101f201e200ccefd0009004e0d18005002616545fc8efd018a000c00c8d47150e330c41c80d70e56229c4218ca518ee1cdc624401980062fe40638efd01b616540628cf3040e02a41118d7d21121eac76a804b003211e4661801f1072035c39587fb114e195442187c102a209cc79681ef0596317200cc04b150e330c41c80d70ff620bc04780fc8027068c0028efd018a33cc16080030026084404880770e1200646a3842d00fe2a1c63b8c491802330a00dc0330e550066001800519e63bf40098097042202440628019198613ac07340198582009477e8cf3042201dc373809701ea008420b82390602021c0238c2c802733cc10380a90582000c111857f023e1f5c84481f900d2020c76a86e70dc61c2402586af0032266400980b704e6330c00f80330c41004e4cc864f00250066357855f1e2218c426f8a8715da32944ea8cc119861524331846680272a1c661803301690016002801d0ee2119408440118c3e35fc3148117200a35c2002c01d01ee001409680130f360042009c005025a0464390801d01ee19ec381861f0a0202f400c810f0bb225a410d8012803314041f68d4280232c8c33d800b0bb6174c10d8008801704347f54005803a03dc33d8005025a002c2d28fcd0c3e0044412400b800a04b407b801d00162c8c11c80191fd6004606c844280170fcc3068067003a001409680f7063a19ec381801106ae0d4c027801b06ba0a6c013809507de1f8c0ae815b1aaa0314005828315762a4c3ad83b309ca1cac49c88a708fe00aa00dc005025a00740088353009e18340338d4701ee0c7438183670eae1d841f787e302ba056c6aa80c505fa0bd449c847f0052084c2e7801b0a460df404a8aa70f6e1c5423e84531ae2211c2be804907661cac453802b9086128452c40298bf6002e0058a9280230074002812d01ee0d8c1af876100521f8c0ae815b01ca04540088b7d0056084c2e7827b0506225400d8ed5035e208c1df8381082e072a015c0f7003a0f9409940298cf60fa40998d5d05060c040a681b2804f19f403685631575006633d85d30b520132002c01d1a8e001407f8031000a03dc16f80ec8027037426940098e061bc437585a90239001600e80f70cf6001400482131321002607f80f7000a09ac2d2871f003a19ec381861f13223f340ff8825041e086c291857d00be004c3e486db0012007c31e40138222054a002c0ff003a03dc33d8703025a03e40028019002e004c1ca85a9088e1fc42e985d900560204082802704f609fc1af8f6106a60bf417a89390a4611fc0bc80711526139401b4027825a03fc0028447003a03dc33d83950b52174c0408019005608e43d585d9002e004c3f8836901f21c0c1348ed5030a00bc17e82f50216148c57a857d0aca049c0148c5f0506358c68c81971af234d40db809303be009a014caf5024e04144cd80030a6e0a34028819102ba24e426f847f005200de1528a6680532bd401b802919a6092c53b402f825a007407b867b000a006401582390f56005c76a8185072a16a42ec801310460d8c1af87610e6a2df436883bf13160e02015c01d01ee19ec00283950b52174c07f8447025a040c04040298afa1a4c128863d1d0639347338e7b1cee00ac05581eb03e1001607f812d01ee03e4215801d00ea051c11c813b0f560d241a98005009a18340178241026e02fc10d827b00360d9c088809b0ec20c843848081018a43d4368802909ca1cac4538a6705262962014c0bf040e028c01b80650052138445f87ff0401019631e899b1966334c1258c1e809b19ec2e985db0dca086c0b6402f81ee007433d812d00ea03fc07c842b028e04ec085800506a608e44cd804d005e086c00d8111180a174c03280c501031aec0a9406589ca0ecc39588ad0f0e229c42180e91e5a299a026caf501f200dc1288b65103e224402682a7028901363d580f90cf60b9c145853706ce086c044806500a21d8400d841d0222062409f4005803a03dc096807501fe03e40a3813b06a6) (ReplayFast.packedGroup 6 0x7406982150b423b040088eaf043a001c4728595001e00546998feb0fe22a4401f80310cd2044c4fa8a4714b204a427683470065001e0008a7708d611d400180110ee2163400e8475002219a4001879301a6085410e87c5010a1c8c6cd80c5006e001c472802500460c44278860d065e1f8201bc2c31a66172474a4011803a0044000402f8f02379a014c02901d500ae2aa8a6e805300a43808a9280531c1c00e40218c4e3afc6e580050ece189c34e83510b0a08f400d801f0bc2049401c801707ae0e9447285d1005e00a4010802b006e076c2f18a5e8037006c4724021804224da00fc76b0bc2006477340158c5219cc007803911d5003e00780148033145c002400d8a2200163b58eb70c5a010c00f876b0e661b8c75b8da71522011c0f4862b040e001400c82ab00820ef40068a81010a3594438884914ce23947cf8a588033011c0f480050422081c3b58eb70c562a44021801f1b4e3c145408a2514ce29dc6b2886910e2212c42480190b2a216c472877314dd00167828a25000a179200cca6714ee1cdc52c40058092011c3b587330dd20b840f4803d1d6e18ac84482070fb62a4402186e50e0218dc34c804b000a15fc5408d6510d221e412380ad03c603c2002cf050ed6011c0f487330dd20b840268049009601143ed8da71d6e18ac31b8699102e160c5c1803d2112081c11d860d0dca1b8c37387011bba08dc1998c1d0a2a01cc7bc8005015a14e400c820d1681013631b88170f4e0144046404b8ed618dc39980490dce3c441234049808e1dac39986e91d6e18ac15580411b6a15fa01fc391007d011e5078f05144a0c3402088e480871f6c54440418ed63adc6d38f0507e6170a00fc76b003e369c533401f803e2964020876b0e661ba406282e10dce0ae425586b71b4612b429d8383022629dc507801b148e29bc37f82d901a23914548866101c23fe421781d90335010600f876b0e66031437389470192296200fce450082033c06a80c511ca007c4a340418ed61ccc37480c505c2283a00fc76b0e661ba46d38f051f8208dc1b38157003e028478681d1001e06ac159855b1ed241fa00fc76b1e0a007c1b1403b9eb63aa4045400180060002015ca910043189c3b382870a2e008401d85e10072086410a821d0e62130c00b86010dca0b8482880c50706239452389f514b200ac4a3403b941e00a428b830d11c9001e0018006807308740a44037827204d2017cebf005d00ce395854700d500be0128a76805b000c167400180022a02015c48103b60692014c0031449009601380250ed224a2013c00309d1009600184e90ed200940018ba6804b1da41888a928047008c18889448047000c49740218c4e3f5c3728232803f3fc40ab4015802e0054699401d80061b6200dc003141e0c3451240138a3615f2008c21901a5002e0018000801311b40fa825f0026002c008800880331cec63b40138022422401c803d1a1d00463818673002221547ac40118c5207d4005838d00820e546d687ad0386087a005c05504c900267548220800b10cc21a4003800a1c1c16080030012002c1708cf3007a016407b82150e861d641e4806f04123f340d38feb1fb213f4080400b8012000c00280f70b4a079c67940098006001402c8005000603dc0048cf3042a0b0439080210e8a1d0413186eb0eae12cc17388951dce002c03083030eea1e5c1c78ead005a0da41e087af08920ed47c6813c8013001407b800319e602a410a800903cd000e008871f000a0b0467980a91dfa000c06d80130c46351c0a480ba802700140088efd0006036c67980f7042a187c7f58ead071a0f0c0e284c68007001477e80a919e60044160803b0006030c0a4847904061cbc08d4003802200141608efd007608d400980df0cee0f0c001861f1fd6131c1c681c48007004438f800505823bf401d82350e0e02a400981710a462d1c690801919e6053c06280031afa02cc28c807b01821ef430686f708fe330c52784a1109222bc0d0801a8027004400282c11dfa00ec11a8cf3029e1c7c07b885d0246038c3f687a48023008c009801f000a00447838cf305823bf406f80830e361c2437180c5007a3484001876f02921f340128a4f00323a5402e801c804b158c3184023800a00447838cf305823bf406f80830026007c38d87090dca1b8c37380c5007a3484383801900460e94010821500520094444802b10fe255457a872b115a1e1c4538843004e1882015c01f0ee218743208ee70f9a0dec03185cd00a5009e27c833f0ff9009606f8feb0e56229c42180c507f618d401f87cf15ea0f641c083f9102607bc56c80430dc1008e009800500223c1c67982c11dfa037c0418709003e348438d80190e56229c42186e5018a00f40018a4f0c5e008c17182110166146401280af0d263a2402b8f2d01e5009606086e08047000c002801300223c1c6908a4f19e60b0477e80df01061c6c00c801f0e120314011801d09e6016c02e4023800a00446798efd007a422476a80c500263c1c16080df01061c2400f8d210e3600640018a4f0c5e1b942f4801d0a8a11ac28c8adf049239e200ec72b114e210c7968a5c8033137c155807e802700140088f071dfa33cc16080df01061c6c54940118056007c00c8005004a004c10e80110ede18a40a480db01623b9c0294011800a007401583b3003e)) (q (ReplayFast.packedGroup 4 0x3e0008b471511002600082c3000a142c00c8d9b0f7e00f400486c7067203ec3b58ee711ca2d1c77c85e5203a00ec04488210c560f340a18a888013000400c876b0f7e3b9c4728ef9001a00240078013004900266cd80df05861efc006833903ee007400087bf00761792003c001000a142c00c800d004232d431684791a8e1ba437285e10afe00240038355006a0152003c0010c5a17846a38007196a1ba4002850b003200842bf8fa506da3be40068521003e1b9c47281251fa20044012c02300f900760008feb0c560072006c00d0001008e533856914ed00761c682af00a9005e2998a6e802b14d453740118a7229ba007c17d14dd002e24a8a6e800300045494007802e00e43eb40018002001c008825514ed00060008007003a005423a802c800f002c2a485870046007400080d3042a000c0038407002227d40138a67068e1654007801514b23fac54884810a861dfc3c486a10731002e00e800101a6085410e8003000e101c00887230016005c1ca854300722a444fa8027128e198c2ca838514b20e641cd8a368047001c00e84c10b2a1392005c6011a66008c472400780162a04003801d0006034c10e82150b4200945468a89004e165400780151a6629647f58d5515220f0455284ed0a990096012812b004d00962d3866d0006) (q (ReplayFast.packedGroup 3 0x3be40928b47047a001c0048fa50d3200441fa83dd00162a240068131028237c46fc85e71bdd003601781391c7238fc2f38e3a801700043b58b47047a3be400c8125000e00247e880c5001a007401186ad0a423e942c6800f002e0054174802900161072007c0011df2003400e8023005600040088007152218ac009800e8023000477c800d003a008c0038b47047a006409280091f4a1a6429088e51fae007c373800f1fa200446bf8142803b000477c8b47047a0064092800700121484472801d003e01f200ec001000e2d1c11e8ef900320494004852111ca00141fa807c80270004002850b09be2a0452384a714b1) (ReplayFast.packedGroup 0 0x2000c00c801a8007000c000876b06c60004002801911ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32958 : (runProg 6 (evenMask 217) (s32958,get4 s32958 0) p32958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h87 h94 h96 h100 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have good : Claims4 f s32958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5080 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5734,Z1879,Z1879⟩,⟨Z2660,Z6802,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z5812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z7792,Z2825,Z2825⟩⟩,⟨⟨Z491,Z4861,Z491,Z491⟩,⟨(R Z1388 u92 92),Z5318,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2277 100),Z6032,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z641,(R (R Z4965 u63 63) u127 127),Z641,Z641⟩,⟨Z1706,(R (R Z5472 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2451 u127 127),Z6360,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R (R Z5098 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1922 u69 69),Z5754,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2697,Z6895,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z366 71),Z3840,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5207 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z5839,Z2159,Z2159⟩,Z2885⟩,⟨⟨(R Z540 u67 67),(R (R Z4893 u63 63) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1461,Z5365,Z1461,Z1461⟩,⟨Z2313,(R Z6112 u80 80),Z2313,Z2313⟩,(R u121 Z3060 121)⟩,⟨⟨Z676,Z5012,Z676,Z676⟩,⟨(R u100 Z1751 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2524 57),Z6452,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5144 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,(R Z7078 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5264,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R (R Z5861 u63 63) u127 127),Z2212,Z2212⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z560 28),(R (R Z4917 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1510 62),Z5391,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),Z6188,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z5035 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1793 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2579,Z6623,Z2579,Z2579⟩,Z3445⟩⟩,⟨⟨⟨Z287,Z3759,Z287,Z287⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5161 u20 20) u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5793,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u62 Z2786 62),Z7291,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z473,(R (R Z4765 u20 20) u84 84),Z473,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),Z5294,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,(R u121 Z2953 121)⟩,⟨⟨Z605,Z4943,Z605,Z605⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5414 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),Z6272,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3202 126)⟩,⟨⟨Z780,(R (R Z5056 u63 63) u127 127),Z780,Z780⟩,⟨(R u100 Z1854 100),Z5709,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2620,Z6731,Z2620,Z2620⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R (R Z5084 u20 20) u84 84),Z869,Z869⟩,⟨(R Z1894 u5 5),Z5739,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2664,Z6878,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z3822,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u63 63),Z7851,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z514 u3 3),Z4869,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1392 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z6047,Z2281,Z2281⟩,Z3018⟩,⟨⟨(R Z649 u69 69),Z4974,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨Z2458,Z6387,Z2458,Z2458⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R (R Z5105 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1945 u40 40),Z5759,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u100 Z2704 100),Z6900,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5216,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2183,Z5847,Z2183,Z2183⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨(R Z545 u67 67),(R (R Z4903 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1471,Z5370,Z1471,Z1471⟩,⟨Z2330,Z6134,Z2330,Z2330⟩,(R u28 Z3091 28)⟩,⟨⟨Z685,Z5016,Z685,Z685⟩,⟨Z1755,Z5538,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6480,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3713,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1032,(R (R Z5148 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,Z7167,Z2764,Z2764⟩⟩,⟨⟨Z450,Z4749,Z450,Z450⟩,⟨(R u121 Z1274 121),Z5268,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,(R (R Z5867 u63 63) u127 127),Z2228,Z2228⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z566 28),Z4921,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1553,Z5399,Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z6212,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1799 100),Z5568,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2585,Z6652,Z2585,Z2585⟩,Z3456⟩⟩,⟨⟨⟨Z291,Z3775,Z291,Z291⟩,⟨Z1076,(R (R Z5165 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z2064 104),Z5798,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u62 Z2792 62),(R Z7483 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z479,Z4773,Z479,Z479⟩,⟨(R u28 Z1344 28),Z5300,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2249,Z5984,Z2249,Z2249⟩,(R u121 Z2957 121)⟩,⟨⟨Z618,Z4948,Z618,Z618⟩,⟨Z1659,Z5454,Z1659,Z1659⟩,⟨Z2402,(R Z6300 u80 80),Z2402,Z2402⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z817 1),(R (R Z5062 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1858 100),Z5714,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2633,Z6744,Z2633,Z2633⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R Z5088 u20 20) u84 84),Z895,Z895⟩,⟨Z1902,Z5743,Z1902,Z1902⟩,⟨Z2668,(R Z6886 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2863⟩,⟨⟨Z522,(R (R Z4875 u63 63) u127 127),Z522,Z522⟩,⟨(R u28 Z1404 28),Z5333,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),Z6068,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z653,(R (R Z4978 u63 63) u127 127),Z653,Z653⟩,⟨(R u100 Z1739 100),(R (R Z5487 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6404,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z5110 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u104 Z1951 104),Z5764,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2719,Z7031,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),Z5229,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2188,(R (R Z5851 u63 63) u127 127),Z2188,Z2188⟩,(R u104 Z2916 104)⟩,⟨⟨(R u28 Z549 28),(R (R Z4907 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,(R Z3119 u92 92)⟩,⟨⟨(R Z703 u94 94),(R (R Z5020 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3733,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1046 u5 5),(R (R Z5152 u20 20) u84 84),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5783,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2770,(R Z7195 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z457,(R (R Z4757 u20 20) u84 84),Z457,Z457⟩,⟨(R u121 Z1280 121),Z5274,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R (R Z5871 u63 63) u127 127),Z2235,Z2235⟩,(R u57 Z2945 57)⟩,⟨⟨Z587,Z4931,Z587,Z587⟩,⟨(R Z1579 u63 63),Z5404,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2377 126),Z6232,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z748 71),Z5044,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1846 100),Z5575,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2605,Z6695,Z2605,Z2605⟩,Z3471⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3782,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1087,(R (R Z5174 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u104 Z2071 104),Z5802,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z2807 126),Z7562,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z483,(R (R Z4798 u63 63) u127 127),Z483,Z483⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨Z2258,Z6014,Z2258,Z2258⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z625 u5 5),Z4952,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u65 Z1689 65),Z5459,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u63 63),(R Z6320 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z833,(R (R Z5068 u20 20) u84 84),Z833,Z833⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5722,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2649,Z6757,Z2649,Z2649⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R (R Z5094 u20 20) u84 84),Z908,Z908⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨(R (R Z2691 u20 20) u36 36),Z6890,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R (R Z5834 u63 63) u127 127),Z2131,Z2131⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨Z529,Z4885,Z529,Z529⟩,⟨Z1447,Z5337,Z1447,Z1447⟩,⟨Z2291,Z6092,Z2291,Z2291⟩,(R u121 Z3047 121)⟩,⟨⟨Z658,Z5006,Z658,Z658⟩,⟨Z1744,Z5495,Z1744,Z1744⟩,⟨Z2507,Z6424,Z2507,Z2507⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5138 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨Z2735,Z7040,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5857,Z2198,Z2198⟩,(R u104 Z2923 104)⟩,⟨⟨(R u28 Z554 28),(R (R Z4913 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1498 u94 94),(R (R Z5381 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,Z3124⟩,⟨⟨(R u7 Z710 7),(R (R Z5028 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5550 u63 63) u127 127),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2561,Z6576,Z2561,Z2561⟩,Z3428⟩⟩,⟨⟨⟨Z267,Z3739,Z267,Z267⟩,⟨Z1056,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z1056,Z1056⟩,⟨(R u71 Z2019 71),(R (R Z5787 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),Z7224,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z467,(R (R Z4761 u20 20) u84 84),Z467,Z467⟩,⟨(R u28 Z1300 28),Z5288,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2239,Z5906,Z2239,Z2239⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z596 u92 92),(R (R Z4936 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1591,Z5408,Z1591,Z1591⟩,⟨(R u126 Z2386 126),Z6248,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3197 126)⟩,⟨⟨Z762,(R (R Z5050 u63 63) u127 127),Z762,Z762⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5582,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2611,Z6705,Z2611,Z2611⟩,Z3491⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1102,(R (R Z5178 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5807,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z2815 126),Z7683,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z487,Z4811,Z487,Z487⟩,⟨Z1384,(R (R Z5309 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2271,Z6028,Z2271,Z2271⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z631,Z4959,Z631,Z631⟩,⟨(R u65 Z1698 65),Z5465,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,(R Z6340 u80 80),Z2438,Z2438⟩,Z3320⟩,⟨⟨(R u65 Z847 65),(R (R Z5074 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨Z2656,Z6763,Z2656,Z2656⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5081 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5735,Z1885,Z1885⟩,⟨Z2661,Z6811,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z3808,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5183 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z5813 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,Z7816,Z2826,Z2826⟩⟩,⟨⟨Z492,Z4864,Z492,Z492⟩,⟨(R Z1389 u92 92),Z5322,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2278,Z6036,Z2278,Z2278⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z644,Z4969,Z644,Z644⟩,⟨Z1712,Z5473,Z1712,Z1712⟩,⟨(R Z2452 u127 127),Z6368,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5099 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u69 69),Z5755,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u100 Z2698 100),Z6897,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3854,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z5840,Z2161,Z2161⟩,(R (R Z2899 u40 40) u64 64)⟩,⟨⟨(R Z541 u67 67),(R (R Z4897 u63 63) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1464,Z5366,Z1464,Z1464⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,Z3071⟩,⟨⟨Z677,Z5013,Z677,Z677⟩,⟨(R u100 Z1752 100),(R (R Z5505 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2525 57),Z6460,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1025,(R (R Z5145 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z7103,Z2757,Z2757⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5265,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R (R Z5862 u63 63) u127 127),Z2222,Z2222⟩,(R u57 Z2936 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z4918 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1518 62),Z5393,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2358 62),Z6192,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1794 100),Z5562,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2581,Z6628,Z2581,Z2581⟩,Z3446⟩⟩,⟨⟨⟨Z288,Z3760,Z288,Z288⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5162 u20 20) u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u104 Z2059 104),Z5794,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u62 Z2787 62),Z7392,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z476,(R (R Z4766 u20 20) u84 84),Z476,Z476⟩,⟨(R Z1339 u94 94),Z5295,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,(R Z5972 u80 80),Z2245,Z2245⟩,(R u121 Z2954 121)⟩,⟨⟨Z606,Z4945,Z606,Z606⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z5416 u63 63) u127 127),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z6284,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z783 u32 32),(R (R Z5057 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5710,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2623,(R Z6733 u80 80),Z2623,Z2623⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z5085 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1895 u5 5),Z5740,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2665,Z6882,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R (R Z5187 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2852⟩,⟨⟨(R Z515 u3 3),Z4870,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1393,Z5329,Z1393,Z1393⟩,⟨(R u100 Z2282 100),Z6048,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z650 u69 69),Z4975,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1730,(R (R Z5480 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2461,Z6392,Z2461,Z2461⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5106 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1948 u40 40),(R (R Z5760 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u100 Z2706 100),(R Z6932 u80 80),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5218,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2185,Z5848,Z2185,Z2185⟩,(R u104 Z2910 104)⟩,⟨⟨Z546,(R (R Z4904 u20 20) u84 84),Z546,Z546⟩,⟨Z1472,Z5371,Z1472,Z1472⟩,⟨Z2334,Z6136,Z2334,Z2334⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5017,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1756,(R (R Z5541 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3390⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3716,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z1034,(R (R Z5149 u20 20) u84 84),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z5779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2766,Z7169,Z2766,Z2766⟩⟩,⟨⟨Z452,(R (R Z4752 u20 20) u84 84),Z452,Z452⟩,⟨(R u121 Z1276 121),Z5270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R (R Z5868 u63 63) u127 127),Z2230,Z2230⟩,(R u57 Z2942 57)⟩,⟨⟨Z574,Z4922,Z574,Z574⟩,⟨(R Z1574 u32 32),Z5401,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2365 62),Z6220,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z742 71),(R (R Z5041 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,Z5570,Z1805,Z1805⟩,⟨Z2586,Z6664,Z2586,Z2586⟩,Z3458⟩⟩,⟨⟨⟨Z292,Z3776,Z292,Z292⟩,⟨Z1077,(R (R Z5168 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5799,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 Z2800 126),(R Z7484 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z480,(R (R Z4783 u63 63) u127 127),Z480,Z480⟩,⟨(R u28 Z1346 28),Z5301,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z620 u5 5),Z4949,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u1 Z1663 1),Z5456,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,(R Z6304 u80 80),Z2405,Z2405⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u1 Z823 1),(R (R Z5063 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),Z5715,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2635,Z6747,Z2635,Z2635⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5091 u20 20) u84 84),Z897,Z897⟩,⟨Z1903,Z5744,Z1903,Z1903⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨Z523,Z4879,Z523,Z523⟩,⟨(R u28 Z1410 28),Z5334,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2286 100),Z6076,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z654,Z5002,Z654,Z654⟩,⟨(R u100 Z1740 100),Z5490,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6408,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z943 u3 3),(R (R Z5111 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u104 Z1952 104),Z5766,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2722,Z7032,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5230,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2189,(R (R Z5852 u63 63) u127 127),Z2189,Z2189⟩,Z2917⟩,⟨⟨Z551,(R (R Z4910 u20 20) u84 84),Z551,Z551⟩,⟨(R Z1495 u94 94),Z5378,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2344,Z6158,Z2344,Z2344⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5022,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6512,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3735,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1047 u5 5),(R (R Z5153 u20 20) u84 84),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5784,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2771,(R Z7199 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z458,(R (R Z4758 u20 20) u84 84),Z458,Z458⟩,⟨Z1288,(R (R Z5276 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2236,(R (R Z5872 u63 63) u127 127),Z2236,Z2236⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4932,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u96 Z1580 96),Z5405,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2380 126),(R Z6236 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1847 100),(R (R Z5576 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2607,Z6696,Z2607,Z2607⟩,Z3472⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3789,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1093,(R (R Z5175 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u104 Z2072 104),Z5803,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z2809 126),Z7602,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z484,Z4803,Z484,Z484⟩,⟨Z1378,(R (R Z5306 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2261,Z6016,Z2261,Z2261⟩,(R u121 Z2962 121)⟩,⟨⟨Z626,Z4955,Z626,Z626⟩,⟨(R u65 Z1692 65),Z5460,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z6324 u80 80),Z2428,Z2428⟩,Z3317⟩,⟨⟨(R u65 Z840 65),(R (R Z5070 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5724 u63 63) u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2651,Z6760,Z2651,Z2651⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3610,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z909,(R (R Z5095 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1919 u69 69),(R (R Z5749 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2693,Z6892,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z361 71),Z3835,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R (R Z5836 u63 63) u127 127),Z2136,Z2136⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨Z531,Z4886,Z531,Z531⟩,⟨Z1450,Z5338,Z1450,Z1450⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,(R u121 Z3048 121)⟩,⟨⟨Z663,Z5008,Z663,Z663⟩,⟨Z1746,Z5496,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5139 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z1963 104),Z5770,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2740,Z7046,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5858,Z2200,Z2200⟩,(R u104 Z2924 104)⟩,⟨⟨Z555,(R (R Z4914 u20 20) u84 84),Z555,Z555⟩,⟨Z1499,Z5386,Z1499,Z1499⟩,⟨Z2348,(R Z6176 u80 80),Z2348,Z2348⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z713 7),Z5029,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5552,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2563,Z6580,Z2563,Z2563⟩,Z3430⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3741,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1058,(R (R Z5158 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R (R Z5788 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2780 62),Z7262,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z469,(R (R Z4762 u20 20) u84 84),Z469,Z469⟩,⟨(R u28 Z1302 28),Z5289,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2240,Z5942,Z2240,Z2240⟩,(R u121 Z2950 121)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4938,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5411 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u126 Z2388 126),Z6252,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3198 126)⟩,⟨⟨Z771,Z5051,Z771,Z771⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5583 u63 63) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2612,Z6708,Z2612,Z2612⟩,Z3498⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3801,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5179 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u104 Z2076 104),Z5808,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z2816 126),Z7686,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z488,(R (R Z4812 u63 63) u127 127),Z488,Z488⟩,⟨Z1385,Z5310,Z1385,Z1385⟩,⟨Z2272,Z6029,Z2272,Z2272⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z632,Z4960,Z632,Z632⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,(R Z6348 u80 80),Z2440,Z2440⟩,Z3321⟩,⟨⟨(R u65 Z849 65),(R (R Z5077 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,Z5729,Z1873,Z1873⟩,⟨Z2657,(R Z6780 u80 80),Z2657,Z2657⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5082 u20 20) u84 84),Z859,Z859⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨Z2662,Z6817,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3809,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1115,(R (R Z5184 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2829,Z7849,Z2829,Z2829⟩⟩,⟨⟨Z493,Z4866,Z493,Z493⟩,⟨(R Z1390 u92 92),Z5323,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2279 100),Z6040,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z646 u69 69),Z4972,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1717,Z5474,Z1717,Z1717⟩,⟨(R Z2453 u127 127),Z6376,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨(R u100 Z2700 100),Z6898,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3858,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,(R (R Z5842 u63 63) u127 127),Z2162,Z2162⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z543 u67 67),(R (R Z4900 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1469,Z5367,Z1469,Z1469⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,(R u28 Z3080 28)⟩,⟨⟨Z678,Z5014,Z678,Z678⟩,⟨(R u100 Z1753 100),(R (R Z5507 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2535 121),Z6468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3710,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1027,(R (R Z5146 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z7141,Z2758,Z2758⟩⟩,⟨⟨Z440,(R (R Z4733 u20 20) u84 84),Z440,Z440⟩,⟨(R u121 Z1270 121),Z5266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5863,Z2224,Z2224⟩,(R u57 Z2938 57)⟩,⟨⟨Z564,(R (R Z4919 u20 20) u84 84),Z564,Z564⟩,⟨(R u62 Z1519 62),(R (R Z5396 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2360 62),Z6200,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z722 7),Z5037,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1796 100),(R (R Z5565 u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2582,Z6632,Z2582,Z2582⟩,Z3452⟩⟩,⟨⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R Z1074 u69 69),(R (R Z5163 u20 20) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5795 u63 63) u127 127),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u62 Z2789 62),Z7395,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z477,(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127),Z477,Z477⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5297 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2246,Z5976,Z2246,Z2246⟩,(R u121 Z2955 121)⟩,⟨⟨Z609,Z4946,Z609,Z609⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5417 u63 63) u127 127),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2396,Z6292,Z2396,Z2396⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z811,(R (R Z5058 u20 20) u84 84),Z811,Z811⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5711,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2629,Z6735,Z2629,Z2629⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3589,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z885 u20 20),(R (R Z5086 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1897 u5 5),Z5741,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2666,Z6884,Z2666,Z2666⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z3824,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2854⟩,⟨⟨(R Z518 u3 3),Z4872,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u28 Z1397 28),Z5330,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2283 100),Z6052,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z651 u69 69),Z4976,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1732,Z5481,Z1732,Z1732⟩,⟨(R (R Z2475 u40 40) u64 64),Z6395,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5108 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1949,Z5761,Z1949,Z1949⟩,⟨(R u100 Z2709 100),Z6955,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R (R Z5221 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2186,(R (R Z5849 u63 63) u127 127),Z2186,Z2186⟩,Z2911⟩,⟨⟨Z547,(R (R Z4905 u20 20) u84 84),Z547,Z547⟩,⟨Z1484,(R (R Z5372 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,Z3114⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5018,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1757,Z5542,Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6492,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3413⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3718,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z1038,(R (R Z5150 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5780,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2767,Z7171,Z2767,Z2767⟩⟩,⟨⟨Z453,(R (R Z4753 u20 20) u84 84),Z453,Z453⟩,⟨(R u121 Z1277 121),Z5271,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z5869,Z2233,Z2233⟩,(R u57 Z2943 57)⟩,⟨⟨Z576,Z4926,Z576,Z576⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5402 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u62 Z2367 62),Z6224,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z745 71),Z5042,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u67 67),(R (R Z5571 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2599,Z6672,Z2599,Z2599⟩,Z3469⟩⟩,⟨⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z1078,(R (R Z5169 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5800,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u126 Z2803 126),(R Z7486 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z481,Z4795,Z481,Z481⟩,⟨(R u28 Z1347 28),(R (R Z5302 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2254,Z6004,Z2254,Z2254⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z621 u5 5),Z4950,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u1 Z1666 1),Z5457,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,(R Z6308 u80 80),Z2406,Z2406⟩,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z825 1),(R (R Z5064 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1860 100),(R (R Z5716 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2643,(R Z6749 u80 80),Z2643,Z2643⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z5092 u20 20) u84 84),Z899,Z899⟩,⟨Z1905,(R (R Z5746 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2677,Z6888,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5194,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5832,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2874 u87 87)⟩,⟨⟨Z525,(R (R Z4882 u63 63) u127 127),Z525,Z525⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5335,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2287,Z6080,Z2287,Z2287⟩,(R u57 Z3034 57)⟩,⟨⟨Z655,Z5004,Z655,Z655⟩,⟨(R u100 Z1741 100),Z5491,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u104 Z2485 104),Z6416,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R (R Z5112 u20 20) u84 84),Z958,Z958⟩,⟨(R u104 Z1953 104),(R (R Z5767 u63 63) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2729,Z7034,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,(R u104 Z2920 104)⟩,⟨⟨(R u28 Z552 28),(R (R Z4911 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1496 u94 94),Z5379,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,(R Z3121 u92 92)⟩,⟨⟨Z705,Z5023,Z705,Z705⟩,⟨(R (R Z1787 u3 3) u36 36),Z5548,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 Z2551 121),Z6524,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3425⟩⟩,⟨⟨⟨Z247,Z3737,Z247,Z247⟩,⟨(R Z1049 u5 5),(R (R Z5154 u20 20) u84 84),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u71 Z2016 71),(R (R Z5785 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2772,(R Z7200 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z459,(R (R Z4759 u20 20) u84 84),Z459,Z459⟩,⟨(R u28 Z1291 28),Z5278,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2237,Z5883,Z2237,Z2237⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z594 u80 80),Z4933,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u96 Z1582 96),Z5406,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2382 126),Z6240,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z751 71),(R (R Z5046 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1848 100),(R (R Z5580 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2608,Z6697,Z2608,Z2608⟩,Z3481⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3793,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1098,(R (R Z5176 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5804,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z2812 126),Z7630,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z485,Z4804,Z485,Z485⟩,⟨Z1379,Z5307,Z1379,Z1379⟩,⟨Z2269,Z6020,Z2269,Z2269⟩,(R u121 Z2963 121)⟩,⟨⟨Z628,Z4956,Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,(R Z6328 u80 80),Z2429,Z2429⟩,Z3318⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1864 100),Z5725,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2652,Z6761,Z2652,Z2652⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨Z910,(R (R Z5096 u20 20) u84 84),Z910,Z910⟩,⟨(R Z1920 u69 69),Z5750,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2694,Z6893,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z363 71),Z3837,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5204,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R (R Z5837 u63 63) u127 127),Z2145,Z2145⟩,Z2878⟩,⟨⟨Z535,Z4887,Z535,Z535⟩,⟨Z1455,(R (R Z5339 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2304,Z6104,Z2304,Z2304⟩,(R u121 Z3058 121)⟩,⟨⟨Z664,Z5010,Z664,Z664⟩,⟨(R u100 Z1749 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5140 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨Z2741,Z7049,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5261,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2206,(R (R Z5859 u63 63) u127 127),Z2206,Z2206⟩,Z2926⟩,⟨⟨Z557,(R (R Z4915 u20 20) u84 84),Z557,Z557⟩,⟨(R u62 Z1507 62),Z5388,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2351 62),Z6180,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z714 7),Z5030,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u3 3),Z5553,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2572,Z6592,Z2572,Z2572⟩,Z3441⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3754,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1067,(R (R Z5159 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z5790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),Z7287,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z470,(R (R Z4763 u20 20) u84 84),Z470,Z470⟩,⟨Z1313,(R (R Z5291 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4941,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u96 Z1641 96),Z5412,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2390 126),Z6260,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3200 126)⟩,⟨⟨Z773,(R (R Z5053 u63 63) u127 127),Z773,Z773⟩,⟨(R u100 Z1852 100),(R (R Z5585 u63 63) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2613,Z6712,Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3803,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5180 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 Z2080 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z2818 126),Z7730,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z489,(R (R Z4858 u63 63) u127 127),Z489,Z489⟩,⟨Z1386,(R (R Z5311 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u100 Z2273 100),Z6030,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z635,Z4962,Z635,Z635⟩,⟨(R u65 Z1703 65),Z5469,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u127 127),Z6352,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3322⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R (R Z5731 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2658,(R Z6790 u80 80),Z2658,Z2658⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5083 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1893 u5 5),(R (R Z5737 u63 63) u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2663,Z6868,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),Z3818,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R (R Z5185 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u121 Z2112 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2848,Z7850,Z2848,Z2848⟩⟩,⟨⟨Z503,(R (R Z4867 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1391 u92 92),Z5324,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,(R Z6044 u80 80),Z2280,Z2280⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z647 u69 69),Z4973,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1720,Z5476,Z1720,Z1720⟩,⟨Z2454,Z6380,Z2454,Z2454⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R (R Z5104 u20 20) u84 84),Z915,Z915⟩,⟨Z1942,Z5758,Z1942,Z1942⟩,⟨Z2703,Z6899,Z2703,Z2703⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨Z2175,(R (R Z5846 u63 63) u127 127),Z2175,Z2175⟩,(R (R Z2902 u40 40) u64 64)⟩,⟨⟨(R Z544 u67 67),(R (R Z4902 u63 63) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1470,Z5369,Z1470,Z1470⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,(R u28 Z3081 28)⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨(R u100 Z1754 100),(R (R Z5508 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2538 121),Z6472,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3712,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1030,(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1995 7),Z5776,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z7154,Z2761,Z2761⟩⟩,⟨⟨Z447,Z4747,Z447,Z447⟩,⟨(R u121 Z1271 121),(R (R Z5267 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R (R Z5865 u63 63) u127 127),Z2226,Z2226⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z565 28),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1520 62),Z5397,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),Z6208,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z723 7),Z5039,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1797 100),Z5566,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2584,Z6644,Z2584,Z2584⟩,Z3454⟩⟩,⟨⟨⟨Z290,Z3763,Z290,Z290⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5796,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u62 Z2790 62),Z7396,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨Z2248,Z5980,Z2248,Z2248⟩,(R u121 Z2956 121)⟩,⟨⟨Z615,Z4947,Z615,Z615⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R Z5430 u63 63) u127 127),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2401,(R Z6296 u80 80),Z2401,Z2401⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z814 1),(R (R Z5059 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5713,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R (R Z5742 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2667,Z6885,Z2667,Z2667⟩⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,⟨(R Z1127 u94 94),(R (R Z5190 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),(R (R Z5822 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2857⟩,⟨⟨(R Z519 u3 3),Z4874,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1398 28),Z5331,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2284,Z6056,Z2284,Z2284⟩,(R u57 Z3022 57)⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨(R Z1735 u36 36),Z5483,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2477 u64 64),Z6400,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5109 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1950 u40 40),Z5762,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2714 u84 84),Z6957,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z405 1),Z3863,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1223 96),Z5225,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2187,Z5850,Z2187,Z2187⟩,(R u104 Z2914 104)⟩,⟨⟨Z548,(R (R Z4906 u20 20) u84 84),Z548,Z548⟩,⟨Z1485,Z5374,Z1485,Z1485⟩,⟨Z2339,Z6144,Z2339,Z2339⟩,Z3118⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5019,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1758,Z5544,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3719,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1044 u5 5),(R (R Z5151 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5782 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2769,(R Z7189 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z456,(R (R Z4754 u20 20) u84 84),Z456,Z456⟩,⟨(R u121 Z1279 121),Z5273,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R (R Z5870 u63 63) u127 127),Z2234,Z2234⟩,(R u57 Z2944 57)⟩,⟨⟨Z581,Z4927,Z581,Z581⟩,⟨(R (R Z1578 u32 32) u63 63),Z5403,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u62 Z2368 62),Z6228,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z746 71),Z5043,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5574,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2602,Z6694,Z2602,Z2602⟩,Z3470⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5801 u63 63) u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u126 Z2806 126),(R Z7487 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z482,Z4797,Z482,Z482⟩,⟨(R u28 Z1349 28),Z5303,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z623 u5 5),(R (R Z4951 u63 63) u127 127),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u1 Z1672 1),Z5458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2425 u63 63),(R Z6316 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u1 Z827 1),(R (R Z5067 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5721,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2646,Z6751,Z2646,Z2646⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R (R Z5093 u20 20) u84 84),Z907,Z907⟩,⟨Z1908,Z5747,Z1908,Z1908⟩,⟨(R (R Z2689 u20 20) u36 36),Z6889,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5197,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2875 u87 87) u127 127)⟩,⟨⟨Z526,Z4883,Z526,Z526⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5336,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2288 100),Z6086,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z657,Z5005,Z657,Z657⟩,⟨Z1743,(R (R Z5493 u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2503 u80 80),Z6420,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 Z1954 104),Z5768,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2731,(R Z7038 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5234 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R (R Z5856 u63 63) u127 127),Z2196,Z2196⟩,(R u104 Z2921 104)⟩,⟨⟨Z553,(R (R Z4912 u20 20) u84 84),Z553,Z553⟩,⟨(R Z1497 u94 94),Z5380,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2346,Z6168,Z2346,Z2346⟩,(R Z3123 u92 92)⟩,⟨⟨(R u7 Z707 7),Z5027,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5549,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2560,Z6532,Z2560,Z2560⟩,Z3427⟩⟩,⟨⟨⟨Z265,Z3738,Z265,Z265⟩,⟨Z1054,(R (R Z5155 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2774 62),Z7214,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z461,(R (R Z4760 u20 20) u84 84),Z461,Z461⟩,⟨(R u28 Z1299 28),(R (R Z5284 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2238,Z5902,Z2238,Z2238⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4935,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 Z1585 96),(R (R Z5407 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2384 126),Z6244,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z754 u80 80),Z5048,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5581,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2610,Z6704,Z2610,Z2610⟩,Z3489⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3794,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1101,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z1101,Z1101⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 Z2813 126),Z7631,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z486,Z4806,Z486,Z486⟩,⟨Z1381,Z5308,Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z6024,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z2964 121)⟩,⟨⟨Z629,Z4958,Z629,Z629⟩,⟨(R u65 Z1695 65),Z5464,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,(R Z6336 u80 80),Z2431,Z2431⟩,Z3319⟩,⟨⟨(R u65 Z845 65),(R (R Z5073 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1868 100),Z5726,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2655,Z6762,Z2655,Z2655⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z911 u84 84),(R (R Z5097 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1921 u69 69),(R (R Z5752 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u100 Z2695 100),Z6894,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3839,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1145 7),Z5206,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,Z2882⟩,⟨⟨Z538,(R (R Z4888 u63 63) u127 127),Z538,Z538⟩,⟨Z1459,Z5363,Z1459,Z1459⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,(R u121 Z3059 121)⟩,⟨⟨Z675,(R (R Z5011 u63 63) u127 127),Z675,Z675⟩,⟨(R u100 Z1750 100),Z5499,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5142 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨Z2743,Z7052,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5262,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z5860,Z2207,Z2207⟩,(R u57 Z2933 57)⟩,⟨⟨(R u28 Z558 28),(R (R Z4916 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),(R (R Z5389 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),Z6184,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z716 7),Z5031,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1792 100),Z5557,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2576,Z6600,Z2576,Z2576⟩,Z3443⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3756,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5160 u20 20) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u71 Z2023 71),Z5792,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2783 62),Z7290,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z472,(R (R Z4764 u20 20) u84 84),Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),Z5292,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,(R u121 Z2952 121)⟩,⟨⟨Z599,Z4942,Z599,Z599⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5413,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u126 Z2391 126),Z6268,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z779 u32 32),(R (R Z5055 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1853 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2619,Z6713,Z2619,Z2619⟩,Z3501⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5181 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨Z2821,Z7731,Z2821,Z2821⟩⟩,⟨⟨Z490,Z4859,Z490,Z490⟩,⟨Z1387,(R (R Z5312 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u100 Z2276 100),Z6031,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z638,Z4964,Z638,Z638⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u127 127),Z6356,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3323⟩,⟨⟨(R u65 Z853 65),(R (R Z5079 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,Z5732,Z1877,Z1877⟩,⟨Z2659,(R Z6791 u80 80),Z2659,Z2659⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32958 ok32958)

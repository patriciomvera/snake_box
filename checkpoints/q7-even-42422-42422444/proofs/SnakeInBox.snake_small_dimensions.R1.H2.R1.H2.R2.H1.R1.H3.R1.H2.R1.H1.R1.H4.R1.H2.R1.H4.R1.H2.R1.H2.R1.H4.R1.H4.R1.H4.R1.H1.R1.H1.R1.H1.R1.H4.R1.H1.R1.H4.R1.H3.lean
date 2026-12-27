import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s12835 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 855785093397463048) (lf 286725) (lf 286725)) (lf 6510157849) (lf 17046683688) (lf 9150593961442522431532)) (node (node (lf 53328528777241) (lf 1044925280483098660) (lf 53328528777241) (lf 53328528777241)) (lf 66527500738601) (lf 131956428636256) (lf 1026940568519524404)) (node (lf 1450156) (lf 7986798679) (lf 8634031073187070640152) (lf 1144026463994478656)) (node (lf 98531217821735768226848774) (lf 3490139) (lf 131948911951912) (lf 9371954912317672259668))) (node (node (node (lf 2214731789) (lf 2818785292) (lf 2214731789) (lf 2214731789)) (lf 123710025195735) (lf 13690830900) (lf 1080963973643681844)) (node (node (lf 1867941) (lf 8191147093527231856678) (lf 1867941) (lf 1867941)) (lf 61030076604459) (lf 702645109048705048) (lf 8412553067204515938358)) (node (lf 100617327796375) (lf 1720444884563640382) (lf 9150666008041444212760) (lf 1144031961552699456)) (node (lf 58829979623499) (lf 3244399) (lf 1144030862041055272) (lf 9371981940512506298464))) (node (node (node (lf 84023517438318590189256710) (lf 855765297221812244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15772475619) (lf 12482773050) (lf 136347495432244)) (node (node (lf 57727112224777) (lf 127555697705034) (lf 57727112224777) (lf 57727112224777)) (lf 140203773485287) (lf 1026904284635496472) (lf 9371846809433940754486)) (node (lf 483381) (lf 3178765) (lf 819740898383806492) (lf 1144040757645852736)) (node (lf 131955422757064) (lf 3219847) (lf 1035922479140732972) (lf 8781316786604770230280))) (node (node (node (lf 1286173) (lf 87963749056538) (lf 1286173) (lf 1286173)) (lf 9076870068535266394278) (lf 15435874368) (lf 963886874261880884)) (node (lf 11812577444) (lf 811059) (lf 981868287690801176) (lf 8265105217603160948794)) (node (lf 139650796044470) (lf 3473717) (lf 1144000075715313692) (lf 9371972920119112007752)) (node (lf 1108003719927611542) (lf 10469507100) (lf 1116987273641459756) (lf 828753600028393480)))) (node (node (node (node (lf 73735) (lf 855758700957646856) (lf 73735) (lf 73735)) (lf 52232909840411) (lf 109962706092076) (lf 9371981911925203976236)) (node (node (lf 10805805208) (lf 792723699337134116) (lf 10805805208) (lf 10805805208)) (lf 62129453998121) (lf 136354743648356) (lf 1053965465221333044)) (node (lf 16107577516) (lf 16712130743) (lf 8265105198911463276568) (lf 1026937269984591936)) (node (lf 15436792007) (lf 3514795) (lf 109955995140136) (lf 8855473099850629562452))) (node (node (node (lf 1812111379) (lf 855771894291628044) (lf 1812111379) (lf 1812111379)) (lf 139653010940118) (lf 15033172020) (lf 1008908577555300404)) (node (node (lf 88859811120685952352403462) (lf 891803990651093030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15973834978) (lf 774702703086764056) (lf 954863182198341686)) (node (lf 16644513974) (lf 140203773386943) (lf 819740897712701468) (lf 1144034160575987776)) (node (lf 1679437) (lf 3457393) (lf 1080990361923141672) (lf 9150666049822886068324))) (node (node (node (lf 1253401) (lf 720657309206052884) (lf 1253401) (lf 1253401)) (lf 195720049893412) (lf 125356808634426) (lf 1008916274136809524)) (node (lf 10994520702001000833058) (lf 139654084813030) (lf 1143997876691959832) (lf 8412724203990356328502)) (node (lf 532525) (lf 3326223) (lf 8264961085922410414108) (lf 1144046255204073536)) (node (lf 6107619411) (lf 3408255) (lf 1144008871808237612) (lf 747672307484540936))) (node (node (node (lf 18143888187405) (lf 91262283989018) (lf 18143888187405) (lf 18143888187405)) (lf 9076870067985174806694) (lf 125358016593996) (lf 1035944469373550644)) (node (lf 4228259887) (lf 2023603) (lf 1053925882802470936) (lf 963880277192015936)) (node (lf 4362592305) (lf 3211591) (lf 900814488306286632) (lf 8855464088253328293964)) (node (lf 5839167513) (lf 131951865233436) (lf 9371846803936382615596) (lf 8191102041038283653128)))) (node (node (node (node (lf 40134926082057) (lf 8781541966586139164680) (lf 40134926082057) (lf 40134926082057)) (lf 1794258) (lf 125355869110316) (lf 918834384642424884)) (node (node (lf 1351717) (lf 855775192826593318) (lf 1351717) (lf 1351717)) (lf 132506789404873) (lf 136354877866086) (lf 1080989262411497524)) (node (lf 3557187621) (lf 16577650871) (lf 9150548914451132366872) (lf 1117009263874179136)) (node (lf 4899528713) (lf 3457381) (lf 128649974513704) (lf 9372062998708729348180))) (node (node (node (lf 46731190542357) (lf 891803990382395404) (lf 46731190542357) (lf 46731190542357)) (lf 15101206689) (lf 16107044916) (lf 116553870213172)) (node (node (lf 26940786663461) (lf 1044931877552914474) (lf 26940786663461) (lf 26940786663461)) (lf 62129856929895) (lf 9150359763266782461976) (lf 1026920777310011446)) (node (lf 4228341803) (lf 2040049) (lf 954848888547082268) (lf 1080987063388209216)) (node (lf 7449747535) (lf 3424627) (lf 94562295382060) (lf 738665108095467528))) (node (node (node (lf 101715094462613) (lf 720658405899059222) (lf 101715094462613) (lf 101715094462613)) (lf 127558718603428) (lf 136351925076026) (lf 1144024264971190324)) (node (lf 1417261) (lf 1657386792662138928) (lf 837753097870065688) (lf 9371981917422762115126)) (node (lf 368669) (lf 3326235) (lf 954848888547180572) (lf 8265105225299742343240)) (node (lf 186922681647124) (lf 85772107743256) (lf 954857684640202796) (lf 738665108498317320))) (node (node (node (lf 1286292) (lf 999890383049900058) (lf 1286292) (lf 1286292)) (lf 57731273498665) (lf 125358956118106) (lf 1144030862041055284)) (node (lf 7449468967) (lf 135255098540210) (lf 7527172385566955733016) (lf 1080973869248479296)) (node (lf 15369674953) (lf 3342663) (lf 1026915279751708712) (lf 9150666036628746534988)) (node (lf 8120885321) (lf 4295294983) (lf 8412670155297269645356) (lf 855758700152176648)))) (node (node (node (node (lf 9887797112474236461060) (lf 855765297221763084) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 69825498701915) (lf 139649520484396) (lf 1008906378532012084)) (node (node (lf 55528894341157) (lf 1071947978161602598) (lf 55528894341157) (lf 55528894341157)) (lf 1117024664621465828) (lf 136355548954736) (lf 1144040757645852724)) (node (lf 34638307581975) (lf 136905708339384) (lf 8412724187497681911832) (lf 1026938369496236096)) (node (lf 13490512009) (lf 3457383) (lf 1080973869248479272) (lf 9371954913417183887446))) (node (node (node (lf 10470228117) (lf 675621309711040532) (lf 10470228117) (lf 10470228117)) (lf 7181475939) (lf 119858981978166) (lf 125351036977204)) (node (node (lf 57727649128487) (lf 1044936280431722544) (lf 57727649128487) (lf 57727649128487)) (lf 110621361574202983892762670) (lf 900803493190074392) (lf 1116992771199598646)) (node (lf 1556667) (lf 3318163) (lf 1053928081825628188) (lf 1080989262411497536)) (node (lf 1712209) (lf 3424633) (lf 963864884029063212) (lf 666607513386516488))) (node (node (node (lf 50031738724379) (lf 6493992586751244533782) (lf 50031738724379) (lf 50031738724379)) (lf 57731273252903) (lf 14630469696) (lf 1026932871938015284)) (node (lf 24741897609229) (lf 974947) (lf 900803493190172696) (lf 1008908577555349562)) (node (lf 69823350956087) (lf 3162411) (lf 1035913683047809052) (lf 8412724213885960978504)) (node (lf 52232641372183) (lf 116558433779736) (lf 1026915279751872556) (lf 7305649318299359805448))) (node (node (node (lf 4228112407) (lf 6494001601647080685604) (lf 4228112407) (lf 4228112407)) (lf 66528037642341) (lf 136354072559706) (lf 1080981565829988404)) (node (lf 62125695672361) (lf 8121147447) (lf 9371846792941266337816) (lf 981896874993221696)) (node (lf 15302492360) (lf 3342667) (lf 102258474123304) (lf 8855401042256591503444)) (node (lf 6510256153) (lf 15435874344) (lf 8265105209906579554348) (lf 828759097586614280))))) (node (node (node (node (node (lf 548869) (lf 891813890416492552) (lf 548869) (lf 548869)) (lf 8120967193) (lf 11543150636) (lf 9371954890327439704108)) (node (node (lf 53330676293661) (lf 828759099465662500) (lf 53330676293661) (lf 53330676293661)) (lf 57731139051561) (lf 126459138850916) (lf 1144034160575987764)) (node (lf 16107577516) (lf 7986798647) (lf 8855392002071987912728) (lf 963886874261880896)) (node (lf 127008023060679) (lf 3211615) (lf 136347495333928) (lf 8486529211176512684116))) (node (node (node (lf 5435957261) (lf 104457765601292) (lf 5435957261) (lf 5435957261)) (lf 140202699612375) (lf 14227767348) (lf 1144014369366392884)) (node (node (lf 15302230181) (lf 8560081975002093977638) (lf 15302230181) (lf 15302230181)) (lf 1630363545429098570) (lf 9371648634557661675544) (lf 9150422830154240180278)) (node (lf 9076653869361651925142) (lf 1720444884563509310) (lf 85766202261532) (lf 1008926169741606976)) (node (lf 12175256455500821782594) (lf 3285391) (lf 1035953265466703912) (lf 9372063005305799114848))) (node (node (node (lf 118209782161559) (lf 81368826724372) (lf 118209782161559) (lf 118209782161559)) (lf 1876069) (lf 109963645616186) (lf 139646432968756)) (node (node (lf 57727649128457) (lf 1071965570347909190) (lf 57727649128457) (lf 57727649128457)) (lf 1144046262788374758) (lf 1035911484024455192) (lf 8486457137089800208438)) (node (lf 483373) (lf 3162383) (lf 7379517370382741323804) (lf 1080992560946430016)) (node (lf 131956429430988) (lf 3416479) (lf 1053936877918650412) (lf 6124994647185017716744))) (node (node (node (lf 18143888236565) (lf 855771894291628058) (lf 18143888236565) (lf 18143888236565)) (lf 8781695141208057757862) (lf 16107044928) (lf 981901273039798324)) (node (lf 1441965) (lf 1666396739890462770) (lf 1008889885857677336) (lf 9371972912422530613306)) (node (lf 17047216314) (lf 3309887) (lf 9371954881531346681884) (lf 9150666034429723279432)) (node (lf 1108007568553853078) (lf 116558702215196) (lf 1144008871808335916) (lf 7010510420318724866056)))) (node (node (node (node (lf 188423) (lf 8781505937789120135176) (lf 188423) (lf 188423)) (lf 1558297154224275530) (lf 112161729380396) (lf 8855491092258906521644)) (node (node (lf 15033704604) (lf 8560081973902582349860) (lf 15033704604) (lf 15033704604)) (lf 66527500509225) (lf 139653278580836) (lf 1080987063388209204)) (node (lf 1466419) (lf 17114783975) (lf 8412679151501408124952) (lf 1035944469373550656)) (node (lf 1646665) (lf 3375461) (lf 116553870213160) (lf 9150621005030519259220))) (node (node (node (lf 1812127763) (lf 87965896540172) (lf 1812127763) (lf 1812127763)) (lf 139652943790294) (lf 15301640244) (lf 1026922976333217844)) (node (node (lf 1491111) (lf 7674737338654227218470) (lf 1491111) (lf 1491111)) (lf 1949931) (lf 7895981166252251250712) (lf 963870381587300406)) (node (lf 136351858475160) (lf 2089209) (lf 85766202359836) (lf 1026943867054456896)) (node (lf 44535388921869) (lf 3482023) (lf 1117019159478976552) (lf 9150666050922397696102))) (node (node (node (lf 1677910025) (lf 8191075026037589147668) (lf 1677910025) (lf 1677910025)) (lf 15638241507) (lf 126456320278586) (lf 1026930672914726964)) (node (lf 10994736874783114616866) (lf 139654017663206) (lf 6863008534118911098904) (lf 8486511180285328752694)) (node (lf 532509) (lf 3277079) (lf 8412535038512355262492) (lf 1144050653250650176)) (node (lf 14430150867) (lf 3441023) (lf 819749694476828716) (lf 891787497707880456))) (node (node (node (lf 10738704532) (lf 855775192826560538) (lf 10738704532) (lf 10738704532)) (lf 1908841) (lf 126457528238156) (lf 1053958868151468084)) (node (lf 7449485359) (lf 1859795) (lf 1080947480969347096) (lf 1008916274136809536)) (node (lf 5033746499) (lf 3227975) (lf 954857684640038952) (lf 9150611993433217990732)) (node (lf 6510272585) (lf 11543085096) (lf 8633995055385167888428) (lf 8560036922513145774088)))) (node (node (node (node (lf 79791760533807327459983364) (lf 738671705165299724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 14899962066) (lf 128654404042796) (lf 954863182198259764)) (node (node (lf 29140078370853) (lf 891803990382428198) (lf 29140078370853) (lf 29140078370853)) (lf 136904835915977) (lf 139653412798566) (lf 1117018059967332404)) (node (lf 3557072917) (lf 2039929) (lf 9371909843336049639448) (lf 1144030862041055296)) (node (lf 57729259986953) (lf 3539301) (lf 131948912050216) (lf 8412724221582542372950))) (node (node (node (lf 46732801155093) (lf 127550328487948) (lf 46732801155093) (lf 46732801155093)) (lf 123709957996704) (lf 16643981364) (lf 117653516058676)) (node (node (lf 22542605918217) (lf 127555697705002) (lf 22542605918217) (lf 22542605918217)) (lf 69826572574827) (lf 819738698689445912) (lf 1035927976698970166)) (node (lf 34638576050203) (lf 2040033) (lf 963856087936040988) (lf 1117015860944044096)) (node (lf 5302214727) (lf 3252619) (lf 900814488306352172) (lf 747672307484426248))) (node (node (node (lf 101715094462601) (lf 747680004065935382) (lf 101715094462601) (lf 101715094462601)) (lf 1892455) (lf 139650460008506) (lf 954875276826345524)) (node (lf 26941055131685) (lf 1657386792259289136) (lf 7896044216647034552344) (lf 9372062982216054931510)) (node (lf 1564735) (lf 3309863) (lf 963856087936139292) (lf 8412679177889687191624)) (node (lf 14295908500) (lf 94568200896536) (lf 963864884029161516) (lf 6493992579054663139336))) (node (node (node (lf 2080595991) (lf 127555697704986) (lf 2080595991) (lf 2080595991)) (lf 66528037642343) (lf 126458467762266) (lf 981902372551442484)) (node (lf 1450033) (lf 8523817079) (lf 7896107267041817853976) (lf 1117002666804314176)) (node (lf 15369674957) (lf 3162443) (lf 1035922479140667432) (lf 8265105231896812109908)) (node (lf 8120885273) (lf 524328) (lf 8486457131592242069548) (lf 891787497708011528)))) (node (node (node (node (lf 9887797121270329483268) (lf 81368826675212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69825498701911) (lf 12482723892) (lf 1026920777309929524)) (node (node (lf 1409189) (lf 828759099599880230) (lf 1409189) (lf 1409189)) (lf 1117024664621465800) (lf 139654083887216) (lf 1117024657037197364)) (node (lf 101717107957911) (lf 2089087) (lf 9150593950447406153752) (lf 1053959967663112256)) (node (lf 14027399305) (lf 3391851) (lf 1117002666804314152) (lf 9371972927815693402198))) (node (node (node (lf 116558702772373) (lf 720657306387431444) (lf 116558702772373) (lf 116558702772373)) (lf 7181492323) (lf 125356540198966) (lf 126450682822708)) (node (node (lf 57727112241161) (lf 8191210149419573297200) (lf 57727112241161) (lf 57727112241161)) (lf 132507192090855) (lf 954846689523826712) (lf 1144014369366474806)) (node (lf 1532082) (lf 3350935) (lf 1080949679992504348) (lf 1144039658134208576)) (node (lf 62127843418185) (lf 3449251) (lf 981879282806980652) (lf 5903624711100845686792))) (node (node (node (lf 50031738740763) (lf 855785094336987158) (lf 50031738740763) (lf 50031738740763)) (lf 108203214782563847118798918) (lf 15033172032) (lf 1035940071326974004)) (node (lf 3288703013) (lf 974931) (lf 918817891968090136) (lf 1026922976333267002)) (node (lf 69823216705591) (lf 3309867) (lf 1053928081825726492) (lf 9371954905720602493000)) (node (lf 1108007568553951430) (lf 117657945423896) (lf 1035922479140831276) (lf 8560027915313891016712))) (node (node (node (lf 6375596055) (lf 828753601907441700) (lf 6375596055) (lf 6375596055)) (lf 62129454227529) (lf 125359358771296) (lf 1117010363385823284)) (node (lf 62126769446957) (lf 8523800679) (lf 7896125281440327368728) (lf 1026932871938015296)) (node (lf 1630279) (lf 3391829) (lf 4295393320) (lf 9150548947436481200212)) (node (lf 8120868937) (lf 15704342568) (lf 8412679162496524402732) (lf 7674638242969750470664))))) (node (node (node (node (node (lf 548871) (lf 936849886690279432) (lf 548871) (lf 548871)) (lf 8120770585) (lf 102266124582956) (lf 8855464070661142249516)) (node (node (lf 53330676293657) (lf 7010555471708161441828) (lf 53330676293657) (lf 53330676293657)) (lf 66528037642313) (lf 128658162139236) (lf 1026943867054456884)) (node (lf 16107577516) (lf 16712130791) (lf 9150539907251877609496) (lf 981901273039798336)) (node (lf 14362935495) (lf 3244383) (lf 139646432870440) (lf 8855464092651374805076))) (node (node (node (lf 5435957257) (lf 4966268940) (lf 5435957257) (lf 5435957257)) (lf 123160269373654) (lf 14362001460) (lf 900822184887795764)) (node (node (lf 1368103) (lf 1044936279760633894) (lf 1368103) (lf 1368103)) (lf 1630363545429098538) (lf 774702701744554008) (lf 900819985864589366)) (node (lf 136901614297241) (lf 1720444884026638398) (lf 774704901304713244) (lf 1026940568519524416)) (node (lf 12175328513094859710530) (lf 3375473) (lf 1080989262411497512) (lf 8855473108646722584676))) (node (node (node (lf 12215058583) (lf 720657307058569236) (lf 12215058583) (lf 12215058583)) (lf 195720049893474) (lf 112162668904506) (lf 954873077803057204)) (node (node (lf 10920940892388331929636) (lf 1071978764487606346) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 131957436268774) (lf 1080947480969248792) (lf 9371900852629469298742)) (node (lf 483357) (lf 3244303) (lf 7822239228152575868956) (lf 1144042956669141056)) (node (lf 131956429430984) (lf 3359103) (lf 1080958476085526572) (lf 675614715862499336))) (node (node (node (lf 18143888236557) (lf 87965896540186) (lf 18143888236557) (lf 18143888236557)) (lf 9076843046387410583718) (lf 16643981376) (lf 1008922871206674484)) (node (lf 1417380) (lf 2023651) (lf 1026904284635594776) (lf 9372062984415078187066)) (node (lf 17047216310) (lf 3350935) (lf 94561490010152) (lf 9372062992111659581512)) (node (lf 6510272597) (lf 123155772080156) (lf 7822320301741961707564) (lf 7305658325498614562824)))) (node (node (node (node (lf 319495) (lf 891787497976676360) (lf 319495) (lf 319495)) (lf 14899962066) (lf 119858310889516) (lf 100059853537332)) (node (node (lf 15033704600) (lf 1044936279626416164) (lf 15033704600) (lf 15033704600)) (lf 132506789404901) (lf 128658296356966) (lf 1117015860944044084)) (node (lf 3691421747) (lf 16577781975) (lf 8634040080386325397528) (lf 1053958868151468096)) (node (lf 5436416071) (lf 3391845) (lf 123151745286184) (lf 9371981933915436531796))) (node (node (node (lf 1220629) (lf 792723697592205324) (lf 1220629) (lf 1220629)) (lf 1843297) (lf 15435874356) (lf 109955995140148)) (node (node (lf 1884327) (lf 8781541983078813581350) (lf 1884327) (lf 1884327)) (lf 1925346) (lf 8264916047727113371672) (lf 981884780365217846)) (node (lf 16644513944) (lf 2089201) (lf 900805692213329948) (lf 1035951066443415616)) (node (lf 1704141) (lf 3359091) (lf 1117024657037197352) (lf 9372063008604333998182))) (node (node (node (lf 2214797321) (lf 6493992585651732906004) (lf 2214797321) (lf 2214797321)) (lf 15369789605) (lf 128655343566906) (lf 1080973869248479284)) (node (lf 10994736881380318609451) (lf 1974385) (lf 819738699360550936) (lf 9371954895824997842998)) (node (lf 434221) (lf 3195163) (lf 900805692213428252) (lf 7896125307828606435400)) (node (lf 14698586323) (lf 3473791) (lf 900814488306450476) (lf 6125039683181291503624))) (node (node (node (lf 10738704532) (lf 891803990382395418) (lf 10738704532) (lf 10738704532)) (lf 62129454243941) (lf 131955086458956) (lf 1080980466318344244)) (node (lf 4228243499) (lf 1859763) (lf 1116976278525181976) (lf 1026930672914726976)) (node (lf 14295867593) (lf 3260743) (lf 963864884028997672) (lf 8855473095452583051340)) (node (lf 8120967255) (lf 426024) (lf 7896161321232462676012) (lf 8781397851398063046664)))) (node (node (node (node (lf 1245321) (lf 81366679191564) (lf 1245321) (lf 1245321)) (lf 1826911) (lf 131952938975276) (lf 963870381587218484)) (node (node (lf 55528357437477) (lf 91264431505446) (lf 55528357437477) (lf 55528357437477)) (lf 132506789388489) (lf 131957099724906) (lf 1144039658134208564)) (node (lf 1387137825643986964) (lf 206716307161192) (lf 8412697165899917639704) (lf 981902372551442496)) (node (lf 5436416009) (lf 3359079) (lf 139646432968744) (lf 8486511197877514797142))) (node (node (node (lf 46732801187861) (lf 1044931877552914444) (lf 46732801187861) (lf 46732801187861)) (lf 1859683) (lf 17046683700) (lf 119852807749684)) (node (node (lf 57727112241189) (lf 1071961172301299754) (lf 57727112241189) (lf 57727112241189)) (lf 69826572574823) (lf 837753097467363352) (lf 1053942375476887606)) (node (lf 12752216242) (lf 1974497) (lf 1008892084880834588) (lf 1144037459110920256)) (node (lf 6375989323) (lf 3375481) (lf 918828887084269612) (lf 74769609359368))) (node (node (node (lf 101715631349909) (lf 855766396733440022) (lf 101715631349909) (lf 101715631349909)) (lf 61029942616135) (lf 14227767360) (lf 963882476215304244)) (node (lf 3288703019) (lf 16175194289) (lf 8264979098121896673304) (lf 900822184887844922)) (node (lf 35738356244535) (lf 3457321) (lf 1008892084880932892) (lf 8855401035659521736776)) (node (lf 1761367) (lf 10200973336) (lf 981879282807078956) (lf 828752500516749320))) (node (node (node (lf 4228112411) (lf 999903577189629978) (lf 4228112411) (lf 4228112411)) (lf 62129454243881) (lf 128657491050586) (lf 1008923970718318644)) (node (lf 62125695688745) (lf 8121147495) (lf 8265042148516679974936) (lf 1144024264971190336)) (node (lf 125358554317000) (lf 3195211) (lf 1080958476085461032) (lf 8486466160781729382484)) (node (lf 6510256201) (lf 13422362664) (lf 8855392013067104190508) (lf 999873890375516168)))) (node (node (node (node (lf 9961593105864873607174) (lf 82465117093900) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69825364451415) (lf 524340) (lf 1035927976698888244)) (node (node (lf 15302230181) (lf 7010555472807673069606) (lf 15302230181) (lf 15302230181)) (lf 1117024664621449416) (lf 139654620758136) (lf 1144046255204073524)) (node (lf 105015777091751) (lf 69826438225983) (lf 9371954879332323426328) (lf 1080981565829988416)) (node (lf 15638012041) (lf 3441003) (lf 1053954470104891432) (lf 9371981935014948159574))) (node (node (node (lf 14228324501) (lf 747678904554307604) (lf 14228324501) (lf 14228324501)) (lf 15504023779) (lf 126456051843126) (lf 128649974513716)) (node (node (lf 26940786647049) (lf 1044939579503476798) (lf 26940786647049) (lf 26940786647049)) (lf 140203907735787) (lf 963853888912785432) (lf 8265042165009354391606)) (node (lf 12752216242) (lf 3482023) (lf 1116978477548339228) (lf 1053968763756265536)) (node (lf 62128917192781) (lf 3473785) (lf 1008900880973856812) (lf 6124985639985762959368))) (node (node (node (lf 10404224882845128286226) (lf 8191210135125922136086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 108203214782563847118798886) (lf 125351036977159) (lf 1080976068271767604)) (node (lf 26941055082509) (lf 974899) (lf 954846689523925016) (lf 1116994970222854202)) (node (lf 96111964126363120197550110) (lf 3178801) (lf 1080949679992602652) (lf 8855464086054305038408)) (node (lf 999917328870719638) (lf 94568469331996) (lf 1053936877918748716) (lf 747672307753074696))) (node (node (node (lf 6375858207) (lf 8560036937906308562980) (lf 6375858207) (lf 6375858207)) (lf 62129454227497) (lf 126458870415456) (lf 1144031961552699444)) (node (lf 62126769446953) (lf 8523800663) (lf 7896161310237346398232) (lf 1035940071326974016)) (node (lf 98530627489893313900199942) (lf 3391835) (lf 123151745187880) (lf 9371909876321398472788)) (node (lf 8120868889) (lf 16107044904) (lf 8855401020266358947884) (lf 8191147077034557440008))))) (node (node (node (node (node (lf 548899) (lf 7305766411889671651336) (lf 548899) (lf 548899)) (lf 52232909905995) (lf 11543248940) (lf 8634112148975479734316)) (node (node (lf 123705863938201) (lf 7305703376888051138596) (lf 123705863938201) (lf 123705863938201)) (lf 66528037642281) (lf 131956697071716) (lf 1035951066443415604)) (node (lf 1966257) (lf 16712130775) (lf 9371900836136794882072) (lf 1008922871206674496)) (node (lf 15436677319) (lf 3318163) (lf 102258876825640) (lf 9150611997831264501844))) (node (node (node (lf 5436219409) (lf 87963749056524) (lf 5436219409) (lf 5436219409)) (lf 139653010940122) (lf 14630469684) (lf 954865381221548084)) (node (node (lf 56628540153895) (lf 8191210143922015158310) (lf 56628540153895) (lf 56628540153895)) (lf 15973834978) (lf 774702702281457688) (lf 918834384642506806)) (node (lf 12416630936) (lf 17114718399) (lf 774704902110019612) (lf 1080983764853276736)) (node (lf 12175328519692063703115) (lf 3441009) (lf 1117018059967332392) (lf 9150621013826612281444))) (node (node (node (lf 14362787991) (lf 7010483405318030360596) (lf 14362787991) (lf 14362787991)) (lf 1603338648727339044) (lf 119859250413626) (lf 963880277192015924)) (node (lf 58827831877675) (lf 139654084813034) (lf 1116976278525083672) (lf 8265105215404137693238)) (node (lf 532533) (lf 3293455) (lf 7896026204447548293148) (lf 1117024657037197376)) (node (lf 6107603027) (lf 3383707) (lf 1116987273641361452) (lf 738665108095582216))) (node (node (node (lf 15944730714125) (lf 792723697592205338) (lf 15944730714125) (lf 15944730714125)) (lf 9076870068535266164902) (lf 117661166649416) (lf 1026937269984591924)) (node (lf 3288719403) (lf 2023635) (lf 1035911484024553496) (lf 954873077803057216)) (node (lf 139650796044470) (lf 3547567) (lf 94562295316520) (lf 8486529206778466173004)) (node (lf 8120885333) (lf 125354795368476) (lf 7896107278036934131756) (lf 747672309900558344)))) (node (node (node (node (lf 581639) (lf 8191246156226359771144) (lf 581639) (lf 581639)) (lf 1818843) (lf 123156845821996) (lf 900819985864507444)) (node (node (lf 2886000675) (lf 1071957877390688292) (lf 2886000675) (lf 2886000675)) (lf 128108608659657) (lf 131956831289446) (lf 1144037459110920244)) (node (lf 12550856883) (lf 16577781943) (lf 8855401009271242670104) (lf 1080980466318344256)) (node (lf 7047028807) (lf 3424613) (lf 125351036977192) (lf 9150666041026793046100))) (node (node (node (lf 29139004497941) (lf 1044925280483049484) (lf 29139004497941) (lf 29139004497941)) (lf 6510338129) (lf 15704342580) (lf 112155286831156)) (node (node (lf 15436529831) (lf 1071947978161864742) (lf 15436529831) (lf 15436529831)) (lf 1957999) (lf 8855211858086892765208) (lf 1008906378532094006)) (node (lf 1531963) (lf 2089185) (lf 918820090991247388) (lf 1053965465221333056)) (node (lf 6376005711) (lf 3391859) (lf 819749693805723692) (lf 666607512983797768))) (node (node (node (lf 88520954929301) (lf 6494001592850987663380) (lf 88520954929301) (lf 88520954929301)) (lf 15638241445) (lf 131953878499386) (lf 1117002666804314164)) (node (lf 10994736881380318601250) (lf 1657386792662138960) (lf 9371765728147973521432) (lf 9371972910223507357750)) (node (lf 434205) (lf 3244315) (lf 918820090991345692) (lf 9371900862525073948744)) (node (lf 14698602707) (lf 3506559) (lf 918828887084367916) (lf 6125057697579801018376))) (node (node (node (lf 1310877) (lf 91264431472666) (lf 1310877) (lf 1310877)) (lf 66527500755045) (lf 139652339056726) (lf 1117009263874179124)) (node (lf 7449468971) (lf 1728691) (lf 1143997876692058136) (lf 1053952271081603136)) (node (lf 15369609417) (lf 3293511) (lf 1008900880973791272) (lf 9150621000632472748108)) (node (lf 6510272537) (lf 12482723880) (lf 8043735273822407524396) (lf 792708304429465608)))) (node (node (node (node (lf 13423018121) (lf 792714901499052044) (lf 13423018121) (lf 13423018121)) (lf 53332690034775) (lf 136350985551916) (lf 981884780365135924)) (node (node (lf 55528894308389) (lf 999890383049932838) (lf 55528894308389) (lf 55528894308389)) (lf 136904835899593) (lf 136355146301546) (lf 1080990361923141684)) (node (lf 1499191) (lf 16712016057) (lf 9371927857734559154200) (lf 1008923970718318656)) (node (lf 15638012103) (lf 3424615) (lf 1026930672914726952) (lf 9150593984532266614870))) (node (node (node (lf 117108525703317) (lf 127555697704972) (lf 117108525703317) (lf 117108525703317)) (lf 6913040483) (lf 102266795671606) (lf 123151745286196)) (node (node (lf 26940786663433) (lf 1071965570347876394) (lf 26940786663433) (lf 26940786663433)) (lf 69826438324327) (lf 83567179104280) (lf 1080963973643763766)) (node (lf 12752216242) (lf 139654621692128) (lf 1026906483658752028) (lf 1053967664244621376)) (node (lf 7449731147) (lf 3408249) (lf 954857684640104492) (lf 792708304429219848))) (node (node (node (lf 720660063086346376) (lf 999881586956779542) (lf 720660063086346376) (lf 720660063086346376)) (lf 61029942616103) (lf 14362001472) (lf 1008918473160097844)) (node (lf 26941055131661) (lf 16174948529) (lf 9371783742546483036184) (lf 954865381221597242)) (node (lf 69823350956091) (lf 3522857) (lf 1026906483658850332) (lf 9371909869724328706120)) (node (lf 5839052823) (lf 109961363914776) (lf 1008900880973955116) (lf 7010501413119470108680))) (node (node (node (lf 6375596059) (lf 855785095008075808) (lf 6375596059) (lf 6375596059)) (lf 66527500754985) (lf 131956025983066) (lf 1026938369496236084)) (node (lf 35737416605737) (lf 8121147479) (lf 8855337958876459368472) (lf 954875276826345536)) (node (lf 14228750536) (lf 3293515) (lf 1116987273641295912) (lf 8634040113371674230868)) (node (lf 8120967253) (lf 15301640232) (lf 9371900847131911159852) (lf 1071931485487185928)))) (node (node (node (node (lf 1140957193) (lf 91262015455244) (lf 1140957193) (lf 1140957193)) (lf 105785658223678075989245982) (lf 13422362676) (lf 1053942375476805684)) (node (node (lf 15302230181) (lf 7305703377987562766374) (lf 15302230181) (lf 15302230181)) (lf 1925227) (lf 702645108243398680) (lf 7379535399074901999670)) (node (lf 101717107859607) (lf 1720444884563640414) (lf 9371972893730832941080) (lf 1117010363385823296)) (node (lf 1044949476249747592) (lf 3457387) (lf 1053958868151468072) (lf 9150666042126304673878))) (node (node (node (lf 14228357269) (lf 81366679240724) (lf 14228357269) (lf 14228357269)) (lf 15772459235) (lf 136351656640566) (lf 131948912050228)) (node (node (lf 57727649128485) (lf 936857586492899398) (lf 57727649128485) (lf 57727649128485)) (lf 140203907735783) (lf 1008889885857579032) (lf 8412616117599299239990)) (node (lf 532539) (lf 3326217) (lf 1144000075715215388) (lf 1080990361923141696)) (node (lf 132506252353741) (lf 3187075) (lf 1026915279751774252) (lf 7010429355525432049672))) (node (node (node (lf 10404369013426501148690) (lf 747685501624123418) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076870068535266394310) (lf 15301640256) (lf 1144026463994478644)) (node (lf 11812577444) (lf 811091) (lf 963853888912883736) (lf 9371846811632964010042)) (node (lf 140200551866551) (lf 3391797) (lf 1116978477548437532) (lf 9150611991234194735176)) (node (lf 1108007568553951382) (lf 10469408796) (lf 1080958476085624876) (lf 6494001586253917896712))) (node (node (node (lf 35736342732825) (lf 792723697592254500) (lf 35736342732825) (lf 35736342732825)) (lf 66527500738633) (lf 128657893703776) (lf 1008926169741606964)) (node (lf 91880723694654925561987088) (lf 8523800631) (lf 8265096191712208519192) (lf 1080976068271767616)) (node (lf 98531217785703672605851654) (lf 3473755) (lf 125351036878888) (lf 9150593983432754987092)) (node (lf 8120967241) (lf 16643981352) (lf 9150548925446248644652) (lf 8560081958509419560968))))))
set_option maxRecDepth 524288 in
private def p12835 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8ec15b82a282a3052c0a848fb828e05342e848f9829a17720a8c1510b6114d60a3853491ef053c31b428d847a0a34128452f8a5e052c31748f5861a097a134c30d04d11896312814702821b5219bc313066d23ce0a386d982821b62478c1f70e5d23be175825e91db051c38448eb83f61942343c1f70d0d0c8617f8159064119360fd864c8abf06e416740cf84760bd4067453d8abe14f21dcc3b9079523a602181dc8abf053c0a3855e8a7b14f40a5864091bf0edc18a453f91be14fa473c1470e19239617d82b5063d217642e82d101620972471c0ab04c5238604882488ab71d0c15a873c8a73156c29c48df829e051c2b048dd85660adc34b48db83ce19d2322c1ff0c89235e0a785568a83053c2a048d583da154a1e0c23905020f02313c6270282051c36b46278c4e04fc31848cf84d2098414981848a7714ec0a5863e8a7f14fc0a5864287730ee41ee48cb856a016a1cec14f028e1552123c39d048d22fe17980228aa318e40a585368a6314c40a781470aa114c6298814b0c6114e629c814b0c7913f60f684fc90c71a5c15b869c8ab7051c0a7855a90c30a042bd485f83ea07dc32746258c5a04fc312439584da0e52170c26f05c1065617d819485b70acc16d485d84da233a3d6c1590ed51d7e17682648603050409f84b685fb0c0417b82fd0f590a1613d8284861f0c3c11e825e8b2f0a143af82870b2d0a1614482850b4d20f6124837305a11fae09d8166872b08dc46782b507291dfe0f481ef03e61dfa170c2f5046e0b8418a40cf8fd60c52064c0c906b6033a402c32d02c9065615a825a832306440ca88be831b200c0c688048fd70b8c1da4361847a0942172c2eb05ca0782133c3610fd5098e13382e504c51ffe179831e873708dc122439183960782110c2650442099a1b0c0b10ffd0d7e05b80b311050bc611e826485c30edc1c6824485bb072c18882f085b308e4122411584f20b741c8824705b20b8418a835f02290b761b083bd022a0b7418a42db843220f416f82db05460e6c18f483d84320dfc41e485184722174151483d8432082a202c2b104760a8a1b9c373074d0f66248827507fd050e0a183d90809209e17282ac903306ec167414382862062410c03d00e120760d088ca9033050420143e381420392033c033103204cc03343d9829a106a1bac30d06e906fe0ad876e80cf207440c406580ca024c04c83f680cb0fb404a842a80c706fc0d640358472091a019c8210066019403388448067208440a8063104d00c61438314805f00cc01783d5006a0f62017c031005e108a019c3d107be00cc1f1483991aa11420e6c1cd0421207641e811910722144034881c907f09f41ff483d90be20f4034881e904320844308069107d20a608380e28447073c111821290470a0413c83fc9033208c40c884700ce20a2411c82310c507160e281ac91a3235c0a2c8d1028a05041ef48d9810e01ba46bc06f009e01c246ac1410865234622088b5828e106a420c38f0795208e42080691045206603180651031033e073834680b70bec190402384f2092400ec8d1062900661688007867a0ef2002c1b7054203bc01181ab00320d041ac8367034a069c0028007003a016c06743cf880e0e7e0a384028703054c09a437f87020f3c1bf839f05660a8c16c831e8d37031c15988b48d27043c09a45838d3623542c1827d0d25235614382790afd1a6e34d858105021a42467c237048d0e5612e839507150ea611b83a890eb0acc190485d848a0e761b9839c90af07340e941238622048a42ac1cb03a501ee10a876c80f30c4402181de803b06dc00e407580ea01cc42e407580ea215403d887480eb01e403a807d10ad217603b807510b9231e12082a684430904163420d839e0884106482b80a200e215ec2bd0555206e0b183c782ca0efe087813a8777039408043b185920b1c1d6c24105590eae11f82ac872f09041324181864e05920bfc8c9118d004e004801282fb003c0bf40a9801e05f2020c00f0301003600680a88017002c020438f87760ec21c4c3bb072d0dce1dd838e803b0efc00e4367877e0dca1abc36706ad0e061c48380873f0eac1cf439987560e621c8c3ab07210b8e1e382e2872b0f1c1ca42e3875a0b8a027c04f00890f0e1e1806500c6206a1e1c82b00ce21221c3c22704520de60e7821086c70e1c1b1436586ca0de21e0c09711a50dd60c181e086870f041ba401d868600721d7c3c3075e0b8a1adc38706b50dc61b283708ee30f741aac0c5077a0eac1aa43dd85e60c521bec3c306f90ee61dd83b8868f0d1c00e437b87860dea191c2fd04360c8a1d9c26f11a50d661df83588753091c1a4c2e307520e2a19dc371003a0cec1a44345868a00721b5c3b306d50d361e0834c87530f1c1d6435380ca0f7219cc33906a50e6e1e4835d87860e6a07fc0ff003a0d741df8342867b0cf41d4476f85e6233a3b6c2f306450d7e1db83c306bd1dae17f832280db00dc0364769839600dc0e947678bb216fe0a385be87630ec417143a387461d9c13682790edd1d9e3b8826f0ed90e8e3b5876904e61d9a1a5c3a30695078e17282eb03bd07760f182e703b9234e18a824711a30edc1c6c3c30719233e18a8321076a0f161e383c4919b02ac13248cb842e072410548c9919207b40f886ea91931ba40ff8716918f1c7c39981eb0de5) (ReplayFast.packedGroup 6 0x187e31881410dad1436286861e8d671acc45080c30fd11ace05c80bb0ff91a8e36c86368d2f1b740ad86b88d1b1ad415b86b28a1b02f405887e089db143427645878b0e15e609f81470af1161e2c3857a8c7b0cd432546358c7a18d4346464b883e051c100441f883e1bcc38881f50e65107e20f81fb03ee1baa31ec7650f2207d43d1463583f607dc3ad4233810e08ca26bc15509ad187e44d835f0ff1186e0a3850c8bc305640ab86a28b270bd43ce455f810e157c11945878282161a290c1470b250ee61dc87fe89db13b4388450d8a42079c29081fd09bd140628081e703fa1432281c1f30a05148638181f309b907a63c7852103d21e7a276c71f03d213b22bac2810ae914063bb81f30a0116ee18682608b3301140f0452b84de09e434b451984fe0a0413c85988a13051c30f43a5866a00d2192c2f900390c8e1928322873f0a042c9438f8a3207cc3c9415f83da080c28540358bfe00d40af87690ea100d601a838f048e00d21c7c14d028e07b42e9421d843a0bfa1c5c1f30a390e060a3814d0acd0d260a385d285ff0ed41e2876c848f07b410d41eb828e186a01ac03503d6052401a88fe83d717842e340e791f616da064c0e70191057e3a781f702be00d42f0891482bf1d3c0fb80351201042e0a385b681ab07f40f38508806b00d40af80d481b7051c38340d5922600d60f585bf066200d41918331064900d606a839f006903560a48035926a07ac198810b060e0cac49687510ed2242c06a85dd0b6224442e882b3038e036c01a83190526027429282c3111d00d611c81250a4a172c01a82ff021a0d2206dc27d0acd035606d82190566053412380d5074a0e041e2810f063e1832123c27d1251036e0a6863c81ab08e416880d501b6091c4994325828e249a191c9170c7d042e085864a842f1cec09bc1470d29042e1df832b125a1d4449a821706620c8c0a981370216051c38a814d0b96174c2ef85d50bba0bfc31a4323865624b43a88935042e0cc40a3891711f21c5411c82b3064a0f2c09d810b029a172c2e985d505fe07241c742178662085c2dd8309024a1a4c0a9852b063209ac16c838b078a0c8c15983248b7716ec0a981388c6b08e418f81c9108116ee10b852b0c6a052411c85bb0b5e16e417f89370f5918d611c86350c1a18cc17f876b126f07241e4890992120eba38ac2190e2924d6195890e926708e41524917829a177a488c9110ba10dce1b982d2922307d42e642b184760c0c15886ed814e0972325c1eb0b7d170e32581470dd916fe2df85c30c71242e48b86348ce7051c49a45bf829216fa2dac1470b69077e11381de83d724b449981eb080f101c29541eb83d6101c48841eb83d617fe203891283d707ac0b785ff080e242c198892684170acc00c41eb880e07ac489820b03ea19ca49ac1490b6524ce19585fe8ae703f42b94407829a051c203493185660c82497c125063124b609d82ef042124860d084048c8305bc0e24381874a0f141c08324863f0acc17f831e8bff17fc4908640925708f447a49218bfe07ac48981f70415242e48582db0b69067e0c1819e91eb060c47a45ff8bfe178242fc2b3059d17fe2ff81eb11f51e062f086408e9f23ec10546d185f20bd4361468d8f0207fc3a7466f8f02080c283464581f200622ffc1f702bd107e4908706841716dc0a4863084030804327868d03ea19ba100c20110be1912100c64903f619920f7c2f305f20bd436841eb82e217fc0f5876908520f54100841e83d707ac195817302e207ac19881cd0bfe082c33d81ee898f07c432441eb8bfe05c40f58769122619cc0ff8201098d19ee01b807083d717fc0b88913125607fc0f5867a9257193c483c1ed0c8d16d648385b48d130be417b86148ce716cc0a4862c843716e40a4863283df086c25c81ef0c8d086e10081eb0979085e10d8683042e19f210dc21b043219ca105c67f0cea195c344868f0d16068410549298af605242b2490d921a12fc0f98674864719e4191869c924f17140a4863e921b080c0f684bc918b086415b81a1118917fe486832b124e1d42258c4b103de17fa493c14702e21da40bf44f3840607b40ff84f28ea3023403744f589ea07cc102875089eb13d40f885088d6f1adc35a84050d6524360e6890c92330acc3ff42db83420b6a486c90d02be249c47c8929123205cc0a3814d0bbe102e16d81a10815249e0b8892702bd016e15b838100b5249e0a3892692530cc42f0471584361c5200cc01907b90dfe15a8273059d082e0e4821d06fe082a0afc14d028e175a09ac10f02be04d22b7c1590645026604c80970add190648a8640924f07fc0a685cc924b05342ed4923821e0b72473c1f10f251db61c0876c8cd7239c335492183fe1b9a48fc58b05020072477c8ef03b5007600e82d882a3149c0a845258132025c2b3415182a21492293c147029e149a48ec63b029217022f0c1470bc1244e48986368bc305342f0491b8bae07dc2f04919828e245e0a685d4922b05242e34913829216f2488c635029216ea487c90b121b051c0a685e2921717240a486429213042c09d43c7878e04e2483c1490c5d241610d831e876708dc17a83b285c7043418182e292070bd430e49018bc223fe0a6864091fb051c29b48f9828e23e22e1c14d0bb114ae2e181490c79149e0a685268a4b14940a4852a8547)) (q (ReplayFast.packedGroup 6 0x226135802b00ed003e0078081820e0cc403bc433028e1192030c3d90931003e135800f00c2038c057809b02ca0cac1ff812901610186007800b04d602ac178806106161faa033c21100ce1ec406987b680cf035c06c87d2808b055c07d869b117611fc10c8474801f04e407181428017002c007804509120b4c248826b01560ffc131827d09320afc03087eb027a20e2030c2e90ebd0116198804480bf01ac21d83e700ce1122022c32b0089014640a881301a6205a022c0ab00ba0a94028826b054a0ccc11080cd0556011202ec3330d7101461738213104e0c141998045805206b40cd81c480530b0c014400f801609ac007802b861224bc00a4029805200ac234826d08d900ae015849b090212544628476805709b4245847b090a0b6c2384029891e11f4246849308e60b6c235400f845612241ff827104fa124424c81131036125c1ff84890d26114423280a10776037c20b80f7012a031c43f400b8016003c09a800f013e00a41958340801f027c007802b0926112c0b1846102ae02b41fc80a10fc602d43eb402b801e027c0408259005609c40b180ad08020fbc14187e28057122c224816308be055c05687e2801f0efc005c09f0102002c007825900560aac2468045008f059409c404582ce0462015c2cb055a0bb43f5813d0053118409f844a801f02bc3ee87c9001e0b2c15682ed0fd61f8c09e80218266110421b815908a5003e05787e705421fb412a82ab0919002e057831b0016003c3ee87e705421fb40d9816b04aa03bc15c8483091a0e8415e836b091e09ec0be400b8016003e12c832b0921002e05787c900161f0c022800f00521ef402887e0801f02bc00587c3008e0754468812f0f921f9c00783290fd2082403b805e801f02bc00582c70f85002e057831b02f21fa419481d70fba1f243f1813301da01cc01587e703661ecc00780a903160f2c1b4836d06d60d341a5834500ba002c0108061009202243e640a98fba1f243f18133031e04e4221405f8fce05ac0d987c900be0d3c1a8836b06ca02a20bcc7c900e61f9c0b581b303b2082410f838507060dac1a180a98152068c0c581a902f1046646880af053e0b2c08c82650542096421e849302b6112a150c7dd05421fb2132c7f10542202a08cc0af10121f143f380ff023210f204fc09f0456206a04fc22b013e0992152c333044d027e04f82a4858f04e446842c186660e1a152c26b06620ec4471409f8d260ccc19883ad07620e1c08380e3013e097c3f887f50fee0c7415242838142055c22f841d05060fca152c0a10916114c20084350507025c141426584561274219848904ca1a4c22883ff0142025c3eb82838f8e04cc3e84265891210fc09c845107fe02840ad80970fad08ae196832b0456122212fc0df04be099413e84850822031c224426587f60f3406383ee84bf105424a80c7089d08ae41f849884231ed43e880dd0fdd020613582830102200c16382110616097c19482c084230b1c13282110f961fcc115830d054a11440b18133100d0a9609d82ed021e2332132c2e705d60bbc12f8265054a0ca41ac42a58f961fcc403813d05490d6608e87ea858f0b1c3e542c18f961fcc4038139054b04cc228425f8fe62034408825f0542090424b40818f961fcc406832b06660cc41d683b1070e2044040820f05490a0e14182c106831224169c27107fd0b1e107808108f10b063e587f3101a0cac199833107620e1c107881105560204152c2a108e90a0e1fc80ad0fca02d405087d885030acc322417b82f6076a134c7870f1e09b43c5426784e609e43c1425b8f0a09bc3c441e18b7609a40c1829c83a30c0c37641bb84820b0415440bd83760b4a05bc373049102ce05982670fb502ce05e80b70166222a05ec87d017a228a001c8ab115a227c0018830836f15ac07e85f48357178c2ed88cb0bbd069e0e581e0834b20ac42a413185e60072089c2bb118d02c6089888d117202c44524113822602fc05a889a8227220c05c887a81ff03fc4548255115d03fe12c82571185033616383970591032e06680cb0b4e16b413685aa81d70f2416940cd819a03ac2d282730b4503ae13782790b51033613b8281050e1e92065c0cb0f5209d43d340cb84e209f43d5408385061ea2040c80f0412203203fc07f0e6a13bc040856080ff020c2b1807f0a39020e04280830945023e183831880b30acc179823b07ba1dbc1dc8645076e0ef403e835d07320cf4152825b001e04c4047401b804e06bc07f4005871a0dec124811303a1000e15080eb036e06ac00280d7000600040d280cb06b60dda002c1ab01ae0a840758027036e001400d834106b20d9c0668059034d0f3606f83ea879706cc0b580a88793001c18a425d81220382064c23707920f2c1e6838d07120cf442e408f856a0bd4202823b054a0dfc00c81b504ba023c0644645850e1912064c02701910e5617d83948a130e3412441238a121ad203cc04300f20bbc09146d382660824223446783e6081423344cb82ae132a31ec3350c7a180633d87508bc317843a541e18622010c0f04593828e184a17ec2fd0b2512c6446883701b222ca204c4b10c010f4e01b885680230f4c1f5801108111ae61c3820e8d3f051c327469789b2051c25c45e18dca0554369450d8bc21a5a27ac1570d3d0d7e28687d506be21ea279c4f309e9) (ReplayFast.packedGroup 6 0x2ce39c839f0e8d02c6079825c811f14bc0a3808e815f08140f8850e8153079c28140a78cfa079c33840a380721b7a04fc28f06c100b60168854812f041c06f408f829e153a02ac739028e1a42028c05100a902360a3842e81171ba40a3864681130c4c17982fc810b060c477408183060c340e581da80ff05bc31e40798efa07f4289407584ea0ac2039c07300fe01d40f280790102179c14b85fa810301e43b38081052e19ca03cc32b03ca07e40448317010201e4042408183f212a42e682930102176a03cc26b028e16cc2e484a70526170417d82b501920c8446588e50b5e054c10a807881130d242dc407580fe01d4039826b0bca0a5c14985f10ad617cc044832b0bed022611b82fb056a0324168890511ca0e9c2f6821504320e2418385ef032a073c0bd407f80fe07dc2e881f7021501fe2e3822d028e00f203ac07300ea01fc116803d00ea07dc039807f01fa15da03fc07f0526173407e856880ff079403f856d01fa174a03fc07f0ae6176a03fc1f900fe020407e8085828e1592040c26b059a173414b85d90ace08dc040832b0bc60bec15a80c9035623940a98215045e01e416785cb074e0e240e84081824a172c2d88303014e025c08683950752178c0e382230ba901fe25280fd095101d616681b70ba101ce0fa80e680e30a54128406b82aa056c37a4069837a0b3a018c287006203f41aa4067917a22cc099887280cb060c17840638efe018c0fe82030ee5004e0098835105e034c41940638efe1e5c3bf81f90ef50186030851b0a0a0794288406180c2035427f406183ee13f202fc1f309a9011606d8664805300a4022815902b61342009c01311620364445401381ba035c440400d83da07dc381400180260004006405d8e5607dc38440578d0a07dc33340558d9e1cec0aa86e280a30144358815b0db501460ac81570d41011601484d709dd00a601484ce807f14342f0403d9236174201dc30109a2051c25a402b8b1e051c2bf402989961332005c0b30056002c01480b30056002c3e9403982b213d2019c57b0a4a163a015c0b3017e030405a87de805302e43e74003800600460048011001e1102008c8b5001f0efc4028138801304fc0a0841c8007000c00488290756003c0a1815111b200d2007c00300520044007806f0052000c01581cd084607f41ea402b807600cc014800f000600e4215802b04de044c216403b806600a400783ab007200ae21383df084210bc0d0802a806700a40018063005f0f5410184288053053c014402b878600ac4328069104900a6007802900d600ba014c00f005100be0a383e080570f0c421402980de00e2010c32f0ea1003e00780030022003c010814708c500860018287028e0fca00fc447088a0684226401188620a1c1f6400f866a0232004c00907ee0a1c24340099046000e03b8009000609ac00781870312023c198832b059201741c382ab0022022c1e38021003e049401f88d10332015a010c16d02e200a200fc26b0006003c0c4832b00ba002400883c702c6022c19882c9070e023c01d802f0066008403f8127010202b40838015003e1acc3e0831d0f7d0046183802a801f003c0048003002209ac182818500571d443b48319007e01c2008c003001e0614182800904d600441958319005604941c383c7015623440f182608023000c0078185060a00241358011039a072c1958319034a077a008c04500210086423884b10761b4c4244011801200ec0178033001e022c00880e30135007e05d80c3109d004600b80df003e004401080508067022c019884507a20f8404283e4803f037c3dc87bb00ce0d4c3d7400f803e000c0c18305001200f40e68331065600ac1d6816d0c02003c01c81d302e20bac0cc88cf020e058c07180a90146019c055808100ca097c061887e801f007c01e832b02c607341d6816d04d600ac18283190006060c00482250662049408380ab01c6026c00780a900c20664033403d803e000c0c18305001209ac01e833106560c6401581630452049446382c7041e041c05580e304c2026c007823d04be00fc038808b00be00cc13e83e8807f00fc02a806e807b007c004808d007a01ac0a2401f803e00ae19583310761007e00f80028043036406b884c803f060c18283bf02760bb405588ce80130ccc03b4003800601dc004804501c5002603a8021020203040618009013600ac441888910ce221c416887f015a047c08e81b302d6064c00f825310b222140be807301da0cea040c3f30d2615e2010c02100eb0fcc0a383ec80c30eec00540218656059409c80208057040404d800a80430b0410780ab017600ac0b2802110d222544488209088e11640aa8438804302ac05d802b11a2059403a8009004221bc436881f10a621ac0da8193003e0764076833b079500860b280c3017602ac010889d008b0cc4083402b82ca225c453802110e1003e08383f308020fbc1f5804507f9002e05d80c3018221e2001c00f00060cc41df883880070224040800f00160184199826b00560eac1628641015a070c00183f9091e118423e846b01fa06f43fd40038006027c3f640a98826105420c840f08161032001c0a901fe095c12a800310d902a6054825704aa224a054c8b704b2226204fc259102102260078089020e002c007808904d60b5418740898112038c04d8067079d))) (q (q (ReplayFast.packedGroup 6 0xcd4336817b92620cbc053415982f619840f6866482670cb4338408780d60144043806d03a903060018324810f021c17c8003062a0ed41e283b706fa00740608147032606240c240cd828e01aa060c0c10f2607fc3a940c183e21d642b780cc810f051c0a5810b03da14ca035c06b018214c40f381aa80eb01d40a780870c7d03060ac8133018201ac001817101a605cc17c8315077a0cf4047832f0a7e06d40b5c2b31031056619a80c0826701ac0ac40758a46157403a8558818301ac060814f11aa0e72060c63703da18ca043c57b00ea18ea035c06b11b20142036c08700d901ae00682f900a2000c46488df07a60e341be82d902da05c437d872b0e322074392405180a2084402881fd0cd601ac1028051085e051c02886ef026605c439e82e10e6d01ae0f98051011a1c6a028c06b00a207e2035c05103fa07d403586a902961512035c1f5040a0144060816b02e201aa0b5c1710d4903060fa8203040a07cc02880030182070c109832f02d61afc09886c082d70cbc09981ef003a05aa109c14b0a91070e0f9814b0a8d030635586a50d5e1ac4197816d02661a9c0e1820d01821ab20fac20303fa08140f98051000607d410980510b25084e0288205042605c406b4213800601440f9820503fa080c0fa8213065e087e0a381950262188a109c6c90d8e1af409982e10d9507d635586a50d521abc197813d03de05c400e86b083a307d40f540d989f607c4278405181b201440e841d585f206fe0018165862a0edc1c682d903a90566001812785f200740d9410b829614d2042c8f70aa9014617c800300a20c541da83c501b2049c0b281bf01fe12ec197810b099205643d6832110ea085415782b7098a130c1868291010906fe0a3805082cb051c25d81f7097d049e17c8003062a0ed41e2831302ca051c0d384c103ae0cbc26281270991069e001801c82cb0be418a83b7071a051c25f81ff097205c416c84c081b3000c02880d902ca07f417c8315076a0f140a3832f0ce2056443a83350cd9059610181fd028e199206cc20500a2059406c81710c4903661118203040a05c406c4165840a07cc17c800300a20c541db838d02ca084c3128335034e0cbc099814705b21a5446e81bf0c55084e0018051044605920d3c2f90006051c00e867682cb080c17c8315076e0e340a382d90d09014602884b7021a0be4001831302ca13740d384ed03ee138c106832f09c213bc0e383dd019e0edc27383af047202ac272416580a20be40018213066a13ac18a83bd067a05940b9832f09b613bc159881902e21362109c4e303fe13640b88165803a1392028c1fd02ca187c0b28203040a0be4001805104420cbc19a831505f20ed41e281710de200e443a86f480a3059417c800304260cd418a801d076a0f1439c832f00a1084e0b282030d45059610181fd05f2000c189821f042618c40d384ed0e0e0c541de839907821c24055833502ca01d4387421384060814109822104470cbc1e3422182e21baa109c2f90006084a10fc1fd0b16081417c80030b1205c4109c01d08bd084604684e88413053421741f9899a051c25941d98a8218320e8c1d103b107d60a48147094d07ae254814d096d079607b85fc83c703e42e940ab851e02aa0edc32f0a7d07460a381d083b312840a784b683af05c431e41d5828e15420e8c14b093d073e2928033012a16c20e2c14b028e14a20e1c68d0d7506de37b81a10e0906d62ae814f0c7d06ce46b8638835718cc0a78552806b00d40a841a9851e24aa032c28f00c90336066876080b309dc02c41a7834e07f40fd84d8834f137410286e6834b08140f884de83471c6c073c1e70e19014602880e683370e0449441118222249448e419583d61ac20c9c677028e1c620c7c8ed0ccd06260b683d30cb2207434041858e56051c342411982321b6c0c0c1410c71057e0af838e82ff218c21740a981521de40fe850e82fb18640fb861282f707dc46d41798d1607dc336416b8296152a055c0ab00c9012e42d804b100103b607688fd0aad038e16b80e282cf0be448141658e1607f4273415b8f1a07dc3d041578d0e19a20aac6cb03ee1b0a09ec769026500d601a814282670c340c181cb0b3104be36681f70d89017e02f86e080cb0c34032412782b221d2092c215037208ca08fc5210b0104762c681470af90036006871703ce1c1a08cc13f028e18aa088c1471239042e0fe81fb0971041e102875681ff03fc25d81f30cc103fe0f381fd097901e603c81e703e6141a077c0ef0f32080c28940ef83da0e2a059c2790166051c2c140ed8296053c31c40e78e6e21d439d40dd8306069a06bc6a5028e183a051c625019a0f1a035c14b0a8500e601c86a5007201ac36a40398146055401c86c0819b035c06680c901af0cac06b80dd065e1da40bf80d701ba0cbc3b4869f028e036a06ec0dd0de6136419782030dd503760a380dc81bf07cc3a640dd865e193c25c82030c91036e483864881af0cac06b40d9828e192206bc32f0c95035619382a881a70324066c54d029e18b2064c147029614b2063c2df0489030e1db8111075d03060d08850817f0a6c1284083827604e4176810f03020aa2031c0630a32165c3ae828b0b49018e0318763010616b2031c2850b2e09f42cd406180c6018205dc1cf044d02e638781470cd902d638e81e70e1d) (ReplayFast.packedGroup 6 0x27c05cc0b9029e218405c814f003a035c06080910c860ecc0dd863a817302e40608091003a15841d981bb0ab102e60608091000602e206bc0c1012202e61ee8509076d027e0a583de811f1a3c0fb867080d70a44047405d80ba09e42ba405d8ae20a1c302400b80160a3404b806b02e2031c005806b013e050c11e892300b9027e03583ab02a201b401a406b8016027c0bb405b855e231a005c0e500160eac01a400b865e035c0b88335012e050c00580030756016c063400b8626031c060833501ae02e41888187002e04140e083910016046c090806b06be0fd205cc0370171035e060882111b20302044c3c70285016e0448315021e243c1da83c5080e016c08840c981922062069c0d303e607c427c40d3820e144a067c1cb0622010c0ef40cd81b2081406f40c9855e0a9a02fc14100bd02b605681ff120d02be057875503e613da063c3ab003903060728150815b131c33a407583ee01d2005c2dd0496040405680150006004c00583cc817f02fc204405f80be080c0f684d2817f02fc10181ed095502fe25681f30bf102e60e9817105d602fa055c72103ce1c4a054c2f505f20552047c2bb048223d2043c0a903d1021612d878e80eb07f428e406b8322063202ec46707b607c41eb40578f3607cc28f4051840a07c4285401d803a048c0358051003a015c0b7805c80af0074035805700ea0cbc02880850156017606b81fb00b9021600e808700ae01d400181ef062a0edc1ae820d010a051c31086110c3a248430b4085810a1ada043c33500ad021635381a10d5901d6028801d00ea051c30a81e70c2501d635481e70d5501ae001801d00ae0654197821f02621aea02ec5930d510146028801d00ae01b40e281d880af007402b81c500ae007402e814702f9017602b80510ed200740a3861503da186202bc01d00a218342a086af03ee1aa43b481ed0d55007602b801d0a71015e02b801d0119015e00e805d00d6014419787450ed21c3402b874305f2000c03a8315077a0ed419e83c503f61bbc055873d06fe04944724075803a014403587690e1a1cdc00e82f9000610bc18a83b7000b0e34063800480bb0074028805d00d7007438d81ed0e5e014403680e680af0cd400e805100ae01763b488f10e19015e00e871b066a00740f6872e803b017403a801d02e6021417c8003062a051c1da83c500ae0cbc0b780b90c9a24c44754057828e0c4c0b78200803b007417c81bf00b90076035808500ba000c02882f9062a051c00e8769076a0f14348805712620cbc34a4085862601d4042807f00ba023c19a8086811f05cc298408580060144035805d010a0302043c1f70215021617c8147003a0cd43b4805680bb01d4042817300ba05bc06d853080bb014403a808500ba000c043832f02e60be418a808f05f20c5406480cd02de0432064c16f019d023e38780cd0e25021e03a8085062605cc0b7841e810b000c093805d00a2000c042832f05f20c5400e8739019a1cea042c05100d6000c17c8085003a07dc39540858ed2247c384405d866a017403a8173062601fc042405d866a021c001805100d60174042c08503ee14c2043c00300a201ac03a805d02da0cd404281ff01a5017617c8769066a017203ac2f900ea000c18a83b5078a0324043808f028e14ec49881da811f014403580c900ea021c3b4808f065e055c17c8003062a0ed41e28147041a04dc17c8003062a0ed41e283b706ba0594190893102fe02ac32641658d3a1a0c0d0840503f61a64055865082af0be40018315076a0f140a380b9817224c4338408f8006032403a8087065e051c04741378cbe24c432e408f85f20c541da83c5076e0e3416c808f12621a42060c2f902c9023e17c8315076e0e3416c8136810f0cd40644075810e023c03580c9000614c406081b300ea036e0fd80d280eb02ac19a82f9062a0ef41cc8074810f0324047806b05f20144001831302ae021c31e8315065e000c06d80cd0e2604360fd86f481b71c3c067c1fb0de103361da83c5077a0cf40664087865e0be419a80ab062a0edc1da808706ba0f1431787010dfe1bf41068405063e043437c8207019d021e19a832f076e0ef41da835d067a0f14106808702f2036c066c2b3019a0c7a06dc63f0e4e036c39f41798e521d24490874082af03240288003065e0be419a801d0e761ce418a813385660ef41dc833d019b08542af408f819201ac19780510ed20be4001808f0a7e0c940d9817101a60cd40da83c902d5032606680030266052c0a3810b03fe07dc0648531064a05c429b4133819a02140ff81f701a614c406081710365033617c805100d61da400180cd062a0edc1ae8313028e04fc100818902f60de40558157047604cc0fb86290cfe071c48441338cc6068420282a3026605e20c4c65303ee195a0bdc2f9062a0edc1c6817b03ee0b640c2417b85f200740c740cd80a201ac3b48313083e0be4001817b062a0de405583b5010e07dc31b80cd0e59021e1db835d0ed206dc3858405010d05ee17c805d803a017206dc23b038e0b8a066c23b05c6071c391408785461c3c196871280d70334043806b00a2036c0d580db05f2000c18a83b5078a06240f3833502f619e20d5c06d02e2052c06981f10a65036e0ac81ab02e2036a0d5c1ff03e219d2043c06b0006021c0a383250cee079c333418982b2)) (q (ReplayFast.packedGroup 6 0xbe1d58006805b0cbc002c02f005a011400281fb014500b60ff80a3000b001401681ed08b50016016800508ad00be300809e805b027c3008005005a09e4137802f028e079c01981f70f2900be00e804503da00ba019c01d022610c2017c77502261de2016c005028e026421480c1005a07b432a402d828e1a2418a83b5078a00740fb86610c2615bc33881bb065a00ea002c01d005e001401982e1007201ac01f804907ba0ed40a383c5009610c40168612809707dc2144049803a0b8401c806b104500fe0a3808e807300cc002805d028e07dc3344033800a027c0148017027a0b840a385c0800b027c0148005002e04f417085da800b00bc002873503ee1c4a002c01d00920074170800503ee1cb40358730800b09e40fb83dd076e0014214402f803a06ec017842905c200ca017c01d005e017c0dd8039065a00fc0fb824306261b4438780710e1606f41d980b101d500fe19681470077059c218852b037a07dc075866901e609741d94039803a0264017832d0626090c0dd83a30072059c218865b062a0ecc1de8091067a038407982d1055e0aaa01cc02f00be02640a381f70ded00be00e81bb05c20442014c029007200ec3b4814d005d00ee068814d048e10a201cc0d1018100a60688150802f2154011805f00421da403c801700fe00fc01d8039040a00a201dc1610256200401d804b009a013c43b403f825600ec0b0803f1002012c026804f00cd01fe01083c680f31da41998750804300840a28079027604e417680d480f30cac011801d0a7a00863b4802080cf0584059405f81ca05c4050402381ca0284006c00d05ba0934072400d80e620a401180e507c60cc419681cd019e0032011c17307c500360878023049e04b40b1800c8047037c16e823f07c5002600481350836007e0a3805e801b000c033801f1181001e0038023001a011c0068073866a20a2030c3bf0289017e09a84408047008c02f8061029e051c2a940618046017c299814b0c65017e0f385310047008c0068007066a000c02f842f014e0214218405f8046003419a80070006018402f8147016901860a381a280bf02140a380aa80470cbc006c0230019015e2e181ff00e5008e02f805702e2008a02fc0e30159015e02b8425028e115a02bc1ed05ee10a40a381a70e5d008e0c281ed0325001e03c805f000e057c0b884f2800f022c04380790006008c0b981710106034c03f80cd07ba001c0b54041843605341a4402380be022c02b8061003a01040c9811903e6008a045c32f062624340a680bf065a20a202fc05f010f10bc0a384e903e61c6a02fc05f047201840018131011619f40a38086811707cc17b83d50a2e0c5446981c90185017e197808b121a007409a805e8117000c09880ee810f13bc0f9872080f3186c07f4061839a0c4c030832f00f2022c001808707ba0ed41e282f30626082c43a816909d9022e0e68500810f0cd4043408582660f72041c69703e6022a03fc335015d01ce47385c280e30214133826880c703e407e85dc80bb051c214405b80060c52029c0fd0125012604186268083000c1ee403d91e610a2019c1470e5900b6498832100b610ba012c0fd0179006615a82730031008e087821d0a29005609a808300390006084809d064600cc016814d007a220c0968109013a00cc191802d0f0200542df814d007a220c094811700c6062c44583b300920924011883d016e0e4c0cb819d05ee06c41ab88870fa6066c0208025018a0dbc1b880f106720cfc000403d81f603e42bd402d80660c8c3c08015013a04240cd802d00a6017444180cb00c6222c094803d028e16f40f6807301ba16e201ec5b10bae00f429381ed0ed2174a02ec0fd0b62175c29381ed007a1da406b4053805a1e04191803303360274084812d110603f406c82030bad00b63c0803303360274084802d00a604b444180db03fa0362029c033064616fc3c08053028e0cbc45f85e280a700b404e8781002a0c8c2df803303360ecc08485b10b8216dc05c888300c604a419781e70b9216e43b880190306010c05282af05ca0782016c09d0f020c8c2df80330336011c084812d110603f406c85b103e6045401680d6806716fc019819b012a100a019c1470065011e0368150802b01743c040138136011c0b7800b002a039400181030026105a00ac04700e20664172816f0016026c00180e5002a105c02984b0808f01fc00a8199066a0cb41c381dd11d2011c46840b3807e21da04dc33106660eac414803480ff20a404d406f80de01fc11881ac80ff1904198807e8127000c1054033816600cc31c80930bb1039e0898243014203941d2814281c7051c46440df85da0ab205ec2890179036606c84a901fa03dc25740db81b603f407c85d081b717d407b870e81b303e407b84ea81af035c0f1871c81af03f40f240cb81960a6444540638212018c14e888a817303f407b85c48167090c0e740a9885207dc21140998152026407181ac815302641968088813302640d6405d8b06053402e40998132027c118806e81330c4c12180b3013e1d4404f867b003a02a418a83b7071a026447080e481330c4c094809f04860274060876902da028c14e80ad03fe026444640a985e60be405481bb01710036006814702b103062ff81f70e9d01d603a866e81731b3409781ff02da1b0204fc0b9028e) (q (ReplayFast.packedGroup 5 0x1914157800b035200ba005c2810c8a05242ad40038036005c01f8009001602440028003066a0bcc2ee802d00620064052860700ca00ba001c01b007e002400183dd077a0cf4002805300b2217c0dc85db005e0a3c009819e8037005c01f800307ba0ef419e80050146006c00f805302d6173a00fc0a300060f741de833d000a17ac01285dc80370a04104401780de00260038001042e001400b800900020154029808c80130bcc00b801d00120ed41e283bd067a045c0008003000a1cdc22e87390126217c43a891901ea01f4013836302ba04fc0008180802f0cd400e80070036005c004810f076a0f1400f803700761a4c0a9807b041d007e0008216802f00040c24007800e007409a832f0079001e00f80170042001a00dc0010231005e1168034800b066c2c3800500be005a002c01b03ee001400f85a0800b00142c3801b00560eac001800f07ba047c1de833d008601040348023008a08bc42f40458b3e05b42ce40418b0e00141d5800f023e00ac15980408087161c00283ab00060f741da83c5001e047c01589190083167c0b88017877e005a015c1f70035008e05181ff00370004015811d066a047c011819b01a20cbc1d5801b004600241da83c5028e161421782f310ea05a4049401b80120ed41e283bd067a000c1f885950b220bcc48c88750126217c03e80e90035008e00e83ab000b00ac000c00104860f8a000c00104860c4c0114001818200140238001008207cc0e84001865e0834000803a800b18040a84001921e001402183dd02a20014021824306260edc1c6839b0222039c000404384f200fe19a8322800b050c00285ff0012043c01bc21905fd00b6031860a802f031c01f8017013205d200bc03f000a027c036803f013200dc01685b5005a00fc04c809f002e0332016c0a3007e09fc016804307ba0edc1c683bd067a00dc0028245046a00740a38335019210c2016c02d007d010e069803f013e005c4874037814600dc0fd8454806f00fc051809f008600dc022820503d5011601f809f008600dc05180170349010e01f8005013e01b40518855034900fe2df80ed007e005c051805100da015a01fc0a303f6063a01dc459028e109a01cc0610039007e00f832d1052007418983ab0001007e197801e806707dc313402991b22082013c027035e0d1a011c3350001007e0548141003d0026004802310510026004800307ba243a011c335065a000c011805b05ee0f742374023865a00cc011800300b60bd41ee803b03fe00fc01c80290c1100fe01485e8807700a430140398102073411340338006016c17a83dd062618d403a815b0086060c1ba80bb11d1) (ReplayFast.packedGroup 2 0x2220a400180010139000e00180970111000604d800080070cac000c07700060eac0008119002a0f1a001c0050626000c0048039001e00f40eb8032800b001c19b8003803a002401780050006002c003853e801700240068028800b000c003890e800700e40398009066a001401f801b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12835 : (runProg 6 (evenMask 217) (s12835,get4 s12835 0) p12835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h84 h90 h96 h98 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s12835 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6839 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u44 Z2260 44),(R (R u69 Z4188 69) u84 84),Z5296⟩,⟨⟨Z771,(R Z7510 u85 85),Z771,Z771⟩,Z2681,(R u69 Z4664 69),(R Z5391 u90 90)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R u57 Z3032 57),Z4864,(R Z5607 u96 96)⟩,⟨Z1790,Z3739,(R (R Z5085 u84 84) u90 90),Z5773⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u7 Z336 7),(R u7 Z336 7)⟩,Z2428,(R (R u69 Z4272 69) u90 90),(R Z5324 u90 90)⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),Z7585,(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,Z2735,(R Z4738 u96 96),Z5425⟩,⟨Z1381,(R (R Z3233 u61 61) u64 64),Z4901,(R Z5624 u96 96)⟩,⟨Z1879,Z3821,(R Z5156 u84 84),Z5846⟩⟩,⟨⟨⟨Z515,(R Z7059 u77 77),Z515,Z515⟩,(R u121 Z2544 121),(R (R u69 Z4372 69) u96 96),(R (R Z5350 u90 90) u96 96)⟩,⟨⟨Z986,(R (R Z7757 u28 28) u101 101),Z986,Z986⟩,Z2862,(R Z4793 u90 90),Z5453⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3372,(R Z4953 u96 96),(R Z5646 u96 96)⟩,⟨(R (R Z2079 u72 72) u103 103),Z3868,(R Z5203 u90 90),Z6747⟩⟩,⟨⟨⟨Z652,(R (R Z7295 u77 77) u85 85),Z652,Z652⟩,Z2661,(R (R u69 Z4452 69) u96 96),(R Z5373 u90 90)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R u57 Z2946 57),(R Z4830 u96 96),Z5552⟩,⟨(R (R Z1602 u79 79) u96 96),Z3568,(R Z4990 u96 96),Z5697⟩,⟨(R Z2239 u108 108),(R (R u69 Z4072 69) u96 96),(R Z5245 u96 96),(R Z6808 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6850 u101 101),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z2310,(R u69 Z4208 69),Z5306⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z7516 u101 101),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,Z2685,(R u69 Z4688 69),(R Z5399 u90 90)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R u121 Z3048 121),Z4869,(R Z5611 u96 96)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3763,(R (R Z5115 u84 84) u96 96),Z5780⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6937 u70 70),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z2452 u79 79) u103 103),(R (R u69 Z4288 69) u90 90),(R Z5333 u90 90)⟩,⟨⟨Z943,(R Z7612 u101 101),Z943,Z943⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z4771 u96 96),(R Z5433 u96 96)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z3257,(R Z4937 u90 90),(R Z5631 u96 96)⟩,⟨Z1924,Z3829,(R Z5184 u84 84),Z5860⟩⟩,⟨⟨⟨Z546,(R Z7076 u101 101),Z546,Z546⟩,(R (R (R Z2586 u34 34) u54 54) u58 58),(R u69 Z4400 69),(R Z5356 u90 90)⟩,⟨(R Z1044 u5 5),(R (R Z2876 u87 87) u103 103),(R Z4798 u90 90),Z5488⟩,⟨(R u62 (R u30 Z1515 30) 62),Z3390,Z4959,(R Z5651 u96 96)⟩,⟨(R u57 Z2095 57),Z3882,(R Z5207 u90 90),(R Z6766 u77 77)⟩⟩,⟨⟨⟨Z663,(R (R Z7320 u77 77) u85 85),Z663,Z663⟩,Z2665,(R u69 Z4532 69),(R Z5377 u90 90)⟩,⟨(R u7 Z1137 7),(R u121 Z2957 121),(R Z4834 u96 96),(R Z5589 u96 96)⟩,⟨(R u30 Z1608 30),Z3644,(R Z5061 u84 84),Z5740⟩,⟨(R u44 Z2246 44),(R u69 Z4112 69),Z5257,Z6815⟩⟩⟩,⟨⟨⟨⟨Z161,Z6868,Z161,Z161⟩,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R u69 Z4232 69),(R Z5316 u90 90)⟩,⟨⟨Z864,(R Z7569 u85 85),Z864,Z864⟩,Z2698,(R u69 Z4704 69),(R Z5405 u90 90)⟩,⟨(R u30 Z1293 30),(R u121 Z3060 121),Z4874,(R Z5615 u96 96)⟩,⟨(R u44 Z1827 44),Z3780,(R (R Z5123 u84 84) u96 96),Z5788⟩⟩,⟨⟨⟨Z453,(R Z6964 u70 70),Z453,Z453⟩,(R u128 Z2500 128),(R (R u69 Z4304 69) u90 90),(R (R Z5342 u90 90) u96 96)⟩,⟨⟨Z971,(R Z7641 u85 85),Z971,Z971⟩,Z2826,Z4782,(R Z5437 u96 96)⟩,⟨(R u30 Z1449 30),(R u128 (R u126 Z3301 126) 128),(R Z4942 u90 90),(R Z5635 u96 96)⟩,⟨(R u7 Z1987 7),Z3837,(R (R Z5195 u90 90) u96 96),(R Z6717 u70 70)⟩⟩,⟨⟨⟨Z575,(R Z7173 u77 77),Z575,Z575⟩,(R (R Z2608 u118 118) u122 122),(R u69 Z4416 69),(R Z5362 u90 90)⟩,⟨Z1076,(R (R Z2900 u54 54) u64 64),(R Z4813 u96 96),Z5502⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3449,(R Z4981 u96 96),Z5673⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R u69 Z3976 69),(R Z5237 u96 96),(R Z6794 u85 85)⟩⟩,⟨⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R Z7329 u77 77),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,Z2670,(R u69 Z4628 69),(R Z5381 u90 90)⟩,⟨(R u7 Z1148 7),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4838,(R Z5595 u96 96)⟩,⟨(R u98 Z1752 98),Z3651,(R Z5067 u84 84),Z5750⟩,⟨(R u44 Z2250 44),(R (R Z4137 u84 84) u96 96),Z5271,(R Z6820 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u5 5),(R Z6892 u70 70),(R Z269 u5 5),(R Z269 u5 5)⟩,Z2404,(R u69 Z4252 69),(R Z5320 u90 90)⟩,⟨⟨Z882,(R Z7577 u85 85),Z882,Z882⟩,(R Z2714 u84 84),(R u69 Z4724 69),(R Z5411 u90 90)⟩,⟨Z1358,(R (R Z3121 u108 108) u122 122),Z4883,(R Z5619 u96 96)⟩,⟨(R u98 Z1848 98),Z3789,(R Z5135 u84 84),Z5801⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R Z7037 u77 77),(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,(R u57 Z2512 57),(R u69 Z4340 69),(R (R Z5346 u90 90) u96 96)⟩,⟨⟨Z977,(R Z7695 u28 28),Z977,Z977⟩,Z2851,(R Z4787 u90 90),(R Z5441 u96 96)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z3326,(R Z4948 u90 90),(R Z5640 u96 96)⟩,⟨Z2030,Z3860,(R Z5199 u90 90),(R Z6732 u77 77)⟩⟩,⟨⟨⟨Z609,Z7204,Z609,Z609⟩,Z2623,(R (R u69 Z4440 69) u96 96),(R Z5367 u90 90)⟩,⟨Z1082,(R u57 Z2939 57),(R Z4826 u96 96),(R Z5514 u96 96)⟩,⟨Z1560,Z3517,(R Z4986 u96 96),Z5687⟩,⟨Z2207,(R u69 Z4012 69),(R Z5241 u96 96),Z6799⟩⟩,⟨⟨⟨(R u7 Z722 7),Z7490,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2677,(R u69 Z4644 69),(R Z5387 u90 90)⟩,⟨Z1195,(R u57 Z3022 57),Z4848,(R Z5600 u96 96)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z3670,(R (R Z5074 u84 84) u90 90),Z5758⟩,⟨(R u44 Z2255 44),(R (R u69 Z4172 69) u84 84),Z5278,(R Z6829 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6841 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u44 Z2261 44),(R (R u69 Z4192 69) u90 90),Z5297⟩,⟨⟨Z774,(R Z7512 u28 28),Z774,Z774⟩,Z2682,(R u69 Z4676 69),(R Z5396 u90 90)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R u57 Z3033 57),Z4865,(R Z5608 u96 96)⟩,⟨Z1799,Z3752,(R (R Z5086 u84 84) u90 90),Z5774⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6923 u70 70) u77 77),(R u7 Z338 7),(R u7 Z338 7)⟩,Z2439,(R (R u69 Z4276 69) u90 90),(R Z5326 u90 90)⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u90 90),Z7586,(R (R (R Z915 u66 66) u81 81) u90 90),(R (R (R Z915 u66 66) u81 81) u90 90)⟩,(R (R Z2740 u54 54) u61 61),Z4750,Z5429⟩,⟨Z1390,(R (R Z3234 u61 61) u64 64),(R (R Z4908 u84 84) u96 96),(R Z5625 u96 96)⟩,⟨(R Z1893 u5 5),Z3823,(R Z5178 u84 84),Z5852⟩⟩,⟨⟨⟨Z529,(R (R Z7062 u77 77) u101 101),Z529,Z529⟩,Z2560,(R u69 Z4376 69),(R (R Z5351 u90 90) u96 96)⟩,⟨⟨Z989,(R Z7822 u101 101),Z989,Z989⟩,(R Z2872 u103 103),(R Z4794 u90 90),Z5468⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3382,Z4954,(R Z5647 u96 96)⟩,⟨(R (R Z2080 u72 72) u103 103),Z3875,(R Z5204 u90 90),Z6751⟩⟩,⟨⟨⟨Z653,(R Z7298 u77 77),Z653,Z653⟩,Z2662,(R (R u69 Z4460 69) u96 96),(R Z5374 u90 90)⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4831 u96 96),Z5576⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z3611,Z5041,Z5705⟩,⟨(R Z2240 u108 108),(R u69 Z4084 69),(R Z5246 u96 96),Z6809⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6855,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z2316 u46 46) u61 61),(R u69 Z4212 69),Z5307⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z7520,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,Z2686,(R u69 Z4692 69),(R Z5400 u90 90)⟩,⟨Z1235,(R u121 Z3055 121),Z4870,(R Z5612 u96 96)⟩,⟨Z1818,Z3775,(R (R Z5117 u84 84) u96 96),Z5781⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z6940 u70 70) u101 101),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z2453 u79 79) u103 103),(R (R u69 Z4292 69) u90 90),(R Z5334 u90 90)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z7613,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),Z4775,(R Z5434 u96 96)⟩,⟨(R (R Z1445 u84 84) u96 96),(R u128 (R u126 Z3291 126) 128),(R (R Z4939 u90 90) u96 96),(R Z5632 u96 96)⟩,⟨Z1928,Z3830,(R Z5185 u84 84),Z5866⟩⟩,⟨⟨⟨(R u44 Z555 44),Z7079,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u98 Z2589 98),(R u69 Z4404 69),(R Z5357 u90 90)⟩,⟨(R Z1046 u5 5),(R (R Z2877 u87 87) u103 103),Z4799,Z5489⟩,⟨(R u62 (R u30 Z1516 30) 62),Z3427,Z4960,(R Z5652 u96 96)⟩,⟨(R u121 Z2112 121),Z3883,(R Z5209 u96 96),(R Z6772 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z7323 u77 77),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,Z2666,(R u69 Z4536 69),(R Z5378 u90 90)⟩,⟨(R u7 Z1139 7),(R u121 Z2961 121),(R Z4835 u96 96),(R Z5591 u96 96)⟩,⟨(R u1 Z1672 1),Z3645,(R Z5063 u84 84),Z5741⟩,⟨(R u44 Z2247 44),(R (R u69 Z4124 69) u84 84),Z5264,Z6816⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z6887 u70 70),Z163,Z163⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),(R u69 Z4240 69),(R Z5317 u90 90)⟩,⟨⟨Z875,(R Z7571 u85 85),Z875,Z875⟩,Z2700,(R u69 Z4708 69),(R Z5406 u90 90)⟩,⟨(R u30 Z1305 30),Z3071,Z4875,(R Z5616 u96 96)⟩,⟨Z1828,Z3783,(R (R Z5124 u84 84) u96 96),Z5796⟩⟩,⟨⟨⟨Z456,(R (R Z6980 u70 70) u85 85),Z456,Z456⟩,(R (R Z2502 u108 108) u110 110),(R (R u69 Z4308 69) u90 90),(R (R Z5343 u90 90) u96 96)⟩,⟨⟨Z973,(R (R Z7650 u28 28) u85 85),Z973,Z973⟩,Z2827,(R Z4784 u90 90),(R Z5438 u96 96)⟩,⟨Z1461,(R u128 (R u126 Z3302 126) 128),(R Z4943 u90 90),(R Z5636 u96 96)⟩,⟨(R u7 Z1990 7),Z3854,(R Z5196 u90 90),(R Z6718 u70 70)⟩⟩,⟨⟨⟨Z580,(R Z7175 u77 77),Z580,Z580⟩,Z2613,(R u69 Z4420 69),(R Z5363 u90 90)⟩,⟨Z1077,(R (R Z2904 u54 54) u64 64),Z4817,Z5508⟩,⟨Z1553,Z3505,(R Z4982 u96 96),Z5674⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R u69 Z3984 69),(R Z5238 u96 96),Z6795⟩⟩,⟨⟨⟨(R u7 Z716 7),(R (R Z7360 u28 28) u77 77),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2671,(R u69 Z4632 69),(R Z5382 u90 90)⟩,⟨Z1182,(R u57 Z3019 57),Z4840,(R Z5596 u96 96)⟩,⟨(R u98 Z1755 98),Z3661,(R Z5068 u84 84),Z5754⟩,⟨(R u44 Z2252 44),(R (R (R u69 Z4140 69) u84 84) u96 96),Z5272,(R Z6822 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u5 5),(R (R Z6895 u70 70) u101 101),(R Z270 u5 5),(R Z270 u5 5)⟩,Z2407,(R (R u69 Z4260 69) u90 90),(R Z5321 u90 90)⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R Z7578 u28 28),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,(R Z2717 u84 84),(R u69 Z4728 69),(R Z5415 u90 90)⟩,⟨Z1370,Z3211,Z4887,(R Z5621 u96 96)⟩,⟨(R u98 Z1857 98),Z3803,(R Z5136 u84 84),Z5806⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z7053 u77 77),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z2518 57),(R u69 Z4348 69),(R (R Z5347 u90 90) u96 96)⟩,⟨⟨Z980,Z7702,Z980,Z980⟩,Z2852,(R Z4789 u90 90),(R Z5442 u96 96)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z3328,(R Z4949 u90 90),(R Z5642 u96 96)⟩,⟨Z2042,Z3861,(R Z5200 u90 90),Z6733⟩⟩,⟨⟨⟨Z615,(R Z7248 u28 28),Z615,Z615⟩,Z2634,(R (R u69 Z4444 69) u96 96),(R Z5368 u90 90)⟩,⟨(R u30 Z1087 30),(R u57 Z2940 57),(R Z4827 u96 96),(R Z5515 u96 96)⟩,⟨Z1566,Z3524,(R Z4987 u96 96),Z5692⟩,⟨(R Z2236 u108 108),(R u69 Z4016 69),(R Z5242 u96 96),Z6804⟩⟩,⟨⟨⟨(R u7 Z723 7),(R Z7491 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2678,(R u69 Z4652 69),(R Z5388 u90 90)⟩,⟨Z1197,(R u57 Z3029 57),Z4850,(R Z5602 u96 96)⟩,⟨Z1765,Z3708,(R (R (R Z5075 u84 84) u90 90) u96 96),Z5759⟩,⟨(R u44 Z2256 44),(R (R u69 Z4176 69) u84 84),Z5279,Z6834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6843 u28 28),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u44 Z2262 44),(R u69 Z4200 69),Z5300⟩,⟨⟨Z777,Z7513,Z777,Z777⟩,Z2683,(R u69 Z4680 69),(R Z5397 u90 90)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u121 Z3046 121),Z4866,(R Z5609 u96 96)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3753,(R (R Z5087 u84 84) u90 90),Z5776⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z2449 u79 79) u103 103),(R (R u69 Z4280 69) u90 90),(R Z5328 u90 90)⟩,⟨⟨Z917,(R Z7595 u28 28),Z917,Z917⟩,(R (R Z2741 u54 54) u61 61),(R Z4751 u84 84),(R Z5431 u96 96)⟩,⟨Z1430,(R (R Z3235 u61 61) u64 64),(R Z4921 u90 90),(R Z5626 u96 96)⟩,⟨(R Z1894 u5 5),Z3826,(R Z5180 u84 84),Z5854⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z7070 u85 85),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,(R (R (R Z2581 u34 34) u54 54) u58 58),(R u69 Z4380 69),(R Z5353 u90 90)⟩,⟨⟨(R Z992 u28 28),(R Z7841 u101 101),(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2874 u87 87) u103 103),(R Z4796 u90 90),Z5472⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3385,Z4956,(R Z5649 u96 96)⟩,⟨(R (R Z2081 u72 72) u103 103),Z3880,(R Z5205 u90 90),(R Z6758 u101 101)⟩⟩,⟨⟨⟨Z654,(R (R Z7301 u77 77) u101 101),Z654,Z654⟩,Z2663,(R (R u69 Z4464 69) u96 96),(R Z5375 u90 90)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R u121 Z2955 121),(R Z4832 u96 96),Z5586⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z3613,(R (R Z5057 u84 84) u90 90),Z5707⟩,⟨(R u44 Z2243 44),(R u69 Z4096 69),Z5248,Z6811⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6863 u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),(R u69 Z4224 69),(R (R Z5314 u90 90) u96 96)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z7529 u28 28),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,Z2693,(R u69 Z4696 69),(R Z5401 u90 90)⟩,⟨(R u57 Z1239 57),(R u121 Z3058 121),Z4872,(R Z5613 u96 96)⟩,⟨(R u44 Z1823 44),Z3776,(R (R Z5120 u84 84) u96 96),Z5782⟩⟩,⟨⟨⟨Z440,(R Z6948 u70 70),Z440,Z440⟩,Z2454,(R (R u69 Z4296 69) u90 90),(R (R Z5340 u90 90) u96 96)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z7617,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),Z4777,(R Z5435 u96 96)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R u128 (R u126 Z3292 126) 128),(R Z4940 u90 90),(R Z5633 u96 96)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),Z3833,(R Z5190 u84 84),Z5868⟩⟩,⟨⟨⟨(R u44 Z564 44),Z7084,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u98 Z2596 98),(R u69 Z4408 69),(R Z5360 u90 90)⟩,⟨(R Z1047 u5 5),Z2878,(R Z4800 u96 96),Z5493⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3443,(R Z4979 u96 96),Z5654⟩,⟨(R u121 Z2115 121),Z3884,(R Z5235 u96 96),Z6780⟩⟩,⟨⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z7325 u77 77),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,Z2667,(R u69 Z4544 69),(R Z5379 u90 90)⟩,⟨(R u7 Z1143 7),(R u121 Z2962 121),(R Z4836 u96 96),(R Z5592 u96 96)⟩,⟨(R u98 Z1749 98),Z3647,(R Z5064 u84 84),Z5744⟩,⟨(R u44 Z2248 44),(R (R (R u69 Z4128 69) u84 84) u90 90),Z5268,Z6817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R Z6889 u70 70) u85 85),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z2401,(R u69 Z4244 69),(R Z5318 u90 90)⟩,⟨⟨Z877,(R (R Z7572 u85 85) u101 101),Z877,Z877⟩,Z2704,(R u69 Z4712 69),(R Z5407 u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4877,(R Z5617 u96 96)⟩,⟨(R u44 Z1836 44),Z3784,(R (R Z5126 u84 84) u96 96),Z5797⟩⟩,⟨⟨⟨Z459,(R Z6990 u70 70),Z459,Z459⟩,Z2507,(R (R u69 Z4312 69) u90 90),(R (R Z5344 u90 90) u96 96)⟩,⟨⟨Z974,(R Z7659 u85 85),Z974,Z974⟩,Z2830,(R Z4785 u90 90),(R Z5439 u96 96)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u128 (R u126 Z3304 126) 128),(R Z4945 u90 90),(R Z5637 u96 96)⟩,⟨(R u7 Z1992 7),Z3858,(R Z5197 u90 90),(R (R Z6719 u70 70) u85 85)⟩⟩,⟨⟨⟨Z584,(R Z7179 u77 77),Z584,Z584⟩,Z2619,(R (R u69 Z4432 69) u96 96),(R Z5364 u90 90)⟩,⟨(R u30 Z1078 30),(R u128 Z2913 128),Z4819,(R Z5509 u96 96)⟩,⟨Z1554,Z3512,(R Z4984 u96 96),Z5677⟩,⟨Z2189,(R (R u69 Z3988 69) u90 90),(R Z5239 u96 96),(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u7 Z719 7),(R Z7367 u77 77),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2673,(R u69 Z4636 69),(R Z5383 u90 90)⟩,⟨Z1189,(R u57 Z3020 57),Z4842,(R Z5597 u96 96)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z3663,(R Z5070 u84 84),Z5756⟩,⟨(R u44 Z2253 44),(R (R u69 Z4144 69) u84 84),Z5274,(R Z6826 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z6901 u70 70) u77 77),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z2413,(R (R (R u69 Z4264 69) u90 90) u96 96),(R Z5322 u90 90)⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u90 90),Z7579,(R (R (R Z912 u81 81) u84 84) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,(R Z2718 u84 84),(R u69 Z4732 69),(R Z5416 u90 90)⟩,⟨Z1372,Z3231,Z4888,(R Z5622 u96 96)⟩,⟨(R u98 Z1860 98),Z3805,(R Z5144 u84 84),Z5810⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R Z7055 u77 77),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R u121 Z2535 121),(R u69 Z4352 69),(R (R Z5348 u90 90) u96 96)⟩,⟨⟨Z982,(R Z7739 u28 28),Z982,Z982⟩,Z2853,(R Z4790 u90 90),Z5447⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z3335,(R Z4950 u90 90),(R Z5643 u96 96)⟩,⟨Z2044,Z3862,(R Z5201 u90 90),Z6735⟩⟩,⟨⟨⟨(R Z620 u5 5),Z7262,(R Z620 u5 5),(R Z620 u5 5)⟩,Z2635,(R Z4445 u96 96),(R Z5370 u90 90)⟩,⟨Z1088,(R u57 Z2941 57),(R Z4828 u96 96),(R Z5519 u96 96)⟩,⟨Z1574,Z3545,(R Z4988 u96 96),Z5695⟩,⟨(R Z2237 u108 108),(R u69 Z4056 69),(R Z5243 u96 96),(R Z6806 u85 85)⟩⟩,⟨⟨⟨(R u7 Z725 7),Z7499,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2679,(R u69 Z4656 69),(R Z5389 u90 90)⟩,⟨Z1200,(R u57 Z3030 57),Z4859,(R Z5603 u96 96)⟩,⟨Z1787,Z3735,(R (R Z5081 u84 84) u90 90),Z5760⟩,⟨(R u44 Z2258 44),(R (R u69 Z4180 69) u84 84),Z5282,Z6836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6849,(R u1 Z17 1),(R u1 Z17 1)⟩,Z2306,(R (R u69 Z4204 69) u96 96),Z5303⟩,⟨⟨Z797,Z7515,Z797,Z797⟩,Z2684,(R u69 Z4684 69),(R Z5398 u90 90)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R u121 Z3047 121),Z4867,(R Z5610 u96 96)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3756,(R (R Z5102 u84 84) u96 96),Z5777⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z6934 u70 70) u85 85),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z2451 u79 79) u103 103),(R (R u69 Z4284 69) u90 90),(R Z5330 u90 90)⟩,⟨⟨Z926,Z7602,Z926,Z926⟩,(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z4768 u90 90),(R Z5432 u96 96)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R u128 Z3246 128),(R Z4924 u96 96),(R Z5629 u96 96)⟩,⟨(R Z1895 u5 5),Z3828,(R Z5181 u84 84),Z5855⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z7073,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,(R (R Z2582 u54 54) u58 58),(R u69 Z4392 69),(R Z5354 u90 90)⟩,⟨Z1032,(R (R Z2875 u87 87) u103 103),(R Z4797 u90 90),Z5474⟩,⟨(R u62 (R u30 Z1513 30) 62),Z3388,Z4957,(R Z5650 u96 96)⟩,⟨(R u57 Z2089 57),Z3881,(R Z5206 u90 90),(R Z6765 u77 77)⟩⟩,⟨⟨⟨Z657,(R Z7309 u77 77),Z657,Z657⟩,Z2664,(R u69 Z4480 69),(R Z5376 u90 90)⟩,⟨(R u7 Z1132 7),(R u121 Z2956 121),(R Z4833 u96 96),(R Z5588 u96 96)⟩,⟨(R (R Z1605 u79 79) u87 87),Z3620,(R (R Z5060 u84 84) u96 96),Z5738⟩,⟨(R u44 Z2245 44),(R u69 Z4100 69),Z5249,(R Z6812 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R u69 Z4228 69),(R Z5315 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z7530 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2695,(R u69 Z4700 69),(R Z5402 u90 90)⟩,⟨(R u121 Z1274 121),(R u121 Z3059 121),Z4873,(R Z5614 u96 96)⟩,⟨(R u44 Z1826 44),Z3778,(R (R Z5121 u84 84) u96 96),Z5786⟩⟩,⟨⟨⟨Z452,(R Z6957 u70 70),Z452,Z452⟩,(R u44 Z2459 44),(R (R u69 Z4300 69) u90 90),(R (R Z5341 u90 90) u96 96)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z7622 u101 101),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2825,Z4781,(R Z5436 u96 96)⟩,⟨Z1447,(R u128 (R u126 Z3293 126) 128),(R Z4941 u90 90),(R Z5634 u96 96)⟩,⟨(R u7 Z1986 7),Z3835,(R Z5193 u90 90),(R Z6713 u70 70)⟩⟩,⟨⟨⟨Z573,Z7096,Z573,Z573⟩,(R u98 Z2602 98),(R u69 Z4412 69),(R Z5361 u90 90)⟩,⟨(R Z1049 u5 5),(R (R Z2899 u54 54) u64 64),Z4812,Z5498⟩,⟨(R u62 (R u30 Z1519 30) 62),Z3445,(R Z4980 u96 96),Z5671⟩,⟨(R u121 Z2121 121),Z3885,(R Z5236 u96 96),Z6793⟩⟩,⟨⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R Z7326 u77 77) u101 101),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,Z2668,(R u69 Z4620 69),(R Z5380 u90 90)⟩,⟨(R u7 Z1145 7),(R u121 Z2963 121),(R Z4837 u96 96),(R Z5594 u96 96)⟩,⟨(R u98 Z1750 98),Z3649,(R Z5066 u84 84),Z5745⟩,⟨(R u44 Z2249 44),(R (R u69 Z4136 69) u84 84),Z5269,(R Z6818 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z6890 u70 70),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z2402,(R u69 Z4248 69),(R Z5319 u90 90)⟩,⟨⟨Z879,(R Z7575 u85 85),Z879,Z879⟩,Z2706,(R u69 Z4716 69),(R Z5409 u90 90)⟩,⟨Z1341,(R u128 Z3115 128),Z4882,(R Z5618 u96 96)⟩,⟨(R u98 Z1847 98),Z3787,(R Z5132 u84 84),Z5800⟩⟩,⟨⟨⟨Z479,(R (R Z6999 u28 28) u70 70),Z479,Z479⟩,(R u57 Z2509 57),(R u69 Z4316 69),(R (R Z5345 u90 90) u96 96)⟩,⟨⟨Z976,(R Z7672 u85 85),Z976,Z976⟩,Z2836,(R (R Z4786 u90 90) u96 96),(R Z5440 u96 96)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R u128 (R Z3315 u96 96) 128),(R Z4946 u90 90),(R Z5639 u96 96)⟩,⟨(R u7 Z1993 7),Z3859,(R Z5198 u90 90),(R Z6720 u70 70)⟩⟩,⟨⟨⟨(R Z594 u108 108),(R Z7185 u77 77),(R Z594 u108 108),(R Z594 u108 108)⟩,Z2620,(R (R u69 Z4436 69) u96 96),(R Z5366 u90 90)⟩,⟨Z1079,(R u128 Z2924 128),Z4825,(R Z5511 u96 96)⟩,⟨Z1557,Z3515,(R Z4985 u96 96),Z5679⟩,⟨(R u44 Z2198 44),(R u69 Z4004 69),(R Z5240 u96 96),Z6797⟩⟩,⟨⟨⟨(R u7 Z720 7),(R Z7444 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2675,(R u69 Z4640 69),(R Z5384 u90 90)⟩,⟨Z1193,(R u57 Z3021 57),Z4846,(R Z5598 u96 96)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z3668,(R Z5071 u84 84),Z5757⟩,⟨(R u44 Z2254 44),(R (R u69 Z4168 69) u84 84),Z5276,(R Z6828 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z335 7),(R (R Z6919 u70 70) u77 77),(R u7 Z335 7),(R u7 Z335 7)⟩,Z2427,(R (R u69 Z4268 69) u90 90),(R Z5323 u90 90)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z7581,(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,Z2719,(R Z4735 u90 90),Z5419⟩,⟨Z1375,(R (R Z3232 u61 61) u64 64),Z4893,(R Z5623 u96 96)⟩,⟨(R Z1869 u108 108),Z3806,(R Z5153 u84 84),Z5814⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R (R Z7056 u77 77) u85 85),(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,(R u121 Z2538 121),(R u69 Z4364 69),(R (R Z5349 u90 90) u96 96)⟩,⟨⟨Z983,(R Z7749 u28 28),Z983,Z983⟩,Z2856,(R Z4792 u90 90),Z5448⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3359,(R Z4951 u90 90),(R Z5644 u96 96)⟩,⟨Z2070,Z3866,(R Z5202 u90 90),Z6739⟩⟩,⟨⟨⟨(R Z625 u5 5),(R Z7294 u77 77),(R Z625 u5 5),(R Z625 u5 5)⟩,Z2660,(R (R u69 Z4448 69) u96 96),(R Z5372 u90 90)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R u57 Z2945 57),(R Z4829 u96 96),Z5531⟩,⟨Z1592,Z3564,(R Z4989 u96 96),Z5696⟩,⟨(R Z2238 u108 108),(R (R u69 Z4060 69) u90 90),(R Z5244 u96 96),Z6807⟩⟩,⟨⟨⟨Z770,(R Z7501 u85 85),Z770,Z770⟩,Z2680,(R u69 Z4660 69),(R Z5390 u90 90)⟩,⟨Z1203,(R u57 Z3031 57),Z4861,(R Z5605 u96 96)⟩,⟨Z1788,Z3738,(R (R Z5082 u84 84) u90 90),Z5772⟩,⟨(R u44 Z2259 44),(R (R u69 Z4184 69) u84 84),Z5283,Z6837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12835 ok12835)

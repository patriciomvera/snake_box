import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s27852 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527082313574408159256) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 9371981916323250487348) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 828755799051681800) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 1140957193) (lf 9150620972045170425880) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 9150503897146556252218) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 101165807435796) (lf 136904298930391) (lf 136904298930391)) (lf 3195173)) (node (node (lf 119309428007063) (lf 8486529180390187106332) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033730115) (lf 1080989262411497536) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 7674701306558673305632) (lf 7181492323) (lf 7181492323)) (lf 3342697)) (node (node (lf 2617548835) (lf 9150404814656219037748) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8412724223781565628506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 936856486981271620) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 963872580610506763))) (node (node (node (lf 872488965) (lf 837753097870065688) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 918834384642506806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834326425623) (lf 7305793433487435923464) (lf 47834326425623) (lf 47834326425623)) (lf 2040033)) (node (node (lf 12013723795) (lf 810733699129049116) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150611983537613340730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 130854232637460) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 120407060603027) (lf 8855247897879028072492) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778691653) (lf 9150593979034708475980) (lf 6778691653) (lf 6778691653)) (node (lf 15369781444) (lf 909828290805055524) (lf 15369781444) (lf 15369781444)) (lf 3252619)) (node (node (lf 55528894341157) (lf 1026919677798383668) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654084813034) (lf 7674728344649111994430) (lf 139654084813034) (lf 139654084813034)) (lf 136347495432203))) (node (node (node (lf 882795696314450053) (lf 7822338305145354944536) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 62126769446959) (lf 9150548930943806783542) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068439) (lf 738667307118788620) (lf 135804653068439) (lf 135804653068439)) (lf 3293449)) (node (node (lf 10256632912558071889926) (lf 7896044218846057807900) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276699) (lf 963886874261880896) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 7010528442413815775254) (lf 69825498701903) (lf 69825498701903)) (lf 3375437)) (node (node (lf 88521223397517) (lf 963864884029161516) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 9371954912317672259668) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7305766428382346068006) (lf 135805189808295) (lf 135805189808295)) (lf 810733698323546123)) (node (node (lf 8412526040113556504708) (lf 8855392017465150701620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 9372026978707803340900) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7674755370644922777670) (lf 974899) (lf 974899)) (lf 1053962166686400523))) (node (node (node (lf 81000834017446539126980612) (lf 8486466127796380549144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 9372026953419035902006) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 7453178237092054122508) (lf 8120901719) (lf 8120901719)) (lf 3227927)) (node (node (lf 18143619768341) (lf 1144000075715313692) (lf 18143619768341) (lf 18143619768341)) (node (lf 368669) (lf 1144031961552699456) (lf 368669) (lf 368669)) (node (lf 53332287299617) (lf 7674701303260138422298) (lf 53332287299617) (lf 53332287299617)) (lf 3391835)) (node (node (lf 999903581619568790) (lf 8855464070661142249516) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 663623) (lf 8855419057754612645974) (lf 663623) (lf 663623)) (node (lf 991345) (lf 882806693846089776) (lf 991345) (lf 991345)) (lf 981883680853491723)) (node (node (lf 12416589991) (lf 9150566944242804670516) (lf 12416589991) (lf 12416589991)) (node (lf 16107839692) (lf 936823494652624904) (lf 16107839692) (lf 16107839692)) (lf 8523800679) (lf 8043483061248158040088)))) (node (node (node (node (lf 548875) (lf 8264952076524132401176) (lf 548875) (lf 548875)) (node (lf 102266125508770) (lf 9150666023434607001652) (lf 102266125508770) (lf 102266125508770)) (node (lf 1531272257522515988) (lf 855785093397463048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905708208312)) (node (node (lf 2214731785) (lf 9372062965723380514840) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 9371900854828492554298) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622493337) (lf 999887084514967572) (lf 123709622493337) (lf 123709622493337)) (lf 3227943)) (node (node (lf 119309428007049) (lf 8855473069064303984668) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161584323) (lf 1080990361923141696) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7674728328156437577760) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 6644097059) (lf 8264979113515059462196) (lf 6644097059) (lf 6644097059)) (node (lf 129206375243971) (lf 8855464095949909688410) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929839) (lf 936857586492899398) (lf 62129856929839) (lf 62129856929839)) (lf 1053944574500093963))) (node (node (node (lf 1409392645) (lf 9150422813661565763608) (lf 1409392645) (lf 1409392645)) (node (lf 96768634421388) (lf 1008906378532094006) (lf 96768634421388) (lf 96768634421388)) (node (lf 103367511432038939215151126) (lf 8191237149027105013768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 945853788618670227) (lf 8043591149838238384156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136901614297269) (lf 9371981919621785370682) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 909834881834975252) (lf 122610245066955) (lf 122610245066955)) (lf 3309887)) (node (node (lf 14698373275) (lf 819749694476828716) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311491) (lf 8855473095452583051340) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369535652) (lf 7674701308757696561188) (lf 15369535652) (lf 15369535652)) (lf 3449251)) (node (node (lf 12148056227) (lf 1116991671687970868) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082885) (lf 9371999954911015813216) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211025) (lf 7969885257028256448574) (lf 7584211025) (lf 7584211025)) (lf 1053954470104891403))) (node (node (node (lf 581639) (lf 9150503878454858579992) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 9150593966940080570422) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 101164465160204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260685)) (node (node (lf 10268893331) (lf 9150422815860589019164) (lf 10268893331) (lf 10268893331)) (node (lf 104466155454618) (lf 1035944469373550656) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913288357932668993614) (lf 972878684648833046) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3490125)) (node (node (lf 10537353356) (lf 1035922479140831276) (lf 10537353356) (lf 10537353356)) (node (lf 98531217821735768159698950) (lf 8634112170965712289876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 7969930279830390702118) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918820090991050763)) (node (node (lf 10847144907794593103878) (lf 8265105214304626065460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8781587036667273412678) (lf 2023651) (lf 2023651)) (lf 1080987063388209163))) (node (node (node (lf 112711552966797) (lf 8265123213309972791320) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 963872580610555962) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 828753600296828940) (lf 66526963769429) (lf 66526963769429)) (lf 3490073)) (node (node (lf 48930482233367) (lf 8486457122796149047324) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 1053962166686400576) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401054597152) (lf 8781587012478017601562) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211615)) (node (node (lf 53330676293661) (lf 9150638997438796218412) (lf 53330676293661) (lf 53330676293661)) (node (lf 581641) (lf 8855446079352376918102) (lf 581641) (lf 581641)) (node (lf 61030076604459) (lf 972878686393663536) (lf 61030076604459) (lf 61030076604459)) (lf 1053941275965161483)) (node (node (lf 11879620745) (lf 8634085131775761973300) (lf 11879620745) (lf 11879620745)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (lf 7986798647) (lf 8855139800492854706200)))) (node (node (node (node (lf 1204357) (lf 8855247886883911794712) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 14497259730) (lf 936849886690279432) (lf 14497259730) (lf 14497259730)) (lf 1720444884563640382)) (node (node (lf 5436088337) (lf 7895981168451274506268) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 8412697184591615311930) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638552) (lf 972868784883023892) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309867)) (node (node (lf 1269787) (lf 810742495222071340) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1117021358502264896) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7969885240535582031904) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 15235063971) (lf 8855274923874838855732) (lf 15235063971) (lf 15235063971)) (node (lf 128656552321218) (lf 9371981937213971415130) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438324327) (lf 936859785516154954) (lf 69826438324327) (lf 69826438324327)) (lf 117653516058635))) (node (node (node (lf 4630683653) (lf 981868287690801176) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1116992771199598646) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 8191246156226359771144) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 46732801187861) (lf 8633886960198017777692) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 954875276826345536) (lf 12416622745) (lf 12416622745)) (node (lf 122060489244826) (lf 936859778536783892) (lf 122060489244826) (lf 122060489244826)) (lf 3522881)) (node (node (lf 18143888236565) (lf 8412553061706957799468) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 8043744303011894837332) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 855785095410728998) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 11611185285) (lf 9150503893848021368884) (lf 11611185285) (lf 11611185285)) (node (lf 114362968260804) (lf 8634112179761805312100) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792661942320) (lf 8781587032269226901566) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1144030862041055243))) (node (node (node (lf 10201669764) (lf 8412670144302153367576) (lf 10201669764) (lf 10201669764)) (node (lf 3557187619) (lf 8855464076158700388406) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 909804095509004300) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 14429659287) (lf 963856087936139292) (lf 14429659287) (lf 14429659287)) (node (lf 483381) (lf 1144030862041055296) (lf 483381) (lf 483381)) (node (lf 14967070935) (lf 7969930271034297679894) (lf 14967070935) (lf 14967070935)) (lf 3391829)) (node (node (lf 1564833) (lf 1144008871808335916) (lf 1564833) (lf 1564833)) (node (lf 126458200121538) (lf 8855491114249139077204) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121016421) (lf 936849888971980842) (lf 8121016421) (lf 8121016421)) (lf 1035922479140667403)) (node (node (lf 12282290339) (lf 8855401024664405458996) (lf 12282290339) (lf 12282290339)) (node (lf 6510223437) (lf 9372063010803357253738) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 8191327260602071187536) (lf 1859763) (lf 1859763)) (lf 1144046255204073483))) (node (node (node (lf 139275) (lf 8486511163792654336024) (lf 139275) (lf 139275)) (node (lf 101716973740197) (lf 1035930175722225722) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 7969786150348663422988) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 48929945329673) (lf 8265105201110486532124) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 1026943867054456896) (lf 12819325111) (lf 12819325111)) (node (lf 15101272273) (lf 7010555469509138186272) (lf 15101272273) (lf 15101272273)) (lf 3408225)) (node (node (lf 10625756950164750401552) (lf 7527091336166825705524) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 729157) (lf 9371972927815693402198) (lf 729157) (lf 729157)) (node (lf 1630361895557480490) (lf 8191327243009885143088) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918834384642424843)) (node (node (lf 101166882275492) (lf 8486529193584326639668) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698586323) (lf 7674539163777948139528) (lf 14698586323) (lf 14698586323)) (lf 16712130743) (lf 774702703086764056)))) (node (node (node (node (lf 1597587) (lf 819738699360550936) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8412553067204515938358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 7231979435594699227144) (lf 1761367) (lf 1761367)) (lf 2089209)) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 108863999754260) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309873)) (node (node (lf 10537361555) (lf 8264952087519248678956) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1144050653250650176) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 12013887651) (lf 954862082686713908) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 1071971072872398928) (lf 140203907735783) (lf 140203907735783)) (lf 125351036977163))) (node (node (node (lf 13221568645) (lf 1053925882802470936) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8486457137089800208438) (lf 4228243495) (lf 4228243495)) (node (lf 119311441649815) (lf 8191327221019652587528) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 1237015) (lf 6863008536317934354460) (lf 1237015) (lf 1237015)) (node (lf 1116994424628740248) (lf 1053954470104891456) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 828750302432985110) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 1946378261) (lf 9150422824656682041388) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878448541828) (lf 9150566961834990714964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127008828350631) (lf 936849888703545382) (lf 127008828350631) (lf 127008828350631)) (lf 3408255)) (node (node (lf 15369281669) (lf 8265096207105371308084) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 8855491123045232099428) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 7674755369545411149892) (lf 16174948529) (lf 16174948529)) (lf 1080981565829988363))) (node (node (node (lf 614411) (lf 9371900836136794882072) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 8855491097756464660534) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 1071933684510261260) (lf 48934106603545) (lf 48934106603545)) (lf 3195157)) (node (node (lf 118209782145171) (lf 1035913683047809052) (lf 118209782145171) (lf 118209782145171)) (node (lf 532525) (lf 1035945568885194816) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 8191120065332397817882) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 1826971) (lf 8412697176895033917484) (lf 1826971) (lf 1826971)) (node (lf 5973270597) (lf 9372026969911710318676) (lf 5973270597) (lf 5973270597)) (node (lf 991335) (lf 8781505956480817807402) (lf 991335) (lf 991335)) (lf 98960341893131)) (node (node (lf 126456052375714) (lf 8412697181293080428596) (lf 126456052375714) (lf 126456052375714)) (node (lf 101553901350691461298487312) (lf 675614712372822024) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523817079) (lf 6862891440528599253016))) (node (node (node (lf 647179) (lf 8855464059666025971736) (lf 647179) (lf 647179)) (node (lf 12148162724) (lf 1144016568389730362) (lf 12148162724) (lf 12148162724)) (node (lf 8120901657) (lf 1071957875780075532) (lf 8120901657) (lf 8120901657)) (lf 3211553)) (node (node (lf 101715631349911) (lf 8486511165991677591580) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356162593) (lf 1117015860944044096) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 972878685319921696) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 15100813465) (lf 8412535051706494795828) (lf 15100813465) (lf 15100813465)) (node (lf 5973352457) (lf 9150639020528540401750) (lf 5973352457) (lf 5973352457)) (node (lf 130857656139978) (lf 936853188446388286) (lf 130857656139978) (lf 130857656139978)) (lf 102258876825607)) (node (node (lf 101166882259080) (lf 9371972909123995729972) (lf 101166882259080) (lf 101166882259080)) (node (lf 14430134467) (lf 7674566185375712411656) (lf 14430134467) (lf 14430134467)) (lf 16577781975) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 286725) (lf 7822230218754297856024) (lf 286725) (lf 286725)) (node (lf 129204227498147) (lf 8855491096656953032756) (lf 129204227498147) (lf 129204227498147)) (node (lf 46734814781461) (lf 7010528434717234380808) (lf 46734814781461) (lf 46734814781461)) (lf 206716307161176)) (node (node (lf 2214731789) (lf 9150638986443679940632) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 9371864826031473524794) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509721) (lf 855771894291628052) (lf 123709622509721) (lf 123709622509721)) (lf 3227941)) (node (node (lf 101715631349897) (lf 8855464061865049227292) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 1117018059967332416) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 7969849211738563002400) (lf 7181459491) (lf 7181459491)) (lf 3359083)) (node (node (lf 2885984291) (lf 9371765743541136310324) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 972885284000301124) (lf 1957999) (lf 1957999)) (lf 981886979388424203))) (node (node (node (lf 1409359877) (lf 7896044216647034552344) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 954863182198341686) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 7453367386077380771848) (lf 52232641372183) (lf 52232641372183)) (lf 1974497)) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371972912422530613306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 882809985133166612) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424567)) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781412) (lf 936849888569327652) (lf 15369781412) (lf 15369781412)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 1035926877187342388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495239061920104516) (lf 9371981940512506298464) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 139654084813030) (lf 7969876249829001691198) (lf 139654084813030) (lf 139654084813030)) (lf 139646432968715))) (node (node (node (lf 73735) (lf 8265060162915189489688) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 9371909859828724056118) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804116066455) (lf 747674506507747340) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 10256777027746147745798) (lf 8264979100320919928860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 981901273039798336) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 855785094336987158) (lf 52232909938767) (lf 52232909938767)) (lf 3391821)) (node (node (lf 87971467575436) (lf 981879282807078956) (lf 87971467575436) (lf 87971467575436)) (node (lf 5839052867) (lf 8855464092651374805076) (lf 5839052867) (lf 5839052867)) (node (lf 1108016365720846534) (lf 7674701309857208188966) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837755296490422279)) (node (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 8191264204709729747014) (lf 811091) (lf 811091)) (lf 1080983764853276683))) (node (node (node (lf 95118293049477) (lf 8855401009271242670104) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 9372062982216054931510) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 7674539165976971395084) (lf 5973401625) (lf 5973401625)) (lf 3277079)) (node (node (lf 13745439023113) (lf 9150503880653881835548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1008926169741606976) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7674728324857902694426) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440987)) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 9150566962934502342742) (lf 5436399625) (lf 5436399625)) (node (lf 1621361844068073572) (lf 891813893100847152) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 1026919677798285323)) (node (node (lf 11879637129) (lf 9371927873127721943092) (lf 11879637129) (lf 11879637129)) (node (lf 131956429430988) (lf 972852292208459784) (lf 131956429430988) (lf 131956429430988)) (lf 8523800663) (lf 8264843990133075312664)))) (node (node (node (node (lf 286739) (lf 8412526029114077249560) (lf 286739) (lf 286739)) (node (lf 128654404575394) (lf 9372026952319524274228) (lf 128654404575394) (lf 128654404575394)) (node (lf 1531272257522401300) (lf 882806691161735176) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2089087)) (node (node (lf 3288473609) (lf 6641602571436743295004) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 8855401027962940342330) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026649) (lf 936838887815544852) (lf 136903762026649) (lf 136903762026649)) (lf 3260711)) (node (node (lf 828750302635278472) (lf 9150666010240467468316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235326147) (lf 1117019159478976576) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 7969876233336327274528) (lf 15369789603) (lf 15369789603)) (lf 3506539)) (node (node (lf 11208532131) (lf 8412553066105004310580) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 9150612001129799385178) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574823) (lf 972886383511928902) (lf 69826572574823) (lf 69826572574823)) (lf 1080966172666970123))) (node (node (node (lf 2483134469) (lf 9371783742546483036184) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1026920777310011446) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215052822) (lf 7453376393276635529224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675)) (node (node (lf 29139004497941) (lf 8264952078723155656732) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 9150639005135377612858) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 936856480001851412) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 120409073868947) (lf 9371765739143089799212) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182403) (lf 9150666036628746534988) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7969930278730879074340) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 15369281699) (lf 1144013269854847028) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210993) (lf 8781541996272953114686) (lf 7584210993) (lf 7584210993)) (lf 1080976068271767563))) (node (node (node (lf 1122313) (lf 7896161310237346398232) (lf 1122313) (lf 1122313)) (node (lf 16107577516) (lf 9371954895824997842998) (lf 16107577516) (lf 16107577516)) (node (lf 9076770979996205891734) (lf 855760899175251980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 100615582834835) (lf 9371783744745506291740) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155389082) (lf 1053958868151468096) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025195735) (lf 999900282413105174) (lf 123710025195735) (lf 123710025195735)) (lf 3178833)) (node (node (lf 10738704524) (lf 1053936877918748716) (lf 10738704524) (lf 10738704524)) (node (lf 127008023044291) (lf 8855473099850629562452) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 8781650069469870669862) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026906483658555403)) (node (node (lf 10847144912192639614982) (lf 8412679166894570913844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 9372026979807314968678) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 8191327255104513048646) (lf 2023635) (lf 2023635)) (lf 1144037459110920203))) (node (node (node (lf 94568470126724) (lf 9150566928849641881624) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187605) (lf 981886979388473402) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 828755799320117260) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 48929945346057) (lf 8855392004271011168284) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956087) (lf 1080983764853276736) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 828753601639006240) (lf 123710025179345) (lf 123710025179345)) (lf 3318163)) (node (node (lf 53328528744465) (lf 9150666019036560490540) (lf 53328528744465) (lf 53328528744465)) (node (lf 5973352517) (lf 9150593984532266614870) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545429098570) (lf 999900284157935664) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1080962874132037643)) (node (node (lf 12416491657) (lf 8855446060660679245876) (lf 12416491657) (lf 12416491657)) (node (lf 6107603027) (lf 828747002958528520) (lf 6107603027) (lf 6107603027)) (lf 7986667575) (lf 9150287705672744402968)))) (node (node (node (node (lf 1335429) (lf 9150395792063801491480) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7896044233139708969014) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708356) (lf 972878683709308936) (lf 118761551708356) (lf 118761551708356)) (lf 1720444884563509310)) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 9150566947541339553850) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150593986187843240088) (lf 936845484885409812) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3178801)) (node (node (lf 10404224881745549475850) (lf 7822230229749414133804) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161633475) (lf 1144042956669141056) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7969930276531855818784) (lf 15772442819) (lf 15772442819)) (lf 3342703)) (node (node (lf 11476983971) (lf 9150422829054728552500) (lf 11476983971) (lf 11476983971)) (node (lf 128657491853515) (lf 9150666044325327929434) (lf 128657491853515) (lf 128657491853515)) (node (lf 110620845065368920025317422) (lf 972888582535184458) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 119852807749643))) (node (node (node (lf 4630814725) (lf 1008889885857677336) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1144014369366474806) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 7674755336560062316552) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 8855247889082935050268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 963882476215304256) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 999910174259494932) (lf 122060489179290) (lf 122060489179290)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8486340038001930223660) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365639) (lf 882806693175001126) (lf 61029808365639) (lf 61029808365639)) (lf 3416479)) (node (node (lf 15369347237) (lf 9371864822732938641460) (lf 15369347237) (lf 15369347237)) (node (lf 114362968260748) (lf 8855473108646722584676) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194321) (lf 8191327250706466537534) (lf 16175194321) (lf 16175194321)) (lf 1008923970718318603))) (node (node (node (lf 106507) (lf 8486457120597125791768) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 9371972910223507357750) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 936825693675880460) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 118209782161559) (lf 981870486714056732) (lf 118209782161559) (lf 118209782161559)) (node (lf 483373) (lf 981902372551442496) (lf 483373) (lf 483373)) (node (lf 17114587355) (lf 6272613645666841002010) (lf 17114587355) (lf 17114587355)) (lf 3424597)) (node (node (lf 1826977) (lf 8265096202707324796972) (lf 1826977) (lf 1826977)) (node (lf 15436792007) (lf 9150639019429028773972) (lf 15436792007) (lf 15436792007)) (node (lf 843877) (lf 972878685991010346) (lf 843877) (lf 843877)) (lf 1144008871808172043)) (node (node (lf 15503515811) (lf 9150548929844295155764) (lf 15503515811) (lf 15503515811)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 8781623070961850581072) (lf 1728691) (lf 1728691)) (lf 6346382606463792283672))) (node (node (node (lf 385041) (lf 8855446045267516456984) (lf 385041) (lf 385041)) (node (lf 101167217918116) (lf 1053944574500143162) (lf 101167217918116) (lf 101167217918116)) (node (lf 8120967257) (lf 891813890684928012) (lf 8120967257) (lf 8120967257)) (lf 3293467)) (node (node (lf 48930482233353) (lf 8265123215508996046876) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866551) (lf 1035951066443415616) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622460577) (lf 882806692772347936) (lf 123709622460577) (lf 123709622460577)) (lf 3440993)) (node (node (lf 10625756967207516176400) (lf 7822239241346715402292) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5973254153) (lf 8855473100950141190230) (lf 5973254153) (lf 5973254153)) (node (lf 13355938164155175485482) (lf 8781623053369664536624) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008906378532012043)) (node (node (lf 96768164659336) (lf 8634103146174271488052) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916739) (lf 828750301493461000) (lf 14295916739) (lf 14295916739)) (lf 17114783975) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597603) (lf 7822239225953552613400) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 8486340043499488362550) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 7305766411889671651336) (lf 52232775721031) (lf 52232775721031)) (lf 2089201)) (node (node (lf 1812127763) (lf 9371720694350722990108) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9371954898024021098554) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 114361557975060) (lf 1794139) (lf 1794139)) (lf 3326257)) (node (node (lf 12550643867) (lf 8412526040109193527340) (lf 12550643867) (lf 12550643867)) (node (lf 55531042021443) (lf 8855392030659290234956) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778560549) (lf 828755800930730020) (lf 6778560549) (lf 6778560549)) (lf 3391859)) (node (node (lf 15235113123) (lf 963869282075672628) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 999917876880851032) (lf 140203773485287) (lf 140203773485287)) (lf 126450682822667))) (node (node (node (lf 11074117765) (lf 1080947480969347096) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 675616911396077580) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 30238247673875) (lf 819740898383806492) (lf 30238247673875) (lf 30238247673875)) (node (lf 1531963) (lf 1080976068271767616) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7010483406417541988374) (lf 53332690034775) (lf 53332690034775)) (lf 3195211)) (node (node (lf 18143888187405) (lf 9371783753541599313964) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 8412724220483030745172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941383) (lf 972878685722574886) (lf 135805726941383) (lf 135805726941383)) (lf 3441023)) (node (node (lf 99517413499013) (lf 8412670159695316156468) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465223) (lf 9150639028225121796196) (lf 5436465223) (lf 5436465223)) (node (lf 132507124760752) (lf 7969930296323065118788) (lf 132507124760752) (lf 132507124760752)) (lf 1144031961552699403))) (node (node (node (lf 1155085) (lf 8043744270026546003992) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 9150639002936354357302) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 828744804203675660) (lf 6510288983) (lf 6510288983)) (lf 3227925)) (node (node (lf 14429905047) (lf 1053928081825726492) (lf 14429905047) (lf 14429905047)) (node (lf 532509) (lf 1053959967663112256) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 7674638252865355120666) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 1564823) (lf 8412724198492798189612) (lf 1564823) (lf 1564823)) (node (lf 581701) (lf 9372062998708729348180) (lf 581701) (lf 581701)) (node (lf 8121098341) (lf 7969876238833885413418) (lf 8121098341) (lf 8121098341)) (lf 918833285130780683)) (node (node (lf 11879637157) (lf 8486484157588052852788) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353741) (lf 720650709317615624) (lf 132506252353741) (lf 132506252353741)) (lf 8121147495) (lf 702645109048705048))) (node (node (node (lf 385031) (lf 9150611964845915668504) (lf 385031) (lf 385031)) (node (lf 12349513892) (lf 7822338323837052616762) (lf 12349513892) (lf 12349513892)) (node (lf 123709622509781) (lf 720658405899026452) (lf 123709622509781) (lf 123709622509781)) (lf 3244321)) (node (node (lf 119307817394327) (lf 8855446047466539712540) (lf 119307817394327) (lf 119307817394327)) (node (lf 1441187619047604256) (lf 1144037459110920256) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 999900283084193824) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 123705863938201) (lf 8486322028001467220020) (lf 123705863938201) (lf 123705863938201)) (node (lf 663561) (lf 9150666042126304673878) (lf 663561) (lf 663561)) (node (lf 130857656139946) (lf 972881985465417790) (lf 130857656139946) (lf 130857656139946)) (lf 102258876825611)) (node (node (lf 1400875) (lf 8634112153373526245428) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 7969714090555602108424) (lf 14430134419) (lf 14430134419)) (lf 16577781943) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 155659) (lf 7896017195049270280216) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 9150639001836842729524) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 7969759126551875895304) (lf 48933972254741) (lf 48933972254741)) (lf 16712130745)) (node (node (lf 3288473613) (lf 9150666008041444212760) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 8265096210403906191418) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043033) (lf 936836688792256532) (lf 136903762043033) (lf 136903762043033)) (lf 3309861)) (node (node (lf 119307817394313) (lf 9150611967044938924060) (lf 119307817394313) (lf 119307817394313)) (node (lf 13356277955) (lf 1144039658134208576) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8191210140623480274976) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 2886000675) (lf 837768491032854580) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 8855446081551400173658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 999906881764573252) (lf 62129856929895) (lf 62129856929895)) (lf 1026922976333217803))) (node (node (node (lf 2483101701) (lf 8043618169236979400728) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470540) (lf 963870381587300406) (lf 96768634470540) (lf 96768634470540)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495)) (lf 139654621692128)) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 8855473085556978401338) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 936853181466918932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522871)) (node (node (lf 12550627475) (lf 9371756731943835041836) (lf 12550627475) (lf 12550627475)) (node (lf 55530505150469) (lf 9150611993433217990732) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909249589412) (lf 972878685588357156) (lf 125909249589412) (lf 125909249589412)) (lf 3408249)) (node (node (lf 10773348927598900822020) (lf 1053941275965259828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495239061920104460) (lf 8855491120846208843872) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 139654017663206) (lf 8781532989073698357310) (lf 139654017663206) (lf 139654017663206)) (lf 981896874993221643))) (node (node (node (lf 188423) (lf 8412634115505134338072) (lf 188423) (lf 188423)) (node (lf 11216124826914795126800) (lf 9150566945342316298294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 765688905285664780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 10256777044238889312262) (lf 8412553052910864777244) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 102816351084699) (lf 1008922871206674496) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 891813891356016662) (lf 69825364451415) (lf 69825364451415)) (lf 3440973)) (node (node (lf 10738704538) (lf 1008900880973955116) (lf 10738704538) (lf 10738704538)) (node (lf 5839118407) (lf 9150611997831264501844) (lf 5839118407) (lf 5839118407)) (node (lf 1108016365720846502) (lf 8781505954281794551846) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 837755296490422283)) (node (node (lf 30239724199971) (lf 9371900851529957670964) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7969930297422576746566) (lf 679987) (lf 679987)) (lf 1144034160575987723))) (node (node (node (lf 112710479093893) (lf 9150548914451132366872) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 918836583665762362) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 8781343810401557757964) (lf 66526426882073) (lf 66526426882073)) (lf 3293463)) (node (node (lf 48929945346069) (lf 8043735265026314502172) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244535) (lf 1026940568519524416) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315872) (lf 7674755346455666966554) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473755)) (node (node (lf 35736342732825) (lf 8855473077860397006892) (lf 35736342732825) (lf 35736342732825)) (node (lf 729159) (lf 8412724221582542372950) (lf 729159) (lf 729159)) (node (lf 1925227) (lf 909828291610361904) (lf 1925227) (lf 1925227)) (lf 1035926877187244043)) (node (node (lf 12416508041) (lf 8412724202890844700724) (lf 12416508041) (lf 12416508041)) (node (lf 16107962577) (lf 5903633718300100444168) (lf 16107962577) (lf 16107962577)) (lf 8523800631) (lf 8412417942723020161048)))) (node (node (node (node (lf 548899) (lf 8486313005409049673752) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 9372062981116543303732) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311307530437) (lf 891813890416492552) (lf 119311307530437) (lf 119311307530437)) (lf 69826438225983)) (node (node (lf 5435957257) (lf 6862963500321660567580) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 9150548933142830039098) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930329) (lf 101166210138132) (lf 136904298930329) (lf 136904298930329)) (lf 3309863)) (node (node (lf 972878685320454294) (lf 6715425585324827770924) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13624729795) (lf 1144040757645852736) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 8191237162221244547104) (lf 15772475619) (lf 15772475619)) (lf 3244399)) (node (node (lf 11476967587) (lf 8486340042399976734772) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 9371972930014716657754) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574799) (lf 999907981276201030) (lf 69826572574799) (lf 69826572574799)) (lf 1144016568389681163))) (node (node (node (lf 4630618117) (lf 954846689523925016) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1035927976698970166) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 7674737322161552801800) (lf 122610110882003) (lf 122610110882003)) (lf 3293443)) (node (node (lf 46731190542357) (lf 8412526031313100505116) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 936857579513495572) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 981886983818403986) (lf 837764092986343468) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377247941) (lf 9372026965513663807564) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 828755801064947750) (lf 7449927751) (lf 7449927751)) (lf 3539321)) (node (node (lf 125905692565667) (lf 8412634130898297126964) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 9372026976508780085344) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 7969930293024530235454) (lf 62129856716849) (lf 62129856716849)) (lf 1144026463994478603))) (node (node (node (lf 9739988966106397196292) (lf 8043735262827291246616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 882782497342128140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 118207768879251) (lf 918820090991345692) (lf 118207768879251) (lf 118207768879251)) (node (lf 102816283967642) (lf 1080980466318344256) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 1071957876451164182) (lf 15101321435) (lf 15101321435)) (lf 3342673)) (node (node (lf 1319067) (lf 1080958476085624876) (lf 1319067) (lf 1319067)) (node (lf 14362927298) (lf 9150621005030519259220) (lf 14362927298) (lf 14362927298)) (node (lf 9076870067985174806694) (lf 828759099868315690) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810742494416699403)) (node (node (lf 10847144912193109417990) (lf 8486466143189543338036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 8781650087062056714310) (lf 2023603) (lf 2023603)) (lf 1080989262411497483))) (node (node (node (lf 112160656171140) (lf 9371927857734559154200) (lf 112160656171140) (lf 112160656171140)) (node (lf 3557072917) (lf 1008908577555349562) (lf 3557072917) (lf 3557072917)) (node (lf 8120901717) (lf 7969759128750899150860) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 18143619751945) (lf 9150539909450900865052) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 1117012562409111616) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 7010510433512864399392) (lf 15101321433) (lf 15101321433)) (lf 3342687)) (node (node (lf 53330676293657) (lf 6863008549512073887796) (lf 53330676293657) (lf 53330676293657)) (node (lf 663621) (lf 8855464093750886432854) (lf 663621) (lf 663621)) (node (lf 1630363545429098538) (lf 1071957878195994672) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116991671687872523)) (node (node (lf 12416589961) (lf 9150593965840568942644) (lf 12416589961) (lf 12416589961)) (node (lf 6107619411) (lf 7231817306008113594376) (lf 6107619411) (lf 6107619411)) (lf 16712130791) (lf 9371648634557661675544)))) (node (node (node (node (lf 1597573) (lf 9371756720948718764056) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8043618185729653817398) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295908548) (lf 999900281473581064) (lf 14295908548) (lf 14295908548)) (lf 17114587327)) (node (node (lf 1204243) (lf 8486276978811053899804) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8412724206189379584058) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962530456) (lf 104465953177620) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3211569)) (node (node (lf 10404368996933625331722) (lf 7896017206044386557996) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15235375299) (lf 1117024657037197376) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 8191291205416773091360) (lf 15772442787) (lf 15772442787)) (lf 3375473)) (node (node (lf 12013854883) (lf 9371783757939645825076) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995074) (lf 9372026973210245202010) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 110621361578709332299202606) (lf 972891881070067792) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 123151745286151))) (node (node (node (lf 9463472261) (lf 1026904284635594776) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 7969930263337716285448) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 9150395794262824747036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614280857) (lf 1008918473160097856) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410617757850) (lf 972891874627551252) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)) (node (node (lf 2214830107) (lf 8633913990591875072044) (lf 2214830107) (lf 2214830107)) (node (lf 1026937276964839618) (lf 8412679184486756958292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 12148056197) (lf 7896161325630509187124) (lf 12148056197) (lf 12148056197)) (node (lf 112713499443340) (lf 9150621013826612281444) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194289) (lf 7674737355146901635140) (lf 16175194289) (lf 16175194289)) (lf 1026938369496236043))) (node (node (node (lf 221195) (lf 8855392002071987912728) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 8855473083357955145782) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 972854491231715340) (lf 5973401685) (lf 5973401685)) (lf 3293455)) (node (node (lf 12282159251) (lf 1008892084880932892) (lf 12282159251) (lf 12282159251)) (node (lf 483357) (lf 1008923970718318656) (lf 483357) (lf 483357)) (node (lf 17114587351) (lf 828753601236353050) (lf 17114587351) (lf 17114587351)) (lf 3473749)) (node (node (lf 1269911) (lf 9150539918246993887276) (lf 1269911) (lf 1269911)) (node (lf 126458200121538) (lf 9371999948313946046548) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121098343) (lf 1071957877793341482) (lf 8121098343) (lf 8121098343)) (lf 819754091852234763)) (node (node (lf 15503646887) (lf 9371909858729212428340) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192781) (lf 630578715964833800) (lf 62128917192781) (lf 62128917192781)) (lf 135255098540210) (lf 6641530511643681980440))) (node (node (node (lf 647185) (lf 9150593950447406153752) (lf 647185) (lf 647185)) (node (lf 12349513906) (lf 1080966172667019322) (lf 12349513906) (lf 12349513906)) (node (lf 6510288921) (lf 936849886958714892) (lf 6510288921) (lf 6510288921)) (lf 3326235)) (node (node (lf 10330573015638421454856) (lf 8486484144393913319452) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325179) (lf 1053965465221333056) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 891813892027105312) (lf 15101272225) (lf 15101272225)) (lf 3490145)) (node (node (lf 10805813401) (lf 7896026217641687826484) (lf 10805813401) (lf 10805813401)) (node (lf 565257) (lf 9371981935014948159574) (lf 565257) (lf 565257)) (node (lf 131407411765419) (lf 882809992917844030) (lf 131407411765419) (lf 131407411765419)) (lf 1053942375476805643)) (node (node (lf 101166211170440) (lf 8855464075059188760628) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916691) (lf 7010483398720960593928) (lf 14295916691) (lf 14295916691)) (lf 17114783959) (lf 8264916047727113371672)))) (node (node (node (node (lf 106663500726404) (lf 8412535036313332006936) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292621) (lf 9150422830154240180278) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 7674701293364533772296) (lf 52232775720983) (lf 52232775720983)) (lf 2089185)) (node (node (lf 5570224147) (lf 6715425576528734748700) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 8486529196882861523002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 118759604551700) (lf 52232909905947) (lf 52232909905947)) (lf 3506485)) (node (node (lf 14698127515) (lf 8486313016404165951532) (lf 14698127515) (lf 14698127515)) (node (lf 5704884293) (lf 9150539935839179931724) (lf 5704884293) (lf 5704884293)) (node (lf 1603336999258325028) (lf 7969759141945038684196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 981883680853590068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9371972933313251541088) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374758) (lf 1071978769453793374) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 128649974513675))) (node (node (node (lf 13221601413) (lf 1116976278525181976) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 9371900852629469298742) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 693631310173995020) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 47830433718291) (lf 7822239228152575868956) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638576050203) (lf 1117004865827602496) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 7969714098252183502870) (lf 69825498701915) (lf 69825498701915)) (lf 3260747)) (node (node (lf 2214830101) (lf 918828887084367916) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172895966150788) (lf 8486511196778003169364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 999900283486847014) (lf 135805726941351) (lf 135805726941351)) (lf 3473791)) (node (node (lf 125906229502117) (lf 8486457135990288580660) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 9371999957110039068772) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 8191291225207982391364) (lf 974947) (lf 974947)) (lf 1008926169741606923))) (node (node (node (lf 80999653353768227677749252) (lf 8265105198911463276568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 9371999931821271629878) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 6272586616372495335436) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 963870386017198226) (lf 1080949679992602652) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 434221) (lf 1080981565829988416) (lf 434221) (lf 434221)) (node (lf 53332690018337) (lf 936849887898239002) (lf 53332690018337) (lf 53332690018337)) (lf 3490135)) (node (node (lf 1826967) (lf 9150593961442522431532) (lf 1826967) (lf 1826967)) (node (lf 4765294601) (lf 8412697199984778100822) (lf 4765294601) (lf 4765294601)) (node (lf 925797) (lf 7969885246033140170794) (lf 925797) (lf 925797)) (lf 954862082686615563)) (node (node (lf 12416508069) (lf 8634058110177997701172) (lf 12416508069) (lf 12416508069)) (node (lf 131956429430988) (lf 101164196724744) (lf 131956429430988) (lf 131956429430988)) (lf 8121147479) (lf 7822122132363240767512))) (node (node (node (lf 647215) (lf 9371972893730832941080) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 8265060181606887161914) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 101165136265236) (lf 136903762043093) (lf 136903762043093)) (lf 3277089)) (node (node (lf 101715094462601) (lf 9150593952646429409308) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 1035953265466703936) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1071957877122252832) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 123156108116120) (lf 8633895980591412068404) (lf 123156108116120) (lf 123156108116120)) (node (lf 729097) (lf 9372026971011221946454) (lf 729097) (lf 729097)) (node (lf 130857655943338) (lf 1071961177267748926) (lf 130857655943338) (lf 130857655943338)) (lf 918836583665713163)) (node (node (lf 58827831877675) (lf 8855473082258443518004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 828752500516749320) (lf 14698569923) (lf 14698569923)) (lf 16577650871) (lf 6862999526919656341528))))) (node (node (node (node (node (lf 286731) (lf 8043591147639215128600) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 9371999930721760002100) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522516036) (lf 828759097586614280) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16711884985)) (node (node (lf 5435957261) (lf 9372026936926361485336) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 9150539925943575281722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 972865486348091412) (lf 136904298930389) (lf 136904298930389)) (lf 3211559)) (node (node (lf 119309428072601) (lf 9371972895929856196636) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624713411) (lf 1053968763756265536) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 8781505950983259668512) (lf 15772459235) (lf 15772459235)) (lf 3441003)) (node (node (lf 3422871587) (lf 8043618184630142189620) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574827) (lf 1071964475802632260) (lf 69826572574827) (lf 69826572574827)) (lf 1035930175722176523))) (node (node (node (lf 4630585349) (lf 8264979098121896673304) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 981884780365217846) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151174) (lf 7969876220142187741192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 14161240211) (lf 7896017197248293535772) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 9150620990736868098106) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 972881979022753812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391803)) (node (node (lf 14698111123) (lf 6863008545114027376684) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289283) (lf 9371972922318135263308) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909249589412) (lf 1071957877390688292) (lf 125909249589412) (lf 125909249589412)) (lf 3424633)) (node (node (lf 11611185315) (lf 1080962874132135988) (lf 11611185315) (lf 11611185315)) (node (lf 1495237412451287052) (lf 9150639026026098540640) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7674737351848366751806) (lf 1974385) (lf 1974385)) (lf 1008918473160097803))) (node (node (node (lf 319495) (lf 8855355973274968883224) (lf 319495) (lf 319495)) (node (lf 11216124835161333678096) (lf 8412724203990356328502) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8191327264458147414166) (lf 792710503452540940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 10256777044238822162438) (lf 8486340029205837201436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454634) (lf 1026937269984591936) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393756520526) (lf 936849887629803542) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3457357)) (node (node (lf 87971467575436) (lf 1026915279751872556) (lf 87971467575436) (lf 87971467575436)) (node (lf 6912925767) (lf 9371972926716181774420) (lf 6912925767) (lf 6912925767)) (node (lf 1071983720075411622) (lf 8191246172719034187814) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85766202163211)) (node (node (lf 10846928735012479320070) (lf 8043744285419708792884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 9371999958209550696550) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 8191291226307494019142) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053965465221333003))) (node (node (node (lf 112711552835717) (lf 9371909843336049639448) (lf 112711552835717) (lf 112711552835717)) (node (lf 6863008549520194945170) (lf 954865381221597242) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288981) (lf 7969732107153134878732) (lf 6510288981) (lf 6510288981)) (lf 3326231)) (node (node (lf 18143619768329) (lf 8412670146501176623132) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956091) (lf 1035947767908483136) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 7969930273233320935450) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 53328528777241) (lf 9150620983040286703660) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973270537) (lf 8486511197877514797142) (lf 5973270537) (lf 5973270537)) (node (lf 61030076801099) (lf 936849889374634032) (lf 61030076801099) (lf 61030076801099)) (lf 1053941275965161479)) (node (node (lf 12416589989) (lf 8486511179185817124916) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 8486204919017992585240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633886957998994522136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 837769590544482358) (lf 128655344099490) (lf 128655344099490)) (node (lf 118761551708356) (lf 909828288926007304) (lf 118761551708356) (lf 118761551708356)) (lf 1720444884563640414)) (node (node (lf 3288604689) (lf 774704902110019612) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 9371909862027747311674) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570708) (lf 936839987327189012) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326247)) (node (node (lf 972878684850667656) (lf 6862999537914772619308) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 14161600707) (lf 1080992560946430016) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7674737335355692335136) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 12013838499) (lf 8633913994989921583156) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 8855473103149164445786) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574767) (lf 1071965575314260038) (lf 69826572574767) (lf 69826572574767)) (lf 112155286831115))) (node (node (node (lf 2483200005) (lf 963853888912883736) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1080963973643763766) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (lf 3318163)) (node (node (lf 46732801155093) (lf 8486313007608072929308) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297241) (lf 9372062984415078187066) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 972886377069330452) (lf 122060489244874) (lf 122060489244874)) (lf 3506497)) (node (node (lf 1286173) (lf 8264979109117012951084) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 9372062994310682837068) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 828759099599880230) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 12148121765) (lf 8855355988668131672116) (lf 12148121765) (lf 12148121765)) (node (lf 114912724033677) (lf 9372063005305799114848) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 8191291221909447508030) (lf 7583965233) (lf 7583965233)) (lf 1080980466318344203))) (node (node (node (lf 10268778629) (lf 8265096191712208519192) (lf 10268778629) (lf 10268778629)) (node (lf 3691421747) (lf 8634103147273783115830) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 891789696731086860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 12282175639) (lf 954848888547180572) (lf 12282175639) (lf 12282175639)) (node (lf 532539) (lf 1117009263874179136) (lf 532539) (lf 532539)) (node (lf 140202699612375) (lf 7674701301061115166742) (lf 140202699612375) (lf 140202699612375)) (lf 3375445)) (node (node (lf 1319063) (lf 1116987273641459756) (lf 1319063) (lf 1319063)) (node (lf 15436669122) (lf 9371981933915436531796) (lf 15436669122) (lf 15436669122)) (node (lf 7584145509) (lf 7969786166841337839658) (lf 7584145509) (lf 7584145509)) (lf 94562295316491)) (node (node (lf 88859811120685952352403462) (lf 8634040095779488186420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223439) (lf 9150666053121420951658) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 8191291228506517274698) (lf 1859795) (lf 1859795)) (lf 1080992560946429963))) (node (node (node (lf 112161729912964) (lf 8412724187497681911832) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387137825643986964) (lf 1026922976333267002) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385241) (lf 828759097855049740) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 48930482233365) (lf 9371900838335818137628) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732696719620923899950) (lf 1144034160575987776) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15101321377) (lf 828759099197227040) (lf 15101321377) (lf 15101321377)) (lf 3375457)) (node (node (lf 10625612834976674545680) (lf 819754092523339828) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 5436383241) (lf 9150611998930776129622) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545428901930) (lf 7969930285327948841008) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1144013269854748683)) (node (node (lf 828759099600830600) (lf 9371954894725486215220) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14430150867) (lf 7305604282303086018568) (lf 14430150867) (lf 14430150867)) (lf 16712130775) (lf 6641602569237720039448)))) (node (node (node (node (lf 1335443) (lf 6863008534118911098904) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497259716) (lf 1071957875511640072) (lf 14497259716) (lf 14497259716)) (lf 1148553160883421374)) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8486511182484352008250) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 107764488110100) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244337)) (node (node (lf 10404369013426299748362) (lf 8043591158634331406380) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8338874188302428700867) (lf 1144046255204073536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 8191327234213792120864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3482023)) (node (node (lf 15235080355) (lf 918833285130879028) (lf 15235080355) (lf 15235080355)) (node (lf 128657491845314) (lf 9372063002007264231514) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507192090855) (lf 999913478834339920) (lf 132507192090855) (lf 132507192090855)) (lf 123151745286155))) (node (node (node (lf 11074084997) (lf 1035911484024553496) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8412670160794827784246) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 8191291192222633558024) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 9371756723147742019612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 1026932871938015296) (lf 16711622809) (lf 16711622809)) (node (lf 999919527894007962) (lf 999913472794427412) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511)) (node (node (lf 15944730714125) (lf 8855274919476792344620) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 9150548947436481200212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 909828290939273254) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 15369412773) (lf 8043735278220454035508) (lf 15369412773) (lf 15369412773)) (node (lf 114362968211596) (lf 9371981942711529554020) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507191877809) (lf 7969885260326791331908) (lf 132507191877809) (lf 132507191877809)) (lf 1053959967663112203))) (node (node (node (lf 352267) (lf 9150539907251877609496) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 9371981917422762115126) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 999876089398591500) (lf 66526426882133) (lf 66526426882133)) (lf 3178773)) (node (node (lf 14429642899) (lf 1026906483658850332) (lf 14429642899) (lf 14429642899)) (node (lf 532533) (lf 1026938369496236096) (lf 532533) (lf 532533)) (node (lf 1144037465621479638) (lf 7674611231267590848538) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490133)) (node (node (lf 1564827) (lf 8412679162496524402732) (lf 1564827) (lf 1564827)) (node (lf 5436399685) (lf 9150666041026793046100) (lf 5436399685) (lf 5436399685)) (node (lf 925799) (lf 7969849217236121141290) (lf 925799) (lf 925799)) (lf 837768490630152203)) (node (node (lf 127005875298467) (lf 8265123228703135580212) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096337) (lf 828739306377019400) (lf 7584096337) (lf 7584096337)) (lf 2023543) (lf 6715317487938654404632))) (node (node (node (lf 385035) (lf 9371954879332323426328) (lf 385035) (lf 385035)) (node (lf 101167217918116) (lf 1116994970222854202) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526963769369) (lf 972878683977744396) (lf 66526963769369) (lf 66526963769369)) (lf 3178785)) (node (node (lf 88520954929289) (lf 8412724189696705167388) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650796044470) (lf 1080987063388209216) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101206689) (lf 936849888300892192) (lf 15101206689) (lf 15101206689)) (lf 3514795)) (node (node (lf 15100813469) (lf 8043600170231632674868) (lf 15100813469) (lf 15100813469)) (node (lf 729169) (lf 8855491115348650704982) (lf 729169) (lf 729169)) (node (lf 129207851638955) (lf 891817192172601406) (lf 129207851638955) (lf 129207851638955)) (lf 1080963973643681803)) (node (node (lf 101166882275464) (lf 9150611980239078457396) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698602707) (lf 7305631303900850290696) (lf 14698602707) (lf 14698602707)) (lf 17114783927) (lf 8412490000317058220056)))) (node (node (node (node (lf 1089541) (lf 9371765728147973521432) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 9371783759039157452854) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 7969849198544423469064) (lf 48934106488855) (lf 48934106488855)) (lf 2040049)) (node (node (lf 10403111059) (lf 6862999529118679597084) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8855464078357723643962) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 122058139484180) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 102814874558611) (lf 8633886968994110799916) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778626117) (lf 9150548943038434689100) (lf 6778626117) (lf 6778626117)) (node (lf 125909316706469) (lf 7969786163542802956324) (lf 125909316706469) (lf 125909316706469)) (lf 3506547)) (node (node (lf 1351717) (lf 1008905279020466228) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8634112177562782056544) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436268774) (lf 7305793463174249873470) (lf 131957436268774) (lf 131957436268774)) (lf 131948912050187))) (node (node (node (lf 13221798021) (lf 1143997876692058136) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 8412679167994082541622) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 720652908340871180) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 47832447000599) (lf 837755296893321244) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834533905444192282) (lf 1144026463994478656) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701911) (lf 828753600967917590) (lf 69825498701911) (lf 69825498701911)) (lf 3342667)) (node (node (lf 1946329101) (lf 954857684640202796) (lf 1946329101) (lf 1946329101)) (node (lf 1026937276964839556) (lf 9150593983432754987092) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 1071957877524906022) (lf 131407143297191) (lf 131407143297191)) (lf 3506559)) (node (node (lf 125905692565637) (lf 8634031088580233429044) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 9150666049822886068324) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 8191327254005001420868) (lf 974931) (lf 974931)) (lf 1026940568519524363))) (node (node (node (lf 81000833945388945089052676) (lf 8412679151501408124952) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 9150666024534118629430) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 7010456379322219577356) (lf 53332287348761) (lf 53332287348761)) (lf 3211543)) (node (node (lf 1253401) (lf 1116978477548437532) (lf 1253401) (lf 1253401)) (node (lf 434205) (lf 1117010363385823296) (lf 434205) (lf 434205)) (node (lf 53332689952801) (lf 972878684917268506) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 1827007) (lf 8486529189186280128556) (lf 1827007) (lf 1827007)) (node (lf 5973352519) (lf 8486484176279750525014) (lf 5973352519) (lf 5973352519)) (node (lf 991333) (lf 8191264189316566958122) (lf 991333) (lf 991333)) (lf 963869282075574283)) (node (node (lf 11208532105) (lf 8855419039062914973748) (lf 11208532105) (lf 11208532105)) (node (lf 15034097868) (lf 855758700151996424) (lf 15034097868) (lf 15034097868)) (lf 8121147447) (lf 7895909108658213191704))) (node (node (node (lf 9961593105863934033926) (lf 8855473066865280729112) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638307680279) (lf 8855355991966666555450) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441764505) (lf 972859988789870612) (lf 119311441764505) (lf 119311441764505)) (lf 3326241)) (node (node (lf 119307280507017) (lf 9371954881531346681884) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 1053967664244621376) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 7231979448788838760480) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 9372062999808240975958) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 891820490707484740) (lf 129207784521898) (lf 129207784521898)) (lf 954865381221548043)) (node (node (lf 90067113590792198824411146) (lf 9150620987438333214772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (lf 9372063017957162926262) (lf 810731500105793560))))))
set_option maxRecDepth 524288 in
private def p27852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d429d85d49df3145c2ea429385160a4c77bc311061e175272fc057046a397a77ac729066d3bce1f7840e9de31bdc37184a09ddf12ec0b84eed84aa09ca775c30508720d3272ec65d1cb93ba628385209dcf0204010804c9dcb0af40894ee38b461684286857e9dc300fc19b4edf82e2017c76ec6450cf13b6e394833a9db3141c2bf431b8636069276bc65b0c8d3b5628685489da70c1476647318cb619843984ed18742017a767c0c31c0618aa766c43306993b2e18283369d3f006c19c4e6b8cba195a731c64d1cb9394620280b49bc706440e04dd9806e01426ebc63d0099225e18283388e6f0ebc0374733860a0cea398c0b508aa030a397ce5900991ca618583090ba91c860268e591d911c7e37a84e28e3b021401582190e390a860738ec885330a642e682a08e3b014c7354719808e394238bc0471cc5111e223844883ff015c0ff4713845e3a7a388cdd91bad0136021804c8227015408941c7808e071a030c05300c1045602a8114822f015408b405d80a601721c2c05907090d2602483488397011c0e541cf808e073a0e6c0470399031e02280c68187011406140c5808a03121c1c0590705017e029805e8e1f0f541d146fd9bc6225a37bc7290e391b6e39486da8d471ca435146c38e521bf235cc7330d8518a639086288d071c84341465b8e42196a326c72f0c991ace39786b88d631acc35846f58dee1bd2373c6f70dcd1b7637b86dc8daf1bdc36b46c98dee1b22384c7170e111b1e38b86c68c5b1cdc31647038e6e1c0a355c6ab0e251c0635587008ddb1aac37646cd8d561b32375c6eb0e211a1637586848cfb1c3c33e46278e62189a340c7310d01171e38f85c68c5b1c642e3400f8c5a003a315c62b001d18a6314800e8c4f189c0074e7d8112010c73e4ec98136030602280c09d8f0c341a64ec5807237fa73ece7d00993b0e289801c9d8308bc04782f904853afe01a80509d7b13cc0be4ebb87ee12d275cce6d0d531bac35446bf8d561afa335c72f0cd53a260298085043200ac02e468d801e3a243464eb7812e038406046a58072014203fc07f0b5a1a920e4c04703913ad616988be8ca7194c03f4eb389060142758c0470502398a745ce8b02e5398e731807e8d771cc435d4e6580fe39940614eaf883239ea756c2811cb53aae02180e701853aa6172816e8c9b193403f4ea7857a24b2352c6a5048d394672881c88e371ccc38d85c69d47010c7514ea58c7a1a5a751c02500993a8602186349d3f0be41234e5b808639b4375868d038e002c0018e5a9cdb010c32086651cd9398e73181cc9d3b18341774e9b8cc219ba348c6eb0d213a660c682248c9f193c03f4e5f857a01fc72f81129cfb39f40b74e978c7a191a0ffc2bd03fd3a561f684bb09453a4e25d8b9c9d23015c0ff4e8f859e263a746c14d02951a9e39986a69d17198433d464b8d221bac3254e898dd618b2743c3eb08e23922319c6330dad3a1670c84e49d071ce4370c7330dc11c9e39487268cab195403f4e818dba1bdc39f46d18e661b4273fc5e3097e184a39ac7370e6a3902344c7210d1139f633d863d8e4218f273dc04500fe39940634e79954a0b444fe4e77860e0eda322c7310c89393672682449cc7398c3444e71808e39c273ac08504320912739c03500d51946328807e8d6b1c8435a4e71830a0722737c09b0d3139b60268001018139ae02e82431cd3191439886949ccf399403f46998d3201fa330c7210cc139963308e638e42194234cc6531c060302317c62f0d311976397865c8c6b013403f86350c7119c638786708cdb1cc43364e6180fe397e33687310c9d397633b81708cc7198c387868a9cb703040268e598cba1cbc31c4e578cf2196639886589bdf37bc39187370e313956317868c9ca71ce4382c7330e093946346807f0c5e1952727c2431c9b01fc352c6930c6b1cbc32641978c6a1a920cac195032e1752725c3d709c539262048e478dae180c319c6330e5518de31b87349c8b059c2724e4381a60a7a720c5d90c2518de31b87230c0538fe2f38347084d38f612a82749263251c16789309c7717643014e398322007271bc6d3081138d61f7847d082138ce2f286128d3f1cdc34f42b5856a09d2718c4e31c5f1b4439986f09c5b0fb42514e2b87de11fc2084e2984ae09d26e4c58b068e372238ec71d0b8d1b4e39486d28cd318cc3344e278d9e1b7e39b86de9c4b1b7c39b87228c6318c435182869c47171c37187290e3938862138e1f8d9e1b6639b86d89c3b0b2416582630415386e2f5845f017e10a238ac7350e6e1c5270cc7270e521bca70bc4551c2b0fa42034e13831e06341664e11859a383e0c6820a9c1b0c341c74e0b861a0e5a704ce091a220d846894e0986ee0d946874e079c0e30d41b08c2e9c0f0ddc1b28c2c9c0b0d3c2fc834c9c071c3c3314191831e06442ea44478bf20d3c2234e018bda1822273c4bd09cd37fe0828050889b11342e584469bfb06dc2944df9860e37e26fdc305069d37e61d4838e9bef177c23b86029beb064c10446fb8e661bea6f9c381094d37c629f8dde9bdf13f42e34ded8c2237ae3918de98e6e1cd26f3c5dd08ca180a6f2c5df0c05378e16d82e11299225e46e82d9112d37861f983f50039377e0c981d89bbb12ec6edc3ed09413766230847315a9375e56f845b15f137561e983d71641) (ReplayFast.packedGroup 6 0xc405b507b88b2117c2328b3ea0d304ec834507987d6101a83bc6370c1d41d609e81709daf00a476b5073811e3992357c6f50d5d07160148053012e418404186470c861984314864d038a0302838c3df0c460f82342c685034541be21180c2a0db0ea46fc906b9ede0cda834c21900b9419e16c8244a0cb0dd41bd8db4a0c7100419b50618276020c02f505f805204dc05a505d8cb619ba76bc13b1dbd1ad601480831dad0d262e78414801b0cb47bc8414801314c4116808f0d6a0d24004800d2029416e24c849720b30fbc20a503fa07e30841b68c2ca07f0d8481f50578c720132030c21900c141562828520a0a7131c3768666a0a313c41ef504f8302071a826cbdd19320d8c64d504b8ba641262e6844ea08f1774301504586ca0dc4610504386ea0df46db4e71846639c234ac6810d29410667b836319e906261bd837d1b89061e0c481870c5940fe1ad8c24a07b1414291503b8b9e1724225454b84723ab22a3c54b0b92151a81cc3691afd40de1ae8d80a06b0dec6064ed782763b5a819c0970e5e3aaa7aec3ef1eb940c62ec860ea05f0e2c2bc502d80d20eda815c30307053b5e02f8ed7016940a6606902786c60dbc6bf502586c20dec6185023815e102a6e5c3631b9540860708be6a03f407c07380ed18f9407e64080e3197137360e78663018d352e30f83e4993f305466580e3193d351e6e68d470a5a352a6e6c5310a5e37327c8cf910ddd4076309871f8e3e1cfa80dc123028940661d7814aa02f14142a44e1f87d23e3470f8e1a9f1b02bc7c65015845a1c62809c20f20230974164500f802a006c806cde108251a461d68307071d192e04c8137022907fe11880850ca1000615e821503fe044c000800b0c9507fe33986710d2219240ff800300b9192e115864aa017026c0635009808a1952803c3150ba9401618a8390a0071c243725001a002400c3f280af11cd400e05580b110a1400640588ad015a26ea7ffc3ef0bfa17527fec41707e60ce27fdc2a71c793fe61fb84af1e82113a7fac4bd1fea170c2df8ff78ad6394c3074ff5897a3e5c7f644038b86100c28e46ff8d921bfa7f9c5230a4200fc7b94ff18bfa11127f7c25b04f13fb625e84a09fd71614280856a9fd301a41124fe797fe34cc1ae8d349fcb06bc13d4c6b843231aa2e3c5c70dae101a7f1c7251bc93f861c0856a9fbf0e042504fdd87d610227edc3e908b210227ecc3810ae13f5e1f884b48c63177c7eb42878c621cea0cbc197050d3f5e1438603032f065c3964fd5897a128a7e9c6f70e75396672c80c09fa300f403741998332066c2ea4fcf9bba117425d8fcd8dc21bc42724fcb813639927e4cf7d072d36fe02c83c30c99343611c86509a17342c26d84e11a19342e6df84df1a153f1e10e806e9f8b17843084fc39b060dbc6ca421b843606341044fc195fa0b644af4fbf92c20b645804fbd96160b644b347358e6a1c8a7ddc3eb09453ee616c8ace9f6f0fdc79d447b88f63d3a7dac4fd0a393ece1ce839b18993ec636987068b8331540758c3a85133a0c2514283850617041444faf80420e7402f4e91893e0e0a325c21500ba192c7484fad8a7e07627d5c6710c92017a6ebcdd70c8d3a5e74b805c9ca300c47284fa98af6382a7d3c08b00993e9604b809b187939960228e649d37044c74d80c29f4700fc00e4fa18a1e3e7e2fd85d49f3b39a41224f9b88660d4a733ce6701893e6617181fb058d3e5e373873f0dca1c242c3856b0b7a183a7cac47b066d3e4e034814a9f2337a43074f8f85ae26527c6c3e908a610227c1c3e91f053e2e2298f89897e39fc7c3c4e51f0b1bd439f4f8388a639fc20486d30e753e060d782729eff0ac413a4f7d87ee12c27bdc5870c213de62e785209e830c341a7433f9e820e9a19ac335002a0cfa7bbc3ab07b93dd601e83ad1ee70c1c19b4f71897a13927b7c3f108211a0e1c586829edb0c8c1d34f6b8da2101a7b4c3f108293d9e0de82789ecb095c13c4f2f80d23cba7b1c0691ec3048c0a44f5f8b06183a7aec32d08293d6e0698f598bfa113a7abc5fd05393d567a08f469ea71c242b84f518b9e148c290803f06120cda7a7c3ef08213d3619685269e9717f4069829c9e9308141664e4988ae39227a3c5870add3d1628385789e870e2c2574f418e061b0279fc6d1097e3cf637884e29e77048c2584e199c32180a71bc50b00391e6e25e84a48f0f38dc37147658e4a180a3a8c79b059e0b5c3c3876504ae09e43cd82d90ea20b5c0d787649e7306bc13c4f3782da13a279ac50b0a120072799c3cd09c53cc6234840706323cbe0a583b702c60f342744f2d87e212ba795c7271bc93ca60db82729e4f08142bd4f258a0e148a791c205058d3c8636386e49e3f081478ec257058d3c6e02c805307493c6602c80571e213c5e3938706874b0f541d24f158dc63c4e39386029e2313f42b84f0f87d6129a35bc5f50c2d1ad602386b70d6a3954328800703913c36182834c9e1700f40364e77872639dc1cb4f09805201140418f051d6e3c1e32e86429e0b04ec02e4f038a1a15e2780c03500d93bfe1fb84ae9dbb017476e81708d070fdc26584ae86370c1421f834c816f196c3418629063602da77ec41d018d0a4e21c80dd05260d32761c069028d373e2db83e49b8714547614dc19b860ef41e38dc09b87373c1dd8dc29df7)) (q (ReplayFast.packedGroup 6 0x2d245a8510b8c6e186409a837f0c42442c888cd0b2185442e88890dd21ce43cc8858ff5222f0b6c4ce511585e20a72889c5ed0a85444686f8d6b05be0b5c4698ff511b9443e16f910d85ae23725a4c58b169135ae16f82d711c133be6b38cef09be35aa885c8a91fea22ca884c5870b222e82883c5870b222d2a882c0b1015e1fb2880c5870b2227f287fc3eb1fd943ee203842706ae138a824c01d04ca3f3e1fd85d49ed737a473f4e2793ba27a45028a0707d611a47f68e27080d2d9e2628b669e57278c45b89d521f6283273bc3fb01b23d62644c0b1015e1f6a273c03f067504d61248637072e0c1c18a85210c6e0e5c30f84e70626382c644821f026a3dac1bf8e7702c63d4c7954f6b82a2053c82482c8826b087c30f81351ea70b5c8804135872e39dc30f83071ea60dfc0fd8e770c3643fc09a4f53937e277445889a513d227cc50283eb02d211a41db83cd09d21bc41908f6a991318dc1cb861f09ce0c4c705837f0c4632240b18151029e0b242e6844f1e560b5c88390de9e574374882899d13523f3c4cd4c8986fe18dc1cb830709ce187c11483ab0c46322417a82f11ea6342c16b8f2b049e0b7c45d51039bd242da7a9c1fb218604d488182db115222d445b889d114a32de65b83eb1bca38947f64c89840207ec16490130c36058412680b91912342c16b8f2ba1be431c16f88d311be238446b83eb0bb213f47118fec991343f409a8c8921ba0b6c65b88a499133d4c27e857105b61c1c45a8f2b113904d64ce88a1133e26ac87b84bd026a04e464450fd93ba22c44d289e912fa43f4503510785be234c46f8fcf11a1441616d88a9116a3f3c453510385b622aa7a9c9f913ee25e4175863089cf092431b8f530452139c0d991029a130fa46844fc39f86304a881c2d70c3e440616f88df0abe235a273c39702220c1c18a81fb06fe139c30f852121ee43fe16d88b50abe22b287ec4bd02d20bac68250fb82d23f3a87cc0ad1d0d43de874899889cf39dc1cb830706fe26fc4ee88b1134a27a478786e10de2139a73bc3db1ced139e0b483b70c360f342738a069ea718dc1cb8111060e0c540fd837f043e149c7a9861b0c46342c16f82d721be234c47088d71e2e1e6a87ac6df1e1d3d4e0fd90c3218e43a416d88a91ea622b2874c99d13423d4e7878f1789fa3d4c37246379e2e18da871c2d714ed3c5e034811d02912d3e2c28b4e8e6b1cd43014637a1c618da2b9c5010b2215ca6f7c5e30b06169430785490e760d0436d84268c6f18dc85d86371db934260588dee8c6f12c41ff85d30b9e0f9c7be82010592342431b86230c420e1c00e90e51c930b7c16b88d711be156c46e4def8bba392231bc20103f618dc6f782d705be236c1bf88d505c6238446e88d11cfe394c7a34def870e186417990c705be0b5c46f88d511b6234445d801d08d2177412790e50c0637bc46b463785c6186c30f90c705be0b5c46f88d511c223442ec84690c6e39fa684c4b10ba60b24171820107fe173c7be838703f60dfc8748f171a12188486190e721e63d1c2c387090e7a18442ec85e313a543ce45982db134d34261c38f1705c6431c1bf90c321ce3e2c16d90dd1a12229c38490f18e7a39fa877cf470b0e43b638490b98e7a184278bc37f0c3a186417990c72186007487290dd217243ac16d88ad116a227427e8f171bc943ae4d089a90ab6269a874c4b10ba60b241718f7d0c46186c30f90c705e2439c7c582db115622d4453889d217239fc6f58de49f17267c450899b1f0604f47c550e7916e0b6c4d550e5866206fc29350e38252433a870d0dd21bf0b7c16b88d4a1bb22ac16d899ea1b70b5c57a4e67808a399a3f1c0af01621f8a86cc1b30a4d435e2ec85910a0242742b950d5836614a2869c1b30a45170e3b286d10e0a101c2e18570a1a3066410750cfa1763b72866c1671069432e4d090c985b622b2863d0c505be0b5c46750c5914a0b6c4cc50c391620b6c4d250c182da1f5285fc9a10abe26a285ec193041d42ee16b82df05a222fa685c2d705be236a684c8b31e8e22da65bc451196e136c2708d0b080a322265bccb71b7a13746844edd913e3b7285cc46908a6274a44fc2db059e227a78bcf170ae13b7645082d5130932de2028cb709ba3212000c22f00010a4e0418edc820304041495069811e41a276bc0831dad07fe02981fe9a1b011c686505f8132417a030c02b00c1410e1b490429feb161c7fa4ed1810e3b4274dc09b1d353c160148f048e27023c389508587724212830c02920c142de1758e329d6f011475b50afa15e01ba85ac03b038142ce1c9839107e242c61838414a15f004c10550ad824612ca855c123215312c42e982cca14f0b5c168877aa1430b5c16e874e8f6f01643db8ddd0f811b1685084038c66379a136c6c50d861b4c205840704da100a852c1232115428e12e829aa14302bc7ed509f9e9e0cea84ecf170c05426e2e885488a97039c2a550998ba60a7a84bc257059142561098ec08b3f15d42cf509385a2424616787fea11f0b3c16a88d09c0f0c8c7da4bb58aba155c2b08bb48313381c1b481889d2f008474b508d830208e40e3508b87e212c2844c5d50e52421e288801ca10b0c041cd8382a107064c1054e9781023a5c02650818a260e242bc4fa780463e9a83fc18b03b141f6102822280d7087401e806a816f) (ReplayFast.packedGroup 6 0xfc431bc01d0ae70cbc20a41358c6e04d42b94ae98dc23cf2527c2d121c51c9e3108a048d6f0b3c4c6459f93120b3c4cf4135826a18dc39386b7149e167c2b085bd85ae2b322cfca4f0b3e1c9c03481fb06fe2ba45d4911b0ae216f48994ba996f20b5c5d3c55b15c92e6e16b8ae496f30b5c5754a5d88d22e9a527c59f0e4e0dfc5278a5d05ae2b345678ac315a218847fa8ac494bb293c3938619178d293e574859f0e4e07ec1bf8a4f14ba446c5d48f4705ae3c445804b1385ae2c1252ec2d715d629662ae8ae4949f07ec1bf861914b6446c2b884fd10730b5c581426f849e09ba2cfc72722422ba43938a5d00d20dfc797859f149e436c58985d91d0e2de416b8838949f3c54589459f9e5e0fac3938a5d00d2167c685861d21b611a485c8a590ab637945274a599bca29625bcc17b1f252ba6100910a94bb1c9c5cd8ae922420dfc5bc90db0c4229725bccb7916270b5c5894b9b8c32297616b8b108d6f18dc09a8727040207ec1bf910b0c361adc52e8b9b1e623ec4892912b85ae2b1a892c06903f613f42b882d70e161b9c892862315894496895879a9f631764034837f22653a1e0578e869e633cc416b8ad09e630dfc88d8ba985ae15c427e8b049737187c5d48b9b178f0b5c5674b9b86fe446c788861f06fe2de43118b9a96f312f487f86e10de2119c5bc4ba985ae2c6252ec201221629745778ba905ae2b0a5d4c5d90c4607ec1bf82d715c62b9423484fd174f42742b84aef85ae2bba52ec61f14b70b5c57646b78c6e04d430d87271e5e448489b8e0b0c460fac034837f0d6e44d40348ba908d242e46f28a5d0c06176c89c8bc68d6f0fac30f837f174e2f4425e8fed0dce1b84588873f0de242dc52d86b716f313940b18f928d6f1144235845311061adc5bc4f2f8e4e2ba616b8ae89e2f092411447278402442c3934b51940625f62b08a048e4f07ec1bf87271e2e25f45a88f2f1e62446c8924f318ae213f44fc8f4713e92d462d08e0b06fe18845a88f31223615c427e89e51f6227d288dc06906fe44c2798c9d913be278c4ce85871e8e1c2439e8e2712ee153c89d4e278bca0bac308497d93e6280c71389dd137e0fac50385a11c160dfc4d28621223627a425e8fed0dce1cfc85b854703aa25f278bc72703f60dfc30c8f170b3e342c797861d1e6244964dd89c10ab6270a798c069227a0fac7988979224a2792798c4fd0ae21c1c38586d30dea3cc42ad89eaa27b01a489e89f69e5f27644f0855b13bd167e034859f072e17cc189831502920b142ea4f178e4e18644f98a031c4f156c50247278402382c0fd837f0c3e186c71391370e4e26ec4db89c5138613f42b889990e161c24373873d1e2e188c4dc4f17897a1e6c72090b702220b8c80989728e4f188c30f806906fe1c9c1f58f171e5e3c544f2913d89fa15c4898c70b0dce44c2797c9f913de13f42b887070e161b4c7974f1793ee283478b89ec8e4f187c1bf89d913c2275c27e84690ae21c1c3938de50aa225dc89dc9db227307542a35137872e0c1c2d9902c9c4f277471389bea26b1764899c46d0c061c9437091319e1e44ae0888148a21701a48858521062a0e5a892c46921723792685c2f31a15442e194833121d30074861c11f029142e6392872b0da23cbe37a8f309e2b0fac87f86e30dc21b4c3788f309c931b9c39f860e9c4f0dfc30f8623140a281c4f48e2708d243fc18c86e10de23cba09ac135219d342e2fb86168adf0c542b7419b833606342914573841e04e600d8396826b18dc0fd837f026a442c72481390ae6431a5a8c9b716a226fa2b9d12d0e0a15cc6858d6b1e8e1764383846d1e2518c62ec84691e2a43fa2b9c7052186439c7a387070da638941f585731fd6141423686309fd722bc16d89a29c4b445c4544705a23a44ba35bc0d3089915ce2f085910ae61adc38482e321711ade1f585010bc215cc383870b0dee1b9c12691251e1d18c620383190a410aee175897c82730dfc30e911102720b7c16b90df218e237c46983eb0e0a0aec30b86b70bae17dc2f988d1117623646ee824f0a02388a15dc3eb08d20aec17182f31176093c2ef86310c061c9436886e108123c3c6ee90e88e0b167c1cb85050adf0c1c2904139a22244bc863861d1c1607ec1bf90f3027222a445584690ade17d42fb88a7113a37747128de48adf382c0fd837f0ade185c179889d1bca1c943828feb0ae244ac457456f83f60dfc2c1859f0ade0e5c282870706261c9c2ea8de504ba227209cc2db133e267423481391fd615bc2b889a30b0644ae27c912a82730fac383870b0da61b9c09c512b8be6150a874c0af1d35392688581350c6e07ec1bf8e49222244b4874911d05be0b5c895511d85be43de16b88dea1d3431c8738f470b0e1c1c384873d225e176430882e321d20b6c87b50e99342267487484fd07d6044488e512f916a0b6c4d4512da21e43ca5a8cb5113893ec64ec8ff513f104e6787813908113c5e78b90fe9c9318740fd8e491f6144ae2ad88d69f630dfc86e90c7218643cc7d888b521ef156c4564fb185b626a44d0899d21ee11a427e83eb027215c47d88408a25311a46f251279ad6439a892c1110591448e2829112a2430b5c565511f82220b8c88ec6f7049a0b2288dc9e91406281c4df89dd13f612f487f8e83223317842c5860e96a327047fa89b89693))) (q (q (ReplayFast.packedGroup 6 0x43aa8b0c5d1058d457e2308b64a2bb142c0d58522a2b717e42ea5159826a0fc409484b0a2a7157c4d04fc587e2394e01f8414996f16448988e531f8924fe12e85f10ba9170e282852106520e5a09ad1530b860e4c16b8cb705ba04d449f51578ade0e5a8a9ccb71332454c09a915585b2244a8a9c5c30725451e8988e53228d32de30d8cb6a26b381c899c2d705be44d2703ce072265071602381c4a2a3268c16c891c996f187c3118cb6a29f0b5c8a75145a28a267a8a5c2d71615451e2c885e10c1d42be0ea90ae996f32dc2e1837f227e452c8a3514f85ba253a8a6c2dd1289451e8a19147135218c44cf514ba2960b5c16e89450c62253a8a5c2d722930b744a15147a28a18c4491c2d91245451616c8918a287267416c8916a27f44fc16b914185ba254289fc92505b226aa878c2d715f1437616b8af0996f170c1c98135996e04d484e50c785ae2bea84ec2491fd13e2e05688149e57108c62b4969897e183a473c2e1115d170e30d85c2914b093c2f4862c8b873e2c2e18969114a44fc86348a58c46187c1bf89691e56229456588e71f6e42ac0fd8ac7158a2b3c5688ac11e22176422e909c91cf239c2af88ec914b0dfc4b48f2b05ae26fc45289c5137626e40918fb7215612c44da81fb0ba63c44164870905c643c271bc5290a460cc471b4f2b85be170c86e8969a282170c7c58969227e3cac89a82d7228143ee37a86dd0dae178c1f484bf21f545062e18f8b12d244fc7959132a27f048c25885cf0ba638441648527075a05440a3513d84ba44ee2fd829e9bdf0fdc7f849698c4637bc2e189690c3e253c16e89a892d337bc2e1913b0c3e25a416e8a04a27737bc79585c306fe44ec89e81231f6e42ac30f84b103f6174c78882c90e120b8c39e82d713da274c73f8a0ca27b0b5c16c888aa277187c16b89f6a2370b5c456508385ae446a6f7d0831bde3cac2e19135024612c42e99139859244de0a88144a2530b744a3508385ae37ba7b5c91f05b226926f7cf2b0b863dac31189a1114226ac4cf81231f6e42ac23484b11336420c1f385cb0b9e12fc2a88def0a8a268a7b5cf2b0b8644dc31182d9124a222c486912912323edc17587231ed6245248dc2d9123544de16c825d1116048c17882c8a25324348948918a26b0b7444746ff874e1bfc28e4f8b8b863e2c8558f2b22660b7485582d7111d44ce44582d91141401e1899006a26314042c8856a9c0f0b6c703512185ae43de16e893ea1bb0b8448950af8bf6428a7c5cf2b0b8642bc7c590f721b9446e16e894aa1ef0b747b0888ea1bb3d844504f8b9e56170c85782d71f153f8e16c891e9f170b647b0888a9e57170c16d82df1c0f0b844884a5d866e149a451c03b00d9170e30f85c31e562972361c2490445170e30d85c31e56437436186231c0d1b0e31182db1146170e2e184d90d8638961248e248d873cac86e86c321c1381e46a82d71155228e16f899e8d873cac86e91111e56437438285c31e5643741bf90a9095a1b0c16f82d711ae233419191308d8711a487e837f21ee1b0c45688b711460c8c7c5889d1bca1c9437d86b91c0e0e9c0cf805b044d3e2e12e82c705c6446c89088a71ed61b3a361d0f708d243f41bf82db135626844cb83231f1625bc3618fe2a26309241118225033e016c70386ff074d3e2e12e82c705c63e2c88dc5fb088a113c0698498a1ef43dc4568551115d43de16d89a10aa2268a2e1c61b0b85435e16f88e88b873cac30f85c314bb437486345c39e56170c86e91108b87170c79590d70c4607ec86e837f22360b7c87b8a5d224b0b5c46c4a5d8a02176c52e90dea237141429090e7860e0e4286bc5c31e5643740fd837f0c46439c8979125115611a486b911aa24b439c89782db133e11a4892911ba2363faa892c37f21ad446e2828ff28d930ffc09584b08d871ae4368911a8b87186c79590dd218e170c0fd8f2b21ba0dfc88882d705be235c4668f1106461c1c38586c30d92381c1d3819f00b63c5a2e1c61f0b85448645188a7064638522e1c62306fe3cac86e81fb225e431c2e189971342267c45089a506463c4423487070e161b4c364911b881604fc1d345c3a25e444487382db0bb2228c45688ab064611a42e142bb8576281a87ec30d0721438e2e982c8a1bb048c258831307213cae09a90ab196f32dc8718397062a35aa712c1b3044535ae18390d8996f188c86390e30c36187c1bf8cb705ae35ac86f4e2384ba0bc41634cb7a1c60e5c18383130c36187c09a8e0b06fe388c171815102ae056c17882cd0b9a43a422790dd22363cac8978e2505b632dc44e4e238c360e5c183861f06fe0b1c165824d04ba053487490fd21ba448427e912f1c4a439c2ec83eb1c4643fa890c9d913ee27e465b89789ad70b7c6b588df0c62234a88dcf8b13554436166910b82ae0b1a875c249044943a61d585b90449438e09a812921511d063a082db0eb1436e16b8746a19b17d42ea50c982d2059443750bf860e43a27d8cde108293cc626284a0975308045d48d0b1bc23cc27a9c55f17713cf66f084109e632ea485883969e5f433446b4f1582b60b22789c2df0ac2443276ecf53225e157c76e4b5d897e2d7276ed0c9217d342e00a839697530fc4258811d1a160fc42588ba921753a1e2ec8f129a170fc42588ba91db92f1e85d889f21d52ea61c3812b0402) (ReplayFast.packedGroup 6 0x17fe2ff85d49447299c1768a22a47f0bac1738a1ca47b036c7ac4b2d95da12f457c473b87a22cb2351c6a30e7548e62f89238a47728941448a269483176452041078822041c0a5523984c20a6a91bc153028946ce5358a652366299a4b8c2eb12e12b4e5698a6ca46b141c8695233957a2bb48d98acea45f0f44917499f933e26744cb8999097a46ca918c3ff096142a64b782ed130935ae1028d6b024642a4915c15f059535ae9158d6a935f0f444d7522f863a119c6dd522d85d63a0a915c20500d206cc11344a787da129a6b5c2050a0e15fc6b5838ea4530ff41c8522788c22742911c95508de1fe2910d22308de4882425c46d08f2212a4dac2d713692cc62368461166148962fc8544a4472cdc2318856a4431154432444588960574222521f8bb2177c5304fb5824612d26f9cfb51be5349e0e8829e9a43346c69385691a4148761828350a4371574504521989fa15aa90bc1f71bb207c28e9c5531791248649091d289df13bc0a252158aba25aa520c5e30bca2902144c5e3098a0fb4144860ea4270fac1f68b369c3b046c70e521185d64692907c06f028d48362e7920b87e642c2904c5f90baa421e2879086a33b14448ce520782460b22902cde124070c9c20a52018bc602fc85b91ff9d0210a28fec6cd0cfd1cd62ec87349d0f39fc743873a94b7296c4f051fb835206d400e51f9898216b28fbc24f0bca1bda8fac3f91f413a0e25e8fd51d0638ca8f9c2d712f147c64b182d9160547be35986429c9b06d413c45ad812616b41188e4ca39311c422b885c9f6b47247da43a39e420e8a8e2c5eb238947b64ad82d915e146962f183ed098a0a24309514580ca052a841d0832289442688491a5175947ae41982d90fe947a612785eb0ded3e1e7c38612a3cf0b744b251e582da11ac27251e385b225828f0c4850bde477e15b860892430b5c49051d3a3a6269a7c8cf9109c92d8625e84bf16c10aa61548274a3bb178c2f28974a3b7122c208485b897a12fc42d51d989be35e2569c4bd15a538760a281511c3943b687691d789fa15b28eac2d723a70b744a651d195ca0b644ac51cf9e1e44a6801856a9faf048c7eb491ba2520b5c48d5129a25226828a4d149133947360919138a2870b5c8a151cba1ee26628e4c6df0df1471e77b83548bcf093c2f391c587d2171a6f6cded0c05470e05180dca38307ec78e50cd87f24332292c1b70a4946fe1fc85d4a37b04448ca51bb84ae3c748dcc157059946de22a846f10b946d622d847510953cfe2338e179e7e385a8d9c31d07a2119c8d8ce3120f11b4e37186d320f146be25f9118a35b00f40a44e1b87da12ec70d4a5d8026006c52e51ab8b0e389a8d4c2ad0c11469e0838144a34b16145d151a38b0e179430751a1863a385a8cfc4b91f6d46760e98548a33714142924ae9897a2ba47f646d587d60e04233831d07a2101c1d186c70da9391e2ef8e4720f1466618e9078a32f01bc0a4519587d637ca8c9c01300360cda7cfc5051f3d18c61c086309fab0fac7ea5191837214a28a7c46f23052cf62398b3c9247453c4915155959e0b5c4e15121a24245544cc518f849e177c142518d88e62b128c5cf75029146268c489ed08ce270a8c4c47308da26e28c1c87508ce215a8c0d1812305461e8b682c6a0f7460c233847310ae41ec59b5183a30e11b48c14e1f897e387a8c3cb3308c22cfa8c2c34d0a8d396e11c828101c6022c72d518388aa2daa8c0c46708e6116c59b517f9fa205228bec561124145ee16c890c922b245416c899aa2f316842a1517788ea116c4025175a2ea278c25d89d4a2eb12fc25e89c69243248416c89a6a2e715845015171a2da0b228b7c3ef2199341623c846110b913867e8814a89b7136c6d784e11a09136e26e84db1a01340e6818dad09be36ca8b6c26304ca00728acc3970769453608d85c29caf02d472b8170a283098c28585d4a25f0e047fa511d89762ba46ee4e6f808a39ba888c5fb03aa14142a24ad3897e2b4a858c34d0a91427618990b0a1070b7416b89449ea704442534f318b42448a685c3ed1e612ea608d82c8923f121470045c384ba0bcc16441398ac23d4a09ac13522b2170a09ac139026a342c4d282d9123e2ea48888139213a247a685d11d210601a409a91591a1645340348d0b1bc208040d38226a10704e4841511da22204e630f8138a1d30b5c57e4b5d897a2d7285fc2eb1cfd04e631191590b86186c09c9159223a27844f681351c160dfc50684bd2282342c5d490e9225e01a47f4902d044e16d485f818b228e151c4ff514182724474491c9231351447609a9159223a45b4685916f228237828b7d11d22da01a48ac8d0b229b45bc8a6902ca2df04d46fc8414a2db04e48a74a45948a2bb41758b96a2d717ec28885d4a23b04e488e50eb898a12f45b548e791ce247209cd1590272170e1ca83070626105409a4139a2b204e42e14e078a1614822e1c13522b2170c6858de1175243ac20a45c3826a45642e18e0722d637842b98415075a42fa8b5c065065e0eda703cdf9072e0c4c20a45c39c0e45642e18392a2d30f4427145c38abe170a8b3c2dd1291453685f9141840242722e1c6230c3604d416f915905ae45a48b3912906fe170c8a09149229a12f416e9147129145a68ab88d6a2cf2ea484e516586ee0dc41b28db4a2c713145b250eb875a)) (q (ReplayFast.packedGroup 6 0x17442e7801d02320354054423581b20d3c225412183b2297204ad15d020e346c50a90210652007415e83ff024212d41c5820d020e457468d8329003a0ffc09084b507160ea47ba9231012a04bc22185ff127a3b1c11a45ff89a248c2221c523012a0d3c11a815f01aa169492785ba846b126415c82f72312365466f8d5318ee362c6bd83bb00aa3b9411a808700923982220c0d9053d0af68c48a1522ba4a4410692610a46041c68d90210652007404a8499025e110429582bd09ae24f415c82f719be354c6cd8d7b1dca19bc3448e711a76076c0ef91571ad2304c6c980430116397a15ec3fb0bf20af405085d4857b0fec20c844902be054c6ec85d51d362f8c15c8cdf1aa6332415e8d7a888345740838d1b0652007422084430146028406a85fe8887041c194844106a2135c50a915d252249842918d1b2042007404a8499025e110c74d80a90b9644dc8c5c29d03ba0a8a221c2b9252e33246cd84231b15110650a915d2522083493081071a364084194801d012a12641cc812f07f64a6c06c80a123160ae417b8d9319be354c6bd85d51dca110422186751b36362c35f83c3093e40aa94dc419012a3e7c94bd15d041a0ae417b8cdf1aa633246bd8ee50cde1984063828103b234ea948d2610a4628548c59270a4c345740838d1b0652046400e524f83ce4a5a810d0210a4214242e885cf22ba041c68d801d0232032606480a8a37f032c14f5021820e0ca468d915d249d397e1e18e5e9f3f3a6c9304e41865a148268dc3312321285670e81070a0e14848ae832906622b4a4cfd16d003a047c1fd8e40820f457408381b304923894294852304521424283803d15a6066a49ec5fb03aa42c248ccdff0295000604280008adf14a42918509066d041e311899f21d6457479e899f0ade415419591bf1a3643ac8ae9021237e15bc083858320aa267c2068451065643ac8ae8505232e044400e80a50baa3e7c2eb85f91246285489f8603123224f2083c107170f0f7c2dd456f8c46041c4cf91bf0ade2e1a875c3332321041e083903d03b641544cf832b0a0a16d48c24107820e4a44294852103b6079c8755291a522267a94cc1e105454a5e14c81db0a464a562e885c905394a461999290820f041c0dc929180de3a348cb4107933e14a429183331fa2173c28581d9020e297615c805103e9041e208810702963b140fa456f8a0e148429183331fa206ac2b7927124f648c409081530285267e94891bf14ba381c8c885210a12188c8c49021133d4a4e29e85d4902f0b9c40b4a5d8a0e3fcc52e52919fa24a2a947d03d0a0a075493981b91d954a360a8810aa5173a340a45289895e4a1e0ac84b4933f44fc491899f05b22462939c5fb0a912b4e8b68ad2a4b312640c451bf9c3a141c29181b90236465a8c4d18905ae46328d9c15102ae051a569cad3003943fe28581ad0a4543ae2e885c924a52e1e1ef925896c743ac5b18b86a04349b400e501fa4e62c627e7c01d023e45c2720c0cd0151267e4cf82d114da29ac25e91b29b0b17f48df46d38da643fa487c2cf121d132e2658f7c9a9f407c5f9902117b935362ac8a009a3f0cac1f98414923338ec3918de91a3e0b9c1688e41123212f448b4d1f85ae243a4a1c5970af515be2b79270927b1cac37a893d128a4a1c1e884e3097212f485289429a3b17e47e74d1b8a0e40f42cb92710af631c66fa928294bb49c452e4c6b9a9a31ac68d4c6d9aea36143068d8698cf05640af82c8842f319c6a78c71042e347a633cc67042608646364c6798ce085468e492785d60b9c4935287925a0b44488528585ca260a941c547244a3b1a918c1212461461691291849fe33d6c7f85281807e1482768c02d1da149fe36f879aa4f70c1c00e4c7f8bb238625f4cb5b24f62eba52ec50714ba49725f1cbe9190e2f8c0738c7e997b025c061456f8ade0e3a5f4d27d17d203b465e527d81c2038c5fd4dc18786370293dcbd1165e1b545cb527986260e3a93bc119028a053c054527588463f2a939caaf05ca298a938c5070afe063492e51d9870e0ec26b8c38d1e89345e68b8db305f235c2513ca27097a28a2677ccef05f24762820d04117e549be1ad8c2ea4db0ffc090926b872212d291dc11d09612b4e08f9138832f17640cb8e3a942b180c3918de924d22854569923aa4d30b4c16c8a78a4cf490413a523f8bf63a6c2ea5183a47e460a932c305248134162398d04a4c70a7c05185d4a06b0d8481a52618bfa3f3a92fc5230ba209ca92ec2090afd496e29185d104f1490612c825b00393a6e12f925a8e6f00f439b42bd857a3a6a753ccdf2482354c7538d7aa4b7098400e52598b4a16ea92bcd8d1b2e0d8c60a4ded8bb237b283bc5d920ed49560b6914ea30729dc1768a30a29f0f442744b63897e2d8a59fd14f230611d459f5253853649460ad829ea49f00740ba81190289493653c82d113553fbe7f7827904b20072925caab0b222a9a0cdc19b041d492608c81750285491e2fe83fb04c21752569c6110c1e0bb45694a158c2228543075233a4662be250ace2705ce285c25e8a149c8717f4721524580d20eca921c0d305313d6e24c8f5b091d284e17382eb142546368c68acf08ce2be28c6c46d231948ce5969232a48335ec6b482f919f121a6172882a90b7216c43484c510b946d623391b490db21b4433c4bb10cd) (ReplayFast.packedGroup 6 0x3caa1aac41900360d54795cf2b189d3bf601293249b9b0ee41808384848b091434ac1e51891091662182451b9a313a122c24518aa3b1498b42459dfa0dc46264185830a08cc6268c4125fe00cc10982450d2a068a77ed31f0d4937360a88c4b029e08e40a9814d1876315c61e82811f4a37343328e55209e4c826e6d00b1dfa106462a8dff002a0d320e7c045050237343288e7b0d12002c0e74dcd800a001c6e653298a7e4c9e1b48c4ea64b31240ee8c40a6471a2c70180c501860a047d2815718954c869268c409f471ca47d14f2b82be3caa98fc10318914c76623931b83da312298cc531039109161098244a62f0d6c62652c1829a30fa950c1091891439e1d490e6a49b07ac6244ead98761704756518383ba31227c7cf8f184e0d8c6dd4f8f86ae0d7461a4b3f967e11b423c8473109d2aa692682cf1f1d299e1688a6694af0fbc9724939929e0b3c49c481b8492206a4c2cea905a60b644c24a1ba5822aa41728a569277294c58282e5154524ae4958a2b05da29ba495c2eb05ce2862493d2c105d60b9c50d4437886e10bc2ea486990d224a449682ed12a121a6493892b05ca24ea41fc81710d220fa40fd07f03f1205e40b881ea03f460c80f51299bca294a63dca2905da29b23fcc0eb01e203cc63d46e98dd21fe2882c78710b1424e74d8f569f67036c2fe84489f1714fc1a94eef87da44a2754c2d705ba0b444964ea7a126208416b87fc99573ecc6554cb19d4e32c41cf8c529d4f0e841cd8c50842f085c7534ae181ce0312338ce030ce219f40618eef02292a260ab80a8916f165c95048198fce23a405788ae902f205c40c4787a20a3e2c45b44a187d61e1c2504a1785ce0bac50b4a3d947a2a241728ad0951f2a3c52182e515c1044e04d86470c861924330866b0cfa3b247548112a62b0db46e253139fe60cd2988cc3706d2371a92fc1b70562497a987c3ef22b54c360ea81f6a6170a9c794c2551e514c26869913488af0fa422b84089c7b0a9471e5129870244a42505307890a477a982c1e104414c0e2e685d10a854c06771857c992b038c64a506586d241928d4c5f12351426e2e6909aa5ff310428d8c4ca5fb042402852fb826605c296dc5f30a1a4b6a8f4c01b0032099a7a6cebf045115ae1f6838123d21c1c2b54349865a0d247a651b9843a46e297cc019040a099476c82cd02560e3a97ac20500da089a40dc1af04451fee97a89c28faf1fec40d80b10fad4bde1eb89d0a5eb0c8c4d841cb8302072a979c3ad1e154bc61d583e0a5df060411681c8a1e343c44f650dda1ba2792976c3af1e154bae322805e936b26d456052e993920b5c56a48ed91da02bc45a488193a602bc432486d910202bc4ff485b90b621b443b407f812601fa973c5fb05454b961a7844ea5c714342bd52e18a1a166c2bd52df88663b1a96ec20105994b6e2cd85429d3f004c74f52d9865a103a7cfcf9f003942b61c590aca5af17cc2cd8544a5ab0fdc93c471d85f208bc38e52d38036004c8c34ea59d4a3a8a968c3ef259f17f4069844aa59b12f481851ff87d2178c73f84bf08a647fa72bc0971cad4b2e01a806e9c8f11a47234e219c2a0fa47104fdf87da3f7a2b6c5870ad9250e2868942a5930a9477652c78b2e3c0a962c23903994b0e2fc919d12ba0072960cb0d14e20bb451652bf8aea082a20fc41f1b813b562d08ed50b454af604d80c2a577026c08a52b986160ce295bc5a10a894ad60cc82089d4b3a9412152af80224aba959c05700aa3172958c66d0cf101fe118807ea55f006419c4e8b80360064133872881833a2c0604e4f80ae08ac1098e4e91f323e43f3816d11b1340e4048805097e205226dc4db1a054ab60a78144a557037400880508fbf12fc955816d02d21f7a955c82f02ce23423f6c7ed15f620fc0b388e08fdb1fb447f816510ed1fb60b681690fd94aa675f81ee9c87257474d8e42a54f00fc0e052a5856606dc92f52a38ba2148a802c2b11e513a1e22e8e869fa706dc81e495d8a1e0d2c2a449538b9e401425a47f59fa6184a3f9c5d30b9a1122374c6e90fea11a43f947f992aa257423587f88dd311dc2388952898f131c08a866d0dd10aa612a82a8a54314342a2529f871a12ba94ecddf03e14a6e01f927aa52f133c77f5171a2e2027c00e52918c42352a937c0990229498627583dea49f15d42d051898a0e15ea8acc50d1e4d0a1e2f182871cfd438e09190e2a0d341a4151515785560a62834c2e30e69027604e8097081140861f484269f97108c69e4f058ba2172414f4ee58692149a738cf27040a45822dac5b50451397e0c0868d211938e601490689b83038465e4d93897237026bdc0690769227e16b889e80c302140304d5381063c12398c0e50e611a66022869899bf01547e54a5d87b6165c1c84037806e38e250ac489082117fe0b484e48887327460980e31991048625e8e32812b0254083c1b724b50256083809500d206cc78b40958c46041c00690210932041c68d915d012a415429485210ba21724284834f024217fc8c0801d24620574221815f2315110e15c84428bff126481d801d01b20ae48c484439b060d6c6c54121820e025482a85210a120d3c28390211a36456409084991d7e460415ed04324de309a090d15d0a42142400e834f0932035c81d4095a042041c68d915d06520254282851f0242)))) (q (q (q (ReplayFast.packedGroup 6 0x106462880591ccd045e0808bd5004a310c08b822d2639045e61e800b18a60ef40808bd500fa01d46278cdf083210741a68c551892005497e410180160dec62940c1818203ce17c931c811b0094621800b18a601f404682391d6102360058c5300fa01d462780251886016402a807718a230f4186815502ae30ec62581cf08320d3203ec08d0122064a03ac00b06c2314a005c075188e002c98d8bd480eb002c5ea807507ca1364079807d0b5631640808116830b0a048464117804a310c1168c49004a310c0f58c41030218740e4852b0b45040606f8245187e023c0128c430d1619f4950817318aa0be46248c4b01fa057c61d8c57083a4c8a079c07507c20094621822d00162f5435280511bb24bfc2948013002a007c620818101e607243438681034608441098c4504160ed42ba857718b246142d58bb281e714ac29880f280eb002c5ea924d00e903ce1a78c4e80fb0094621800b17aa49346208181047e07c41228c3f011e08b402380df021203f462a8c3b00fa1a5c3898c4b02ae057c61e8c5700aa10743289323039a0f0c0e48c4f18a214ac7a0407d804a310c11686610d12071c0e482810a5614c46258c4f02ae0d4c7d28419018501d62d3823f00162f5401281f100ea1a9403e8109207a31546fd8365189d01d697f807480fb1a9401c810918aa0d946278f0d060a427a03ac025188631040c0823f03e2002c5ea8245187e023c1168c4d030a00cc1ad8371188a313c62a810900a2004c00a834f0a560724343868f0d121a043808697034606942b18713042209a43008c4b04120bc415c400b804a310c0058089187e053c0a88c3b18960a0403a82a10cca39542e0852b258901d60058089187e022c62382ef01e631642798dce80174c9c0128c4300ea01f46288059022e03cc0ed8c4b1a1a1a240058c3b08720d3400c81011891002e11c82810e2e071c295800b1d5e0d4a0edc15102b630fc0738c3a822f01f46288059004a310c0ed8c5700ea3cac62c837d18aa045c1ba8ea3009a3134620801f00063c341828dfb0bf210bc29585350baa1c6480a916d0466311c10d8c44822f01640128c43008e18e431f863d0cd636fc33e8d0d045a312c623815102b6055c2db8c3f187630f41f28fa5093e136408b82cf02e501f68278ec71e820ea41ef90fd08f61434989407580ea01f462c81db18ae0f1c1e18c4f18a20c341ba8f41189a0ea41ef8a5d07c1076e0128c4302ba057c0a98c3b03b6312a03ec07500fa009462183cb078a315c0ae815f1d5a312a0e6c07d004a310c29883c7039a315c0ae815f18760a0462541db8a9630fa012c02503b630fc1228bd505de31641ba8369189a313c29f8dfa83b718d401280e705de03cc61d8c59264e14fc21c8352804b39b4012808f0116064e61f824517a900967528c4903ca07745ea8c4100861a542ca864118ae18bc1aa8c4b045e36fc62880251876053c61f82f9212a3b043908c45042231640c992be804b31240f28355189608bc5ea86950c8218bc2ca8c570c7a010c01281dd18823a94335865d03b6091c62c8c3f029a0ba47d2824320de084c6278df118890d56752865d004a056c0ab8eab18763e9462781db018631641aa8fac85d3053c0a68151054230ec61e8fa518960ba417280c300aa045c26186509d57056c0ab815f18763e948378c569d4b18e434a86348e4308c493a46959cda009404583751d4631341be836918823154627907f0a7e3c3462c843903b630ea012d183004917061ba8369189a37ec62740259882009473642a1829e053461d8ec91879009634a8bd5004a09f4045804d0c7219741508c49052230ec3908247258230f2150c15102b6055c61f82a1187516560ae815f02a630ec1238c3e81e731542e080f3029e30fa177c59505dd1a4e18784148b2b0f2c1e28c5702ba1702177c693188608ec29782ef187617040738c3f029a054c0a88c3d18ae312c02a860d0502073438b868f011a1aac629859509e6169c1f242ef829e30fc07982ef18a91a4e021804b03b63aac82b8c3b189605540a78c3d187e0154044864d18921a4c98b43c587920f2c1e28c4f18ae4b7c62842ef86d20dd46278eeb1899076e0ed8151187e0bbc07386358d2a2f520edc69517aa076c02a8c3d029a30fc073824683b72f54625823d03b6039c6248c3f03c2054c6238c57011616ac1e5860d20121bac1b483750b2a313c626852b1bf5076e5ea8c4b047a091c61f814d02a630f462b83cb0c6a009462081db1dfa022c623463582a6315c1e5823d008a18d40458e6d9d72311a177c69502be315c1e58157187a01545ea80891d56402a123ceb9048d0a861508c3c848f4c7c62c8bd50112312c623822f05f23a9413e82ef1cda182c31782470b4e4ca42d14ea597aa312c17c822f0112460c6208ea5042631146f89326a63f2f540448c4b1d72311c2d587130d2e460c31e8ea318813ae60f08c4885df022417c8eb905dd4c5e0f08c4705f249d62d582469dfb015477e8ea0a0af05440ad815702be30fc61d8c3d18ae02240738055201749d48058c4e9d572f54039823d0462312c623815102b6055c0af8c3f18763e9462b80e703b63104012804d0c721974755906f0832313c786904f86ea3132805c05519be3a8420c80271e1a3132795c043047614bc38c864d0006415a1aac3550a7e) (ReplayFast.packedGroup 6 0x40ea403c1a7036200722cac595109a02c440348ed8da23f7242bc85711da02b405589c290af215c3f580b1102525b617582e712d926569428994989302a48434c478abe486a622cac90b222b2a621c5ad09d13106439883b02d21fa261fcb0112770b5c4fa492b925624ea462ca6f05b6231261ec55f120530b62e685d321a1290e2ef85d9148517ae52085eb14c52f3e2b08b9897772f3c2ae8bba874712ec1e883a2972f2d8c5cb445588aa43ea4b4c5e312d130861e0902a97a30e6c6e645bf8bf216fa4c2c21113092d461588fe4940f143496b4a0588fe4b424aec5f912b9280e098926e93f7014c95949f382c633ba398c0970e6127a613092628b5b0efc2d641c581c207124e7c0e524f9212e4259220937f11a48e449a584be45aa349c3050d25263e8298cbc903f207c0fb497d81064bea458cebf1c563dd2407c22d26311da601e8307075a0ce23b3c23d1d3915d62ba8e0e8e4f3834186834d0997132c1ef405d810a3e7402e47158b964262261c4c31f1e0d9c1af83591849130e261871506e60dac61647159b6a0de461044c3898636da2ffd0291b110aee2e485d1238d02f638a8a030c361c9c4f489a5140e02f415d85ff140a1c9c4f48473140e1d9c39389e909ca17fc63f8a048ecf1d9c4f985ff0abe28123b3c72713d226940b488b10e2a280c2ff83ce8e2b169c5a885ff8bfe187c50145ff9ed615744f9861f140608cc2ab89fa8b1f12fc80e458d9d0a411a29ec5e506ab12f480e42bb897e12f438a89ce82d717b481e81dd202d02f625c8727131e106426b82bb101e02f45018bd10e4e27a422f8419140e379c74387230e5637a437a90fb1c8a26fc45883f106a902f64c782bb12fa1c9c20c84d7017a12441f8872713d20f5c2d3841909ae281c0ac85a107ca12d496f853c817b1c9c4f483d70b4e203c22f841909ae126c50387670ed2054c0ae81590b420f946898cd119ce374c0b58167017a04542c6858f1cc114f66e489fb224615744f942bb8bfe280c393898f0832135c4f48a0708b6158450282bb0e7e43ec4df83f123b50aee4d28a030832281c39389e9235e39fc29e89fb05c60aec15790ae8bff1c9c4c789e90c3e281422e85ff1162281404a855f13e50d564d2853d06aa0aea2ffc72713d2411c39586f50bfe26924c7c72713d2263c30f8a0508e626947f1898f0e4e27a450382491c7641dc39585830dea3ccc2dd4bd18c3e28124c7c9cf131e27cc5a885ef260e280c5038bd113f6446439f86f5187e30f44074c3f8e4e27a42288e4a987b1c9c4f489a523ca3d3c4df4bd18bde1414798834b087640f482a85d5134a00fc8b68e8e93bb075c0ce498f8aba280a393c7270c4645ca38ac2cf05b627744c78fb7116116c630887150b612f26236919888af4a3c82a4403815a100c22b44c38986371210acd5518f208546b64bc5978a2f242c88bce978b161c2c58bc4979b2f345e9858517a130ee2fc844a985f134491d4bd58b363c0a5dac5a30af1212e230884a966746d48db884f08c62cca5cac4f307bd2e16282915a970747a477b471b84a61c6a5bec3f71e852d7e022804301e92c6e11c854495df1174823453d939e26944c782e71cfd06560ea853d00ea065413348cf86420c7c58d488f815602bc467488d95de223c167888c95df0b6475a4a5d9dee0d324f1c0170036464c71b833a903320644f180ad016220324f1c853015626f2472c58723ad22ce1e18e90907f00ec0a44817840a4432390d2410ba91c765098a248e3312f47c844a3897a3f342514713a5ee2722380c57f0d22089a34acb63175d14665da85190abe15645d94519976a2efc28c8bb523a504ce00d8208805b00b404181331f560452347c205044d198e0d88f168c830fbc1f9893c8c7b033c12e9114854f165c8ac427784aa0a9c13b45bf8a1e0d2c2a144098b7e102231ccaef13c518d60d792c8837706ec7b2462f94d60b5446945c189aa48f22dbc5b7015a02bc45945b791d602ac4e045958aee239405589b68aef02b405788a88ac7331c64d80e31821152e25d8b7c8a6f2d7c25f8b8288872e145b08b9481d7110c0758c7d01e22f9a075c0eb01ca2f72264c5cb0ba60a72261cf8f06de30ba252c3811f2e12921d1c38107463f7a232cf45257215e21e7c61b01290f161f792d886ab097415042ef871a15e2174c2ed04a602fc23281968543319c79d429ba18e27ba123c2050afd09161c5857e8487481400e42398ba2172414d4233836640f208bc08f022d076e40b883f05d60bb441041cf82761c720e6c0970502397a0e3c2811d6e198c96241a5875601bc00a8390832700f493d418b83163e8a0b9c4df0991045e11886508203141c29340f38aea083a046c0a5014e0232060c2c9041d023629c85410ba901f6130809f052e0b2203ac5372525009617c8e4e80170094621800b18a601f40808bd5048a30fc0468c5702ba057c0ac8c3b189630f47d282390502015403a8699079e030203ac08d18ae057461d810117aa091461f8075189e037c074805118aa0054766408d82022f540058c53011a037c028803906da3132046c00b18a604045ea8245187e137c1de807d004a310c023808d1876056c0aa8c4b187a08e402a86530cfa03cc0b9408d8016314c1de807d00ea313c0128c43022e055c62582390502023429583531e82)) (q (ReplayFast.packedGroup 6 0x3a6c0ea909b0bf622dc796857321f9390e0ea85fb01a60aac7219243009e4a324c5c55f13152d1e0ea85fb1d6102e6213861b0c4602e258dc623084d241e0ab84b084ef157c42f423990fa2d1c2018906817307542fd823904ee2c6c05c8eb184aa0a9492940b99a0a272c05c8e7e963738f44d24277847207541558277134a272c58d8e7f8abe27924e5c55f139526962af89f88473075411c82d71a0a3a0438880b90abe2b5a388c55f15e102e671d87230db237a42ec8e8712d212fc171858318aa02e42a346418abe2d1a215c55f10f902e61a092e7017210aa11cc2d71d02157c30087111e560b8c15581d50bf63e5c11c8af115ae2b1c25f8e7f0c821cfc37a89a522d23ac455b4e818abe2c124dfc8d705c2251a319c4730abe457a11cc4270c363a044df82391fc63a042af863310693f8e74089bf05ae08e611c82a50abe3f364fc89e5139638ec22a872a847307542fd823904aa494a11cc55f04713a06213861b0abe3a02795c2ab03aa033c14c4e8184ee0aac0ea8e8084ef0aac0ea85fb1f2e09da319caf10c662b5a740ce8105ae08e64fc89e50472272a740caf115ae08e4582493b8ab643cc2ad910e92130b5c584427784aa09dc8438f2a88bb0b5c41d44278abe24ea14fc2df121108e61f484bf08ba17ec21385d104720a7c17180b923fd109e2ec85fb24e615141a08583084e3a0481845bd8b7a27027d4cfa91f6b0b5c7d5c2cf13213ea653a82d1134d3e9616b89d09f3f3d4c46b4f9d85ae432a7cbc261237d24ee2b08b011c7a24ea7c8d12b13753bfe40582d710692c6e2fd8e871dfe160c1718b1a9f1f0b5c167898a9e633cc45374f8d85ae262a7b5d11b11ad3d4e16d82df13413cc616889a09e5749cc77b893c84ef06d413b4eff897e117483b4e5793e2240616f890087f30fe49044d2180c60ce253fc0e11cad11360d78bba888f29fc0af8d20850f3df41fb8eff09320554226844706963d0205fc0bf050d3c5e62b84109dfb05ec0a2815502193b360cc820c9d930fbc9044ec19d7e088231bc0a90c6d185e2f9859b0c2d3ad6208841707e60ce475a803d1d193ae674583389d6b46b419c4eb18ae6090a757c69321353ab60ad844e9d571a940fa4ea582aa4ab2320c5cf0c813a8e75f814a95df055c89b46339f1a18cc5774e9d8a264332748c25705623e022c6c4bb0b193a3e0348f93029a0522742c37f258d39be0348d7b02920dfc7a94e6d80d2089a734c1d5140d399e310849097ab4b6c7068bd49cc3057c7a14e4f840a45841234e45a1c63ed2711c5d31f6933be677929f0039374e7b28257024642b441f8f49232d35ce6e185d49acb06dc7924d458b364562690c1bb1a251fa605c87e89a2742ac79d820119dd31e6193840e98df0814689824682f305e413c4c6b97e6305426f8c10988f126c1c74bc7835e3d925dfcd450a6236aa5ddc06904511abe35782fa94ff095c90349d7882a174c13a491fa05e173c7a148ff840a48aa479d2b50afd15061e883d714fd05e62e9841482c33b1c7a240d1a2824122046c34d011a041407b8541009e074c4eb408d83ca0d3404680d108660432046c1790c360d340e981d5009e14e42a0801d01a2412404682f702c1160647988f1098a23fa0bcc179069908562d485af1ae506861d88f0082f3013c0e981a1003a078c0f285390a8214fc6f880cd042a41242c083e502f2120c086458183be15e41d890bd04464b2a2b4d0bd044508562a08539009e074c29f81a12092007463c8fa91bea0e3c03481e524ce247c0ef8df123362f1a109c55d155906860e981e3009e14e42a0853f03be0d3400e81a12092374c63c8fa8834314fc1a681d3009e14e42a081a11e06412485e41a18a7207940ef853f03c60d3448f8df12336160409c81a10abe08842b089611a42085463582130ad106860ef8df1233607941a6891f0a7e14e42c081e3027208840d08bbf12c6085463585ab0ad315a46b241a183be37c48cd81e5069a247c29f85390b02013c0f1813924ce311c2ae822112d60684690413982722eea4ebc01d07f6054c22449c9a2ea27244eb407f877e01fa042c08518ea024c6374085810a021c6b34e0fa5aa3b1a6f8c305069e1a9401c81df060a37341a6847f1bd73d3c6e64dd3845237d26e6d03d067537261ad931498c3014c02c8c609b7f015473744a9895249e2225c5fd089640ec2e98d84948717745214db585da29d26c2cd851f3d33be1ff83fd003931262e78c4888131b44204489fa26a228444f82051b6a091c886826519de09245d2907d100e0e244514cef9142227c89a8db5048e43cc2ae8cef115936d689a88a1113e35561028d138ba24432686c2051c4533be89a88a1113e06cc34792f3020122d616a82d11169325664a8c08974b081411249efa2122e92095c12b07fe02a24e4c9ef098a2722673d1631739337e6f28deb1c4d31fe09a8f2c98f3049c2688f7c8fd30fdc22440b18b6e1fa40588810979b374c2d58d6e809b008c04480ed00992f165e28bcc98b308148c44c578ba60fcc1fa91fb04f131562e685d10a89314e101819c825b178425e8612814f04b40aa80a700324b9207cc0f902f9314623e83c480c301847348e74989f23744d380ab10752f66976822891df03a45ec47878f0e441447780ab1389313606c80a89897157c572484d869e) (ReplayFast.packedGroup 6 0x2e45fd82691dda3ca47a881b319f13d4630084990172148c06d884c9e5302e40eb8bfb1e5206cc44a4f2981a60aac7768e430172075c5fd826900fa17dc79483310652115c8498f9705e642f47a5ccf91cda42ea794c0b903ae01f406982ab0bee148c2b78f51252a00e401e82f303f24344113824a9ddb186c03e48958ab2225273cc2690ab22062721c0b90a5214842e8850910c201f42fb80d923160bcc0d98ea897f72fec05c4e378ac23bb203ec561017221c405c807d1cf238dc77685fb0a0a24f60ea90171c8624f271bc561017238dc28390d300fa3ca416e855912c93ca605c8ee90a0e39e42fd81d5202e0c1449e4e379e520b5c03e8e369e5301f405c85a1222139e62b080b900fa39e45fd88711ddb15644fe4e798ac202e403e8bfb05ae38de2ac8b08912b0b7416882df1266387444a41d78bfa141c7928ee903ae434c8ae8d1190c24a6c7d1830904ba23ca684c5610ab239e267cc5610ab2479c4fe4c3b921227f25fdc50503aa25749238b3da07a21868ae81b9003901f6311807c851b025489a423583e607e41468fcf2179075e283924680fb02e4300809503ae01f4438823510c2449a11ac0b922ba18042288b3f1a0a347c8758de1046a0072438c2a51e51218630080b9012a01f40eb817d22ba15644388d1f21d6378474d801d1a12218411a835108963444028836917f508d62fe823490c3180404a88711a3e125c2fe80d910c20b8c7ab82a323160784294834f1cee12e483b85830b764bb4114913490e305f424c88191876321c225c8f902ca05a4438428b82d2453a03ec0b90c02025498582ab22ba01f468f90eb003a032c6f08e9b015244d486982490366088c283929503e20b0c85e407d81724c2c0eb828b01724c2c0eb807d0c02025471b8559089611b459e444b81724c2c155844b19f20d446c5835b06d2360c609804f066d112e7a882ab01a64b3c426844b1c870c142904e378c0202e40eb807d012a0a2c300848f01a6114415580b919f2112a684c559187533e6284930888973d44225929505c6218639a84b9069e3d62225c5211dc2148a1e2c40d0ba9085e4518224821f14a429183331e6901f60eb86010172025408783c50896341471b915d1a3605f46a6807d054a214c02880d517c501f60eb844b0172180404a810f078a38dc0be8d0510c201f40db88531bb233e203ec0b922ba346c6a681551c6e14a47928eab1dda01f414b8853217a33e475f81e30442085a430c0b90c02025408781d7078a38dc0be844b1c8606dc4298dd91a9d214e2ac87e710a6203468488609c8702e429192950ba2173c544845699f3304c64e80ed19f138de1968f7925b1112e1e281d70172457468d844b01b2353600e8f35125b0ca429044578a520ca471b43c5821e180405c800d09310a2e14582d71a99043e05c83c50366180408783310652025474d900522690f1605c810f06620ca48ae801d01960aac30083c5001a123c291929502a20432087c601078a02e4006848f0a5214842e4919105563cd47cb80cb03be043a1e2c0b908ae11fc1e244578172075c0698457089721342908329066245741a7844a909b142442644578172075c300892d06520cc474d915d055600747a583fb08ad24b606985fd03ae02e430085290a42173c2e885092316115e1a7815f1eb50a2e2ac8b0c83af02e42fd9055207a141401f828b03ae02e422b828b201202e2145c6010172415481e803f0a0a24b4721828b1a3e0fbc91f492da0aa40f401f83291d3600fc28281ab1b09075e68f90b103ae24b2804d0550a0a0ca449e428b866e3d4424c895d051616fa4d6c2d7135926fe44989be9fe3156457e4f319f1e3cc2538c2d722a125264a482d314e130ee61d88d88173156405c489385b60b644494fe3849241f27e0c2d511ad29be1688a6e9e570b4c5374aa395460b3c58240b98abe02e487489f10c6a3f02758c2cf05b224ca6f7c2d71401273616b89cc99cf09241028fe898770b7c4d14c2f87de113a5a3c559176d2c6e6738b80925f0fdc61748c185b62302496cde1247d16060558580911b223416d82e105aa24b2388caf1259a2b922ccc2d9125d14e60aa9096887f173c20844278b9e14e4227428b8a7e036c61d40b9884e02e472181d50bf622dc300828b168e454c3888def163639fc21f85830b3226941678ded20ee262c17184b904ba4b9c79590091fe110fe21380b9168e0a2c58d8e7f1c8637bc38891530bf6075445b8c550a8e3ac421f8f2b82da186c4d28e3b059e1cac4c586f518fe3dc42af89d89d6307542a38c55084e02e45a3828b0e2217ec758843f887e186c4d24eb18172390c58d8601093207547584def8abe202a388cb4705162c6c2398e7e8517109c05c8e4305160b5c6f784770c461c42145c4270c360b5c58d828a9897157c563428b9d0202e42fd81d50e220a2c9128c550a8e173c21f8f2b08720a8c1718735097a241c6254f2b8bf6075405c828b18aa151c21f8eb1a44a173c7d94def8abe20d2145c711084e02e47218e3b0e4637a42ec81d512ba18042c1861120ee4b3417184b918960fdc14584991d623f8a145c3f70bf611246f7828b1e5510fe25c843f20d140262e7843d24e53fc677d8ff09bdf0fdc77d8dee9fc70fbc0ea895d0bf622dc7968efb072239dc2b992c29e57075406d82989d63))) (q (q (ReplayFast.packedGroup 6 0x16ec20183f309262eec1ef4493a5da1052201c40315a64bb47d8440380ce0f7a03ac277055602e420184931c560aac0d880b9049201f430082b900ea0d2c4ae81df0b661b1681a8c1106d2362203ac3ef22da01d490b44938bf2100c0d881a7049201f430085bf100e45b48248e2b0572124a320c3390829124e2fc921701ae319c2134403849201f430082291c5618c213bc2ab0c3601f42af80b912560bdc13b86330806069c0d88de1082a124c2c18ded160a0b5c4d244939e1a151c0ee81df089b35dc1b48c088807186c03e892b0172100c2c18ded1545100e12485bb044630b485e854714ba0d341ef85cb240509de2af82ab0c36092405c82770c0201f405c83ef0bf224ac71582b90806177c8688603044a1c8c75f869f03ee070c8c7828504a6262a215cb8d09762dc2155c2ab207a06dc07ac0f50555032609280c8880728ac1678a1884ef11cc23c855f0c6638ac43740b9817208cc13b43c59c3a0a4614882cf05b224da148c94d05a629d213bc2771fa602e213bc2770ac247548be8277817208cc05c8fd3017203d6300861b051902e62af856101722c048f180cb85ae27d40d782cf1eca2a7a05cc61b017201f4065855f0ac203d45e08b6d14a209dc58082eb05ae1cd44fa84c517120b3c16d8a9f088e240a13bc0cb0abe0a4211cc2e11879032e05c86010196188c8c040f58abe11842368b348197157c05c807d019628dc3208b3518960bac74386231675032e05c82ab0abe01f407a8b7114a609246f287250da2468459382770196113411c4277878a09cc4d240f58abe02e415586c5080610ac13b849305d61cd474384c5059e188c54a80f5088e2e02249cde50e561154249427795ae09dc66f8de50492160c39585bb0dea0f343118f3716c9100e03e8a3f103a100c6f346c581720aac2af8273085701f452186030e5610ac22a84930c460b5c7e6442b95ae0b5c4e544038e5611543118a4681eb21bc47b840316c9032e5b88641134a1b1421540b98172157c2b080cb08da186c5a140cb817215842af85f90556186c61f8b51160218742b0855f00fa29446f2872b0dea19a443c8b430c022f3c24c91e502da12e4274836d06f6391c07a87e9171102e615580b910e2157c2b080cb08da09cc5a1487181720aac4388895035e157c2b08893178122562af80b9055601f42b0889514a206bc6f287230d3e3d9403e8a510bb22a7c12982ed1bda0a142c181c318aa09e244ac87101720aac0d788938492206c1148ebf03e63d9485e487185562d4405c4273835e3a44158881b185a09ca429c31d164518c675f82b903f102e605c89a5078b0b5c74040b98172157c1e2846d05ae26ea1e2c46d158d02e62af80b90ac230fa05cc55f017238ec3918de9078a0bac85b84b90c463e3c16d82d7115a39fc7db812113b10f16155855f158e454c57f82df11ae29bc1e284938c462bc21e2ce3b0e561bd41e28ab70c6245a48cf8ae4878b38ec03490b907d63d8c57240b980fa02e2155c55f03ae0aac4a38e1d11250aae16c8e1d05c2235a148c5611f7d075e0eb8930851f158408741d785b23caa087c96105a62a7a065c47908da214205cd1f31455028e843854480fb02e403e85f70146032c2838ee91a3e0ccc74d85d522ba3782065c07d0c3a02e4051828f036614a419990ff0196075c300810e851f24f405c8eed10e23ca211ac5591549043e24b8f3c819702e4051807d019606e40d58de1021e0cac20a410f837206ac6f085f71d360a3a065c0b900fa148c15580a3021e032c94a861b207a4c2c11a428f8baa147c20a419b8a3e0f12051c07d0bee02e40cd85071cd2186c7928ee921a645740db828f04c217540518d0923150a3e2838d10833702e4438819a846b342403e419b80fa187449e80b91dda3d2c03e80b9046a0bcc1478f57033614a42b7803d044d0a3e11a8291051e01f41798f13127a075c05c819b1eae39b442981ed1d810a4603e823505e602e40cd829109263d5c11385c380c615ba249c291017214a403e823505e6066c44a888c852302e403e823505e6066c3008eed03ae3c4c83d8493127a3d6c7368cf8846b01f42fb80b922ba148c29485d11ef208d414882a302aa4ab42e1888d2026225678582268523078449e8eed017214a471b856f007a08a444a42359ef202e42948eed03ae1804789907b092624f471b921d046a0a440aa92ad02fa39e46578c87192214c42258561161108d605c852906623bb47bc85230a1217448ae8f13127a075c03e85f7054607940f08853046a3fa467c48538c0241ec249817d17c6214a7bcc0b90a463bb40eb86011e2641ec249893d252a05549568f5b9c6e39e464e4f579dda24f467c4f1380fa18747894d0985e63422789c93d00fa02e430d8f131e9706cc794c8951c6d3c4e49e80b900fa18040eb848f0c36148c15d8f1307ba02e4294856f00720622789c0b900fa24f430d85231c6e0aac22b80cb252a0bcc0cd8f4a927b02e4282807d0bee075c49e4e438076052a5fdc505202e0c1485841d79dda2fec05c81d710e238da0ebc07d0bee02e40eb8f291c860ccc1958e9b1ffe142c28f8f3501b23bb47ab8f5b0c2a0a8c84981e503c2088c11a8f129eb72fec05c8f291c8601f4199832b1d363ffc79a80d90bee295a7abc0b903ae2fec44a4f51899e3fe2794c07d0c3a) (ReplayFast.packedGroup 6 0x210e60d835718390f4e423887307a6210a51eca3d17fd22160718cc490f722142ae887a908f0f441eb884688c734142314871871221c2521ca430a5e14c46c74a439a6a14b469f4a3f9baa2cac5ab922f175528f669a83631a7128de2d1857a8a73056c29c4a2d9b8615ea511cdbb06f6309a50dc305031100860118021001503d62ab855d01e926760ee90b090cb21942ae8b6f171613145e1486596f62e4c2628bd28bff17fc4ce903718212136193884c88c7118c23a845b10c9118e43a846316d5286619683dc8a97108c6c744438a96110a50ac5d1062d28460fe8954920b241416a8aa093e70b4c55649cb87a22caa485c90b05aa2ab2221cb69175a1314221454b96c2152c221499da04e0d5c605485f9e6a3a6c7ff446188f2118442f493587e2272c18384b488e34344736446988d211dc2388ac4917322e449a47e98fd241e22ccc99d05be234a147c28f059e16624f8c46108e62d924f1c17b0296018c7c98a1509123ff24a2c23322410a3e1478944909b213413a49cb87e249aa4ddc0950c4926e616c82d70fdd11a641684691065269616d82d70fa9267e16b89b8931b299c4cc498b82ca2372447cc89111e20b24c2d02d24f64912460c985118225ba42acf65111902c605885b710a923ee12488fa930b0b5c8bd495f85ae20124aec2d90fdd1fc616e87f091730b6c16788b892a30b6c44e494b98ae10523e9c2db05b21f4a4a4c1b31dc923ee11182291bbe4aa246ec8dd02da23ea3f2c7e521923cbc578489386a20c3c207484d8ba6224a11cc239226917ae282884c884f172421345dd8bba17aa0b9c3bd02e5251e00c926c925b1424496493d80aa318249bc3f32405073602381cc92670adc0864929808e397a47bc4b913e519c604d86708e63008c39840138026278a460c2dd12511f9646b87e502da23da455c2db218222aa410d08f118224ca3ecc82105b60b3c3ec47db8fb60b843f84935941e0b5445d48218fb60b5441048d591aa0b545364933a11e29a2498c93112960b4c539493185b20b3c49a4927823e47ea48ec2cf1561244618b85cb0a9115362fc85d10a9a4902487c20f044d23d61078e6c90830c8418f884082f323d40bc490183c2088a47ac327065e3fba475c321063e29ea473ca3d14460bac1678a10918f393476d48c5835206d479e454d86961532457c60108a2104442548ad836a09ea44ac2571db606d47b24273869609ca449c573248121c61589266842b08545e6486f94e2459c8a8481d91d60b6c566419d83a606723f4c3191cdd1f9e46282cf1f811f363e78f190f991d9606e83f508210676100819c8e23161c5db46b79fd60b7c892445d88ba2042331cfa515b918ce5ae8b1a8c631adc4d145c382aa042a2b7c0630cc515a67a98f6a8a6f04a429b84b30ba6319a29bc129096911162b481f2880704d425942ab924e286a14fceb11291042629b84bd16cd03d6084895e8193032407a412b84ca04aa147c2d314d909de13d81b524cd09ce2e9844484733874081cea9130a243c48840c985b6032207ac8e105c22542064c2d9113501d603a80f50c0214640648103046b434c2e88f66820701d407a85610ab2259416c8b0881eb0324083855f00ea1564064810301ea257a084c2d31539040e03e80fd903606bc1248ddf045207cc0f882b11d7d03d616c8ff08193032403a86010abe156407a8e3713e20f3c2af855913e204242ac88e681eb15642b08075121201d407a855f0c020f3c08140f5819203d403a80fd0213042410bc24921aa06cc785822882130cb486a410385ae3fc2065c2170445032606580750abe15842ac80c9176627f45a590ff0366434c236852909f2142418c807d14aa093c2ef8b4b053e171c30183e907d61c945b98b8f0da2408c43f82d1046a267c0318f608193188c06440fd8ab2157c48040c9819615642af8075019203f44f8824903662eec2e1822881fb18041e785590abe01d487440c98196156403a807d0c02032407e88af13ce434c12490d50366389428482291bbe0d3c97681f103e60ae40848103134605a470440fd80ea156486b80750192032c2ac807d08da08e42ef82730eca43fc36882df21a6092486a81b31c4a174418c82291bbe408c83c803d03e207cc3f388f50ade353407e812a84e7156416f82d1118d08e616b8a2c81971564065807504723874457855905c2247211cc5590ac201d407a91e68197156403a80cb05a20b7449940cb8ab201d448e82d3131903262ac855f1cad01d6064823300ea15840658e1d0df9032e03a85610521032603a85610abe03240658b00819301d42b0855f12c20a3c70e823880eb188c1558233055601d40d780751eca0aac03a8249103609cc11490bd01733afc0f940758abe0aac30d80b900fa09dc03a86331486180c3918de9080618c40648583162640c438884b918fd1c466f690310e220bac43840c9834e06c46f082490c0216ec20884970192480c1ef463180fa25e44d089a51cfe42fc4e540c9834e06c46f0880722da0322201c2ab0c3601f403a8277049202e430082230452080431884030fd200541f985b3103a21bc03684110236469a438cb5d148d21be0fc8f0102ea046c0a2481d864e0ec48ec84d702691fa61a687e91bc245b4064801c8fd3019c01e803507be124e832903e8807092411182010452)) (q (ReplayFast.packedGroup 6 0x1132087c27501e622340878277111a03cc2df82730b4208246b2817484130054589838909e249120bac273069611ec2788a4714f5043e2418efc81e738a4079827681eb0b3c55e40f381ea03cc08781751f0230b440d4175911a03d430f809501e6043c03a8209060a05d44b1855313e5082600d820d00ea0bdc4eb8dfd0c3e407c4b184e1055616fc104855312cd0aae8c0848f1b460aac6ab410f8a26043c2bc8f8101fa0c3498144e19b4a3564155c32109c108269258aae821f005400c801b041228b207ac0f301ea4204446801b062e043c15582f710f635f2270cb5314222a1a1e2cb4f220e2d22155c88d01e603d48408075203e4a9400d8317021e0aaa18bc1af11e90aae49582ab0a9e0f12087c0f301ea3f4c446908100ea043c0ba8317060a35ec147c96b0aba258a0bad30304e9043e2879113062e23ca07ac175051e0c44182852513ae006c270871d05ee170c07a810e8b870f742ae85531652233c5d083d11b4113867f288fa82eb0a3c1888305111a275c18b80f305ee0d2c1ee857900ea05d48c0848f09c105d61a5830513ae0c4400a85ed1c0215142488b5104f605d48cb81df0b8523ee495855d052121ee14889310b0a0a7a426cca517be0dbc65144e1a03e28fc6d642b58a5e14b46a0428f911a138414782750ba62852147c0f3062a0a3c889888d060e005400d82b50e3b06bc5a88a4716c90ad61ee849316de4b2c48c428f860e0c5414780f300ea407c17b83dd0e3a2f146d58db106ae3692147c0f30a2615e447d830713ae0a3c22886090b9a17bc15a8b32851f0f7418389d7071a0dfc249828f16a2291a147c3dd109a0bdc147886990f6367c1b68da6851f24ac473886906420b4c16c9269051e1b4c53548fb860e2134189888d13ae0f7453d8b6f0932123c13a8b510b9a2a3a38ec9d70a8614942fc848f142503ce07983170e3a09dc18288f30b660ec2479c305115b0f941d8471d84ee03cc18b801b060a0c444eb871d11e6187c03a901f061e0bdc456834b0b4923ce963925d035e2d4447d471d81e61c742d08311062e2ed418289d7061e0c4418b834b0a7638042488b5111e51c76079830513ae0c3c18b82f70e3a01d42ce901f069622b69448b5c909b06dc080471d8e3a2d44079831706220c3c13a85cd11e51c76079830513ae005424c8a47137d0c5e186827681e7223418b80f30e3a187c2d983b3248a0ec4032884d04ee0c2c4aa892d115a09d413d85cd130a2da42a9829e930b15240ba81df0b860512456cebf24b11c76446831701e6189438e859d0bda167413b850f22f11c76952871d115a213419d895580360064185925d035e26146e78bba8e3b35ec13b8513034b04cc55640f3862e1c7430f888d04ee006c07983170e3a206c1c48075060e275c17b901f1446497c945895516d20694190887b1b3d288e18b8277071201d418389d7203e0bdc24c8b3f1b460d6c6d4471d84ee0e241c3859d0c4a17b45b342e595362bec1728a4a862f1c74446831709c322b47f29197029a138218bc2750ba6174418b4a1387ba288c5b74317862e09da488c50f1221210e0ef86c48e3b223438e82751086187c13d8b5104ee00548cb81550b46426c0ef814d0215210e13b8307142609dc18389d7091e223438e82750b9a2d4492f8277060e0c4c17b8b45151e0f7c4214a8fa596041407f814302b2113a38ecfe50e3a09d2176c2ed151d1c7613b871d060e284e1ef8b6e8e3b1c744468159246d1c7613b830713ae2d5424842ed8e3a0bb45098a6896ab17344468277062600542278155029e483a5a7cb59169e2d525b9c8650ac2157c5288cdf160129268129310948b18443078a45165a12f47138a4894e715642af8ff1176e337c52649bf87c229ca37ec6fd0aba26fa5b7d1651b9236ec1b08db696bb123c8c084d70d2a36ca5a2c92b0abe407a592cb5d164a2d125b4c07512c521c645688710a1a09ec0d4925c96cf143c705917896cb07640fa4b6387ae3cfa592c31d06422c925aec31f06422c724aacb5d12a92d0e5c48b4321f2240a5b0c6fd0ab626fa0b2c16702ca2be243ac87502d220f243dc36106b6368243cc87910f52d761698a869697368c1ba8c1e9677407c5e28d7c90f315842af8878905320f41678828966b307c1b18da884e71734139488d9fca2232591c61f09312c4e12b924102662c4a3edc9430a1a4b1c2cb8c708fa71f4c3ed4831906212f4419488d9c52223258dc44b106d2c4e2e88aad2481110e7498b8c821304242214ae5841228da558c5cd0ba6057c756442b89ae10aa556c3890afd1c462c28710954f16842df442b8d2a366a084caa70212153c5ae842a821304245c884bb16e92a9e553854f16352a9e0848ba28d2b2d8c34a8b9709762dfa4f9caa712cf0b4c4b3496b93e625aa552c61f0129258e4b182d31541286e50d887295473254661485390a62d0a54fd21512c5084e1098aa08c5b0fac3164a9d998e35e41408d3894f70cd42494a1b94360cea0bcc179093129d627883dc94e70624765887390e60df41b8837718490af615e90432089210e539884306ba0dbc6d34a739b4230641b18d9e94e314341fc4a6f8bf2143421b854887f334741fc801c94ab32c46558ca894a714349874a479bb209ea511cf17066921ce511836d06ea30d2423ca9f178221e452882e916d9) (ReplayFast.packedGroup 6 0x12e42ec8ded0566090c0fd856505ee169c087812f05ca094c0cb82bf050a02ec11d81150ce61bac297859285cb29a44978a6a821f05f43f382e505aa094c46982bf0222422c08742e5917e1dec3bc816719e201fc274429f8fb220bc49788308487084417b806902fa1f6445c84771bca1c8c3958de90dea090c16782db02da1d14465874319e2139427491f91bd9090e22687351bda048425c8583123e18ba0ebc2e5142e31ea0b2c0f3056603240bd804101921f6c06481d70aa20a7a087c499066a043c6d1412b82ca13b40b688fc820f2fd40718cba81932f1c08380c91c3a032423880f30562095c02082b3086e188c095827912963c5c89c819f035206d4569831906161ca41838451023e090c2eb85790b060bbc8f884950de21ce4522888916322ebc92a8b2e892b1bec28e84fb1f790bbe2af86030e561bd43918de9092a0bbc8e84495964e2e7443e925516090bbe96691ec8257010431180f305620acc59f812b01e60acc23891f10aa63ef2095c4710256160c539412b8192010431180f302563d940f38b868257095c8408f65024b249c89c40c988e203242d28d6501e60ac4095812508f21f4a095c0f305660692092c0c90b0611c453940c984ae03240db8f2522ba1252064c0f30566138407980410192188c020847101e60ac412b828f05663d940d481b503ce16ec09584f51f6237846fc857908ca144c6e181250c6d04ae0da812b23f6370c17744f5893216ec1ef9081069e0cec15e44ed907a059446f4471978e13b42388e1c89db2f1c23880f30566138603a81a4892b082c88641a58fd60b640d2447181e601042cb92c70a1a4a0c0ee8f648083041c020444d94f20b54470443784ae319c6e9428f82aa3c5213dc5831fed09ce58882cf1555096e55082cf1605084e10982cf05aa237a109c8c905b629da104c50d0af637d42a241a591be0b844a7404181e60acc0208518819307ac7b240418a4a03cc15880411d7e03240bb814a819303cc158804103da07ac75f822910a9010629280f3019201040d281af1eca09e42e985cd0ba20824238833508f630b4109926522f1084e00a8063260a42c2104c1a5035e032413c825b04b203cc1598f650a4a01041588209066a3ad423d84f509e213b4786814b1492018c21b8cef10c908260bb8f9283fb49dc12141a581e60acc0fe82b1034a149423d8437051d07f606481a500823d940d481b515a624dc08d917e834b0104064852501e60ac415981fd034a09e410988c6834b14940648041034a03cc1598e1d00ea407c17b81fd066a0ac4104849504e62a9c920427389ea4512104c20910961132104c27309060cea0d2c041066a149406480f30a1a07f413d81a50412393419d427b85620acc44a8f65042717e40da8495143507f639b84f702950106064852501e60ac4159894b008206bc0fe84f71f260f820fec8730926125427a834b0296018c7f741398a1a074c62940418192252c29280f305620acc02080750272387417b901f04f504e6064804100ea252c07982b10566138417b901f10d221cc43c8899109a10e42fc842f027207f410944e1929603cc15882b304ae3d940d481b515a6143c43d40418192252c07982b1056614ec17b84e1008206a40da827114e2226421b901e89c314344a582b1056621ec249825904e2138412581f289c314346fa8fad0af5010613c804116260f82020c04100ca0f820fececd153e07f4270427b90f214e4911846f1f71032607982b3019209ec482855d121514e62788b4a85a72b3c1678a8684f73d940d786fc8193149407982b104f611ec21b852504f611ec03a82571eca23140d481b51bc2233c27880f31eca07742a38583118a11440d7847b04ae0acc06482c70aea13b479685610abe29245b98bc08193160c1718ded019109ee07982b105a609ec21bc5610abe211a13dc0f305660ac403a827b066a149434188790ac2157c90f8b4285a701d413d852501e60acc15882571eca22540d781b503ba172c2fc873310ea22bc29c818909ee0b4a13dc07501e60acc29282b10a760bdc5a28899086e174c12c8271111a0bdc07982b305622d1413d8b4b069621c412584f51fde010403388530fb121c613d8b4b069617e403a850d05620acc0f98fad0e4201042bd8df509ea019c43c88538ac2157c4298870913312544258b4a886f0bdc13d80750a1a10dc44c453b81e60ac415982571eca06a40da81dd14e221d415e8ec714ba14ec78148cf9d8e3bec78148999696223623c87d890f721cc2498437092921d6537849490e3328c60c80ed19fd1fae44c82db129d1c7643a87ea8b8710447a785cb2419149607982b30c49138666080e3180508261048483807a4a2a226cdad06f6307a169cbe30fa50aae51f8b251b7505ee0bd893885233cb442d427b84f630641b48d9e84f70dd41ad8c1a841b05540ae908a821f0c7c4758321123903ce0798623021d03d607a8a80821f38a40798621021e08342ce807505ee2cea106c275111a09dc00a827b035e08269458b1300dd043e714810f04e905ee16982d914ed05d6148855b03ad043e079888d021e2d4413d817b029605140aa810b03be4b2c62a88710b41043e13b825b021e0374079862104f606dc0ba8693092a21e452380ea82eb03cc087888d04f6426c0ef825b01ba0bdc0bb8d4f03b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46a22cac1d52275163e88080bc83f3092c0fc458d8b720eca2bec20309d90fee1fd8c4c8aef08049694575900e3abc7d1454d80c64a2a29dd2790afd14e617990a28a4b097c0e892528a1f09245d244ff8236052227ac11f05990e261c4801c89db48c467744e1823e0512049c1550891022e049808b182113561c58536899f3a7c9578192840f081c7e744c1840a125424ec817050e09944034499850e45b48864495840a41f4347828700ce45b48dc918688f344d42c1858b22b21ada23bc2df05ae22ea238c95112dd11a61c583f71d7605647a14207840e461a226c58322b110de1c582471c9e173c730432585b6227a18bc04105a6061c7ce8041030e0b4c7cf42ef898a3bba169c04100ea44d486785510d6e0a9c49d42b389363832158c845063a2142155c55f168d0a96196900c833b14440ce41b78a2206da14fc4190bb90a1e2898aac84f30fcc63c4277926e18da0cac0410329098e0208de2839b00bc0e6419d84c60672139c5e30b1d09c610292f5034a00547b4825b0ba2442c7a4425b871e091a11cc0410471096620590790aee16543f0421386660cac42f41b784be27720dac041020506be01c83368353081438041a5a5ea00f434741978082433a0b2c72902c905ee4358381109105e655e8b1107022bb20b2c1911df1049641f919681eb0f746ca40f387021bfa064c5d1189102ee7748074808338f40208619036e01042f980c904ae38a47b281a9035e02ec0ee8e1101e6047c8fd8fa31dee401c48840f3834a032607981b70192095407a82a523ea09da064c17b0192059407a8041024a1874267828701ea0104092861d099e3dbc79681b5035e05e40cb90b2824b06dc02081250c36032412d81b5035e08cc13c8259042609c418b82aa84e301040db8e8f17a9096e02081b701ea17e40da81af04f2084c4a58ea52516018c932832481eb03d4079c2b30c3203ca0bdc0c916a205ea07ac0f5019205967f2817a81eb084c17782a5056206dc0648165086e0934138829f20f60b4c07a81b50466065c12d8273064613f422682cf1462471456f444d951a471450e44379e7206d20cbc1b7054a065c02043a7807a243a192c4d5185d06965e381a485df3a3c0da40d581aa2a248c541b7836e38a40db82ef01e738f407942ef836e3f9430c81b485570cd41ee8b3f09320aaa174c1df05310b9659b834716990b560e88ae48487173c2898640836f0a94020861b056606dc0d7925b0a3106de15280410566090c0db82bf8c36146214fc2b10566125c78b4275864637ca129ce9f0e52145a109c0c90425090e7b28242834b03240d24243856606d6064817a821f15ec2be8513071d03260648fe5019218d403a8041021e166c0d781b52102281c0f0822900ce3fba0dac0c90c6a01d4020810f035e065e5ea82790ba6134c4838616821f032431a80410c3618040878518830f3c9403a40c98192043e6b280748193043c06440fd82ae057c25840c981fa0324087c255021e09d20bac5f51ea1059615281258c3a0102087c2a50082186c15280c980ea18040ba80410c3a010430d80c881fb186c02040c99c5201047b280bb01fa032416c89610aa2259207ecb611eca03f412b8f7f024a0b64374855b05b2095c7bf91cd1eca01048e8895b0fee05b42c6810f12ad04962ad82571efe3d948e6804123a22bc451588351bee1c8c36c8e1b15ae043e74e812481fb06d40d482571efe010478b8ad31d3a125a064cb010aa22c2205dc1dd140d010607982b3019202ec0db8f2500ea05ec05d80411fa603f205dc0410c46032402080f3056602ec03a901f04e605ec0d78249103608a40fd810f059e0b6c50e8aa1155e23242f2806921da160c5c3410f8176032402080f3056601d40bd881b217a07ec0d78273056220a480f8b0314622c6453b8af90bca094c16a90ed017e237c2c1859115be15bc585854d04f102ee07980c905662d1407982b30192043c05d8a99059e2be205dc10f0082059412481af0452016c40d81fb01e6032415880bb059e0b6c54a8a9b0486230c71d8bbb0e4a29f435c81870aa20e9c7428a96830f0c64191894b150902ee114805b15e22bec5368a290f2e1e5441988d505d22eec56a8ab5125e2b8c05d84511e2e11a205dc2530bb21cd46f68e3b032e1c9439180bb0d4e1ae434f82bf050a127424f823b0e36061c1d384fb09fe0724192868c8487032407982b108f2209a087c04102ca09240d780f305660324158810f1052090c16782db02da287455788c90bca0a7c7c3845108d63c5c543429f897e12f4546892f1525090e4148a31163229dc12982d5017e237c56f8bbb157a24bc5768b2d048611442358f17159d090e51881210e7e1bd48b4410f88e603cc15880c902ca010412481af0452090c17b810f059e0a7c4158a83143e379439586f524a90a7e16782110e6a37b47438e3b097a1cac39686690dea1ac414f82e502da2d7c27482fb0b5a1e0c497878085cb20944978822853f0b6c167817d0fb21d143a1816d188633c2087c0f3056203240b28041049206bc114824300b6043c5828abf1466379439286b9053e15441d38e8516190a7e18c832312962b42087c0c90e6a3a1c08788b9144a24bc513410f81e60ac406481650082092440d81af04521cd4743829f1c761cac37a87230d3e1c9435384bd0982) (ReplayFast.packedGroup 6 0x31a242bc307007241b2398c3671a69107e6468099197e107c5ff873106e619bc6998115093637e220fc16308a2043465f8c8d01321f743528d331ca2195c32e841f257a34d420c8ec6904b108c366c155197d19fe0af8d3d191a1f740a88ceb02ae023c66a8131093e05c49588a028cf332fc04b906e8c97127c32545898836108c4128d3a83433c340d043b99a720e6e1bd8bfe834334e4699885710b634cc26c8d39191a1f74763834d1a6e005402c83b9073637fc0288ceb01fe024476b8cbf18d201140d0812f02e2398c30e86790cfe1aec3668bd107b215942c485a70b4234fa42dc36f17fd215e6998d3906d634ea419cd3917fe0de441948559e0e4af2427c39907bd21361e98d3890974af465f482f92be20ba2dcc5b91a5d13de27b8d388fbb1f74675884b17fe213c646484b909634e43ee8ceb01be1a94426885389e6416c428c4f31a95213664687dd19d634ec072884c90971f746758c8d10962ffc427c0e3109b053c65f484b86da34cc06f86a4906734ec21c8a3c8fbb1f744198cbe90930d5c69a47dd82aa1f72423c35b1a651f763ee8bff01be32340778d3b0fb7057469e8c8d0d4a34cc0188cd502623afc63480830fb634dc6998847108b3b1c4224847887221161ad8d3490670384646483186ee34ea415c13b1cba3702413cd3906c234d2412c0ff197d01360268c8c8fbb03b46464169909e05a43ee47ed824608143f648238366061a26ac4d51c39206e8d685268ff3069c276457d8452088c031857c88af24b443084568bf717ec620444b88962c6a3fbc0410e091d1691a87f900d206cc87f87f70e891fe6194850921b11fde861890e8fdb23fc855468d86fe091c34684628fd7452c02089fe8a9736742a58ccc8bd317a42f08a628e3f12fc38f89688fcf0b5c02080bc8fc3043435247df8c920b746a947db86020e7c45991ef00bd02a62e785d10151116622c845310111f664d1880d02da279a3e9c40d06751e563ca836906c22fe23cacd0f06f62fda3bcc49b09ad1ba600e8e9b1a4d131e04c8245893e131a0d4c485085506961f684c51de104062838d6b040a04040d4824503491a8e0be8c80850b179414286a31c651ade28285ed133905860b091228cd319a42cdc2b70b3519a6310928b02f9062e1f985cb07de173c85883f50ba6105c0c5903c8c6f06fc0d6801c8c6717242e89299252918262ea8191014a4a6a225c0df11f2112c0b38af28bf723740b3898b15ed17de21c80dc8b032c04481816917310e9e01f83a68a73303c60a849f17d50f261e4863316e1149630f83ce8933187c1e78498857b0d3c15e44998932390c0a6883e8933063402081c088c73d242e8824681a30fbc195833301a1110e283820521ca1262215c5ef0c110f26319844286bb2f8c3fc835d139e03bc5f2435d8ff223bc5ed42bf980a35741ae8d5a83a3054416441cba00e0e3a07ac04300923032075c3cb0792363206ac07d01d603542fb85390a4a0afc295861b0c32125c23190cf0bf615d407a83e51f8503d66098d3b01ea072c03492a703a1072e64e8023025e0e6413e8c7703963494273830705cb0f941d942bf81aa186415f40d581aa10ac17241cb8396020497586868aeb3afc945442b9c02118c2158f6f193a19a442b42e581aa46a4231842b05ca08361a98d8a81ab03ac24b8491041a17c42928637082a3aac374857504c20352106c20d01d6376424b84910c6e3aac20a420d81d608347528aef0531083607584970c6e12442c0820d01fa0a622c0c0eb092e18dc1a985f10a4a187c2488581126e15cc00e8e9b24a248e20e8c24b03dd03ae03e81d10c36074435b82490ef2187c24b8463049235a42158f6f193a03ac42b46b783a2187c49142e59ede3274172886d068e22020e8c1d10f2a075435b83dd06a61b122c0c3dd0b011ade35b879583c61de60ef8f4c8d6f075428c91a9092224dc0ea835107ca1b122c0c4d702fa410482687ed24ae272442d87df0b0107460ea85190f2a07448d486b71d7e4a2c248817d0a3217c41ee86a51ed2105426b87d30ba61f948e387790aa615742258c4e8d6f075428c86b722691e560ea86190a3107460e88ebf0f2a1a940e847d3821233ea35bc6b703f103ae75280ea83a307440fc90b5254e1e561f283b681eb16ec07a40eb9992304c13e80eb193a3e9c04b8e588ef3326c64b8357193117ce5678af916162b7c2f98b188e8b43fc00e81bf08ad1d0e25e8e311fb91cb67b88e2f1fb911062fe84408d3f1a7c527899287f709841fd472b8a0e28da38dc0bd06323ba2380c5e11f0d1bf625f86fa85770aec90e85208df7138c7c2911888ab115439f46f5934205b440546eb8be2415481e850503aa405c4f4830510c11ba62f885250c6e4a9c20a46b78be2149485a928a86630ca41988e9a8d63162c5de44a387d6128a353d02d248a0c641bf86d28d3f0b3c16889a88d1b144c08f8dc3100e018c347444184c21102341c0db02a613247ac464193d200721cad007072917ee2fd81d5092e1902339d1ad082918de2f886368cd33a940ea82990e2a03f2320c4110c6f174c9294635916a264c16f88c88c5f097479145f388ce17841a384bf1c410ed67638f0d0769177658a82d71411175e597832316b514e62fb85388b7737544e58baa85e709741798f228b37122c70045978916)) (q (ReplayFast.packedGroup 6 0x44c634808719d6323409d80b300da0334838802d1fcd04560438ceb022631a4646813b0166020c06687dd1d8e106421c84cf197e197c415864509b2216c1ef4113822a0eac69c808719d60d6469e84df077a06bc69a8091073201b469980cd0226106419d84cf0d96199c1b783d90dda2ffc2d38173006a3afc3058eb3090a1892089c1af02250d660d78d3525be03320d7c359022b41c469c806d1a66033408a81af086621220d7d071035d04560438ceb20e234e40488c8d0fba34f426f90750cee0cec08a41378fb632fa08ac06d022a34ca043c0cd010e31a409b83ab172904de69c806d1a6603341b78bff020a04da19dc06d1a66033432e8357099e34d209bc0871d7e31a2043c06d1a66033419d83cd010e34d409b83571a7104de08284f307ca41645914087867603342198d3d026e021c2108d38826f0f340668105067610e465f841900da34cc64683b9025e04dc75e8cd51a720e843ef43cd80da34cc1ddc37517fd0ee6059833b191a01b46998031019a2e541cc805f1e0e133a1d6c4f3020a214424b433b80da211469941af80da34cc69c811586ae044e7638d3480db0334646806d18d20f3476384cb016604ec6758ec5147901b61d680cd00da414469c406d80da2ffc2558ec706c634d2036c03d075a01b47e880cd060e1a9419b87690912122c1e781b320e2061c2dd8d38819b033463483b9006a0cec0898d33075a06ba089c3bb025e0cec186811319aa323404c80cd18d234ec3ee8e510cae19ac08a849b071e0eac1b58d388777033463483b9006a34ec03683ab075a20cc69c435987560eb433e8d38867734ec69a83b906b20cec69943b986fe0ee209fc15319d5044e09f8d391a760dac0898d32827f04fc25680cd18d205641d58d3b24763c0497683bb17fd04fe0668c69075634ec3488e0d1a660d6469a40cd819a33ac2128d3d027e056466a413f819a33ac2128d3d191a04ec0598d3b02ba107a066cd3b027e2ffc398813f17fe34ec1b980cd1a6504fe69d8c8d0fba04fc18685c71a6610141a68413083232fc0a68cd520be39ac95e4629816604dc0a68cd48b8f0c346468857007202cc7638f411e9e04dc3998cd5167a141400b80a507f104fe2e38d3310ae04fa2e3cd350a070d6469d44f79a7603dc028803906b234ca09fcc8d027e02ca209c0f71a763b1c7a08051087a00e470084131a662cfc1b584f6884b32340148d3b0fba020c09d84dd1dbe02cc1cc9070884312e476384cf0cbe1914210814d19d60224041885b17fe31a41ef80351d6510861868e051e823b1c7e4872710b633ac27988b707c90ee669d8d3717fe0ee41bc8d38877334ec5ff83b907520eea1dccd3b17fe0ee41ddc3731a650ee66fc90e71ede4c4c2838334873b086411885ab00b902ce1dc839d191a02cc04b8cbf1a7209446ec439d83ea32340598097197e212c69c8eab04a303fc41841af860e41ac706411386be033469a40b3816606bc69d40b39a72021c64680290fba02cc5ff81131a6e375c7d741138166212c1e68ec7147902ce228884b063234e40438c8d0fba00e476286a519d603fc65f86591a6a02cc69b8307022600a476b8a7f0732418a089cd39010e137c69e815919aa0f4464680290fba017c089815f1a6102ce1dd8045010e00a4029839d0606017c35a86470c86196c33086290d6602cc6e08251070a108421285030b8d19664258ec519d634e464687dd1da6196469e8ec709be34dc1ce8ed6909734e41b68d3290670dac6994659810e323401487dd087232fc26780970cbe191432c8ed100be02d46998399080200e4765467d86ae34ca267cc8d0fba106421c8cbd197d12ae25583ad007a3c2c18387dd1f2a3dd4267847f08fa0f3c978884c879b03341e68d3909970ea483844ab9e9e3dd21e6c307079a106469a8c8d06be28f469d803911623b14352847f066e31a467580ff0732418465f86470cc23702066c0cd25be12ac69d8bff0677215c0d7c3771a71033676384191e820c1c64687dd1a7a06bc66a84cb0cfa0e641d483ad007234e46348051005204dc0438e2b00be0cec3238b3d0cc2033442541af860e38147a08ec710aa383487e8e0f0936143430481af1a720f7c81e847b066906be20c8c8d0fba0f341de81af197e263c26f83d10fbe33ac63481411e1506be21c88331e9e06ba42acec708323d04183839907520eb463487df197e10e4419809f1e9e00e459e833a8fbf32343ee8cbd0cbe0534322906119d519f65ff84ab1d8e106464680230fba3354265839907520eb469c883318d2021c65f813710aa017a265cec71efa3832255cec725be34ec1bc8d391bf20ea425584ca88a7323409d80290fba32fc04b864908321f7c32d80b5080219f41cc8ed709b2114c69d88659a96123a33eccbf0c9232340b187dd10ca34cc1cf867d1dad219620c8cbf0d4a3c340868d3524c23f2a3efcc8d0276020c3ee86470cf641840b883990cfb13641ef4649991a025c09d80290fba370432f8e030cb21f7c059402d873232341bf83a90756216c6998c690c8e1924041813b0cb6198433e885f07ca00b466a886502aa3b1c65f84191b8100b60418c8d0276217c22883cd0fba02644be802d20be100488e92bd197e03fc591486582b234d464687dd1a7a209465e86cc90bf1f7426c817090b732341cc83ab20c2) (ReplayFast.packedGroup 6 0x388c166410d808225fa07bc0ad015625ca05acebf028502ce22a90be813f06cc08040998a0e091c0d681bf25f20e3400e40879242157c41189f48107021c03e80830c3a282a041c08313be02640c38fc512fe269c03a8cdf05d6141c2c187350af635c425c818d003a0b3c36489908133020c4ef83f113ea01f44bf82d3134e37943918de90c3a282c85b84b91e763ed2041c0830936187403e8a0b12fe01d44d389211f52337c1028583021d021e23d92268107157c00689f480f7186c408407393721ffa037c80b04662032036c0750ffe0b3c3fe82a712b9013601f833880870fac3f44037958a01044cf40358bb617a2018c15901520072016c02d1a6600dc1dd402d806a00b420c8f0c805b00dc5ff8035006233ac0168d37191a010c69c8f0d009a32fc0378c6906fa34ec0368b951a7a0e6426787df0cbe3354336864a80df0ebc838404d806e027a021c39b006f00dc69c8831006e00c46758c8d020a3afc3148c68806f00c4675803709e6041476283e5164641641d64037806a00c467581731e1a37ec01c86a501ee3d3c39985eb22ba0fe40a987f2806b00c46758d35006a209c02184f701ee1a9442940359a6a00c46758cbf006a108c01b4035806a00b469b8d35009a197c35d8c2100de34f424f8cd500620534675406f806204fa035c2c3041d013665f8c8d0fba32f2021cbff06d234d201ac02d1a6e34d40218d33073e31a47f3803119d600d46ff8502808734d40188ceb06d22ffc762831a806f054c69e4031991a1f7404380311a7202cc04884df18d200dc699804307323c2c09781710cf619840268d35010619e2026c087006234e426f87dd012202cc63480371a66010c1cc8f0b025e05c433d8661007a01bc0b18c8d060a0ce40a28155197e370420c82332439010e01880b318d234e40268045008632fc5ff82511d7d013604380311a72137c048802d1a6e0f0c02c8c8d0fba013409e8e62809b00c40598c69006e34cc01e80871a72137c048802d1a6e0f0c25c87dd009a32fc041807b1a7e08c411b8d2f1a5a01cc03585a7025e0f648fe8170810700c40598c691a7234d451e835f01063afa03dc3051bf60d342fc8535087210f439085d51f66035c6f5916d031e099a026c031010e34e426f8091191a1f7402686610cf641d2026cc8d012e00dc69980870fba0132039c031016631a411b8d2d043a092a026cdc120de10640d0403780620db469c4031806e34cc043802d1a6e32343ee8099021a00c4634839f20c204dc32384bb0cc237043664031822a01cc200807b009a00b469b80371a660c046468031010e0f0c02c87dd016a106421c84cf197e197c7018045012e1aec329862b20e60224697811317fd0436039840100f600b469b80371a660c040438115005a34dc1e18c8d0fba02d420c8439099e32fc32f898f0d7613644278382816b13c4432409980e600b469b80371a660c040438c8d19aa127c50186750d7e0c744594073991a00dc6998031010e00b469b87dd021a335404c8131093e01cc05a4137873e3b5a086c07b09e204341f241159a6a00dc423410d82aa0f7c65f810d011e16e2086cc8d012e01141cc804d005a34dc01b8d330602021c1e180590fba3994327841908461aec69a8383069a12ec26289370c362d0203dcd3b006e0452039d05d1405013601b8d33010e12e40168d37191a013420c807b17fe04dc69a834d06a60c3c0398d3b021a403c700840502aa335425b849f16622ce2039c07319aa055c698822f047a34bc69f84f11b9d01ce03d8bff010e013420c81371a6a0d3400a805101fe32fc039802d1a6e00dc6998301191a1f74098849f0ce2280c35e866b116619dc1cc885f07bd04de043841b104a108c2c481371a7501ee01b83751a6501360268cbf191a01ec04c815519a9020e07f8d3a80f7013465f80831a5e05fc69f823d00f505fe0168d37010e0f0c6468dcf02aa136466a81310489020e117807b82b634c2026c07b005a34dc01b8d33060232340188087078601643ee80971b823b3c32f86bb009a2ffc3248c69022634bc11580831a5a07c410f84991ce5044e01a817f005a34dc0f48d19030634b410e8fc704160e642b28384810700b469b822f1a6219fc26c83e4809b380c31f804c806f00dc65f8c8d010e06bc6e086610cf6044c3ee808300e605c426c864918d20ebc1ef4083810e00dc65f81af191a025c0168d370786058c02c87dd1cca41cc04180891a5e31a45ff83af0e6e1f841248a74835f106421181a0806f00dc04fcbff06fa0da469d8eeb1a6900de089802d1a6e021c1e18c8d0d4a03fc69d84dd035e00dc2638cd4806f1a9401c809f067634d41828f0d1c0a0074715843d006e004a19dc6a501fe0c6e1b28d3a835f106420d81a19e1a34d2089cc8d025e04ec9768c68821b323469d840502c600b469b87dd197e043404b8ebf18d20e7c35a40878226021c0b9cd3b022b0dc469941139a7a021c69d816302262ffc352810d06360d9469a4113810e0df469d40879a7a021c69a811306c234e2089cd3d010e34d44238d3d09d60f7c0168d37010e34d41d78c6902261a9407f845282270da45ff40b3991a04ec059408780da10cc0d08433069a0c3c01680870c32033694384d6810f10cc1a6830f1da61054247406d886613ac1f2834d0d26187c247402d822a))) (q (q (ReplayFast.packedGroup 6 0x11ec71a80311bf60ae40ccc3df0d89063e1f2902c82eb00c40ba818e826338d423d81311375063e71a80751c560ae40aa8e8d02823afc6a7883d05ae20a4714806c82eb38d4715803105720fbc20a847b0262189404a8175031e0054183830508ca0bcc02886c4831f0fbc20a854d067105d60a68f92826300c40988199031e06dc0fe81a102aa4a2c2a68069043a090c9708175077906860db81310062066402081a083fb06dc0988031033201040fe81a19d4a48dc5778617034107f61f7841503fa06dc09880310332063c2fa80410a9a090c75c916f014a099c31b8203044507f60db8131006206640c785f507de2eec2b98069032200740a480a503f906de0cc8196831f01040c74199826208146a285f507de06dc24a82871ca6461c1a78615033230ba0dbc131036e084e30d86191a8a35ac28c41b7826209c440b85f507de064409885d104ca091c94d8414833308140aa82f5059504c630c80750fee24bc3fb861b1c56187401883ef057206641f281b70b760e4c098841508223a947628562836f01a41d9902d064e0e5a0ccc7f70c3618740cc8f9307b906663fb861b1c5618740188f930b760e4c02082b919ee04c46c8817902da43c20b2ce9904510366020838281a7006c053c51504060ef2035c01d22da4b72018c06b0062034c12a80a70bfa0fbc0b2841480d700c40d882551ffe17f403581d501b20a8c0ab80c880d709547644031a0b2094c12a80a70bfa0fbc0188223045200f40cc908903aa01aa018c21304a608740db803d04aa17f41f78fff1f42422406c83fb006209547ff85fd084e055c151421387de1044129825508f638d405382271ffe17f486883a703aa17f42a3843904250e9e29a85b50b8218921b7cd21082901ae2fe80d907f601ac151425384a624dc1f7825501a638d405385fd1ffe145c0cc83b90445094e0698255014e17f41f78fff04a61052109c2f10545034e06980d904264162069c94904260fec0ab82551ffe142c06981b312920ccc0288f5d0a12029c3198229088a2b4c78540d381a611fc2f54131a52e04c46c8425584aa416212fcd4f06dd095612e8255219e0e9c12f8261003a0c141f783ba874f097c12e80a7074d0ba60f582e885e716cc1ee40a785e606c405343bd871e15fa053c2f30082029c12e854d062e38d431a42f3814e098412f83ef003a416418282f307770eec91b923c8777056491e42f3814e097c13082f3003a41641828e35140a174493d857908f60c5c0be812b077601443ca43bb9b9e2f62179c0a70ba2097c130825d05e6065c1f78415029249ec10f857e85e7029c130825f07de00740ac923d060a1052053c3ef1ffe294c28a851305e6029c317834f1ca600740af8e76814f0bcc7ff85130a2a294c2fe83ef082a00fc121846903fa029c1fd801c83fb0fbc0fe42f39e9e11f423d8fff0a26141c52985fd07de0eec6b983fb20b20ce4179846924ee029a179c2f31fc618921ddcf4f1ffe294c1f7841508fa00f411485070773092428c412b82561c72198c3310a3e36121d6cd631aee0be467a43ab8aee387214fca41053e2dfa07bc7d701ee22f4057889c8313062490e887282d305a441643a185ae06fa1cfc45b0611043e091810e873701044de4387a2122e7a1c1c83913ed0ae602082b886df010475343598082117219dc2ad008211f406a431b81c63342184c3d70df90b861f88fd71e76048c1708307072223fc8bf42e19ec61352039c07307210b5618487d2851b0544341419d834e0672043c0871411090e2838242814f0564053428b817e09662e2920084a3457415685f10a0e48d47928ee902261bac16a9271060e1902122d15d041e389211bc507048e4a6c22192f8841714047f041bf841627ac0df89e7210608cc2ae89e4845746ac713844d0179010e36886e10085082e84181bf13ce082c153859e8417187c03a89ec837f167c0df89ed0c3e155c4f541bfa106155403a855113d6081471289e4835f0b3c0bd41ad855a1baa0d0c5f514ae063e8f48e9c831b0264080417f89e60f920bdca6d00820b5c4c44173911e22820b0c5870e3d04fe4f089d3027e26c205dc0ab11f901ee16b806c80e7019c1cb406f85ae0104036c06d00de01ea036c06d102201be3ff82d900de1fba036c81500e602ec311806d0c3e05ca039c0730177058440040738c3e204c039880b065a02ea0b0c161102a05fc405818d154a05ec2ec8e190faa0a2c3ff417382fe202c0b988030c3620540c68813012a176430187d50e4a1b4417087ef21aa0c6412c806721221ff20b9c61b18a202540b9418d82f611cc0b0c623101101b60b0861f10261564036880c82c3200c40284590c16340c4048811031a202c1eb85610df6204c0b0880c831b1574408417f80e605ee30f881282c318840b0861f102105860bf880110120f448bb880502f61c7c2c1858702c202f20bfc505100a3904290880306321884404861f0c3220445b1881480e7180403a80731d4e06340bf880c831b204c153855b102105fe2a8881282f7186440a406f8aae15740374173934a1ffa09fcfdf017904f63528dd90a5104de29485210a122182098c17b11050456020828c82274a0429140678082019c26a913480cf14dc1248113070e201c114822300ce080400e41138226099463341138a6e10dc0208134821f) (ReplayFast.packedGroup 6 0x47202ac05501fa0a240d7811d009a110c16980a680ab03f40d782891ad60dba029c05505121ae40d780590396034c3f68099043e014c12a421f85461d6a069c1cb0d72087c069805305e5087e02a81b30511072e172828880b31b8420081ca80ab100414481af0706087c02c80550dc23c3c14486b9035e013418b82e100a61d6c3d282d10fda1df210fc4950552087a1c1c18700990dbe08e804d0abe029a173c1af00aa016409887ed0ebe129c3b042e5835e10dc08442a9835e013421b80410abe034a144c11d0552010414442e1835e01340c383170f7e1fb402080d2857f0b5c3ae42a985b20472144c2d70e99072e08e82d70395099e020876280a701640298f6c84ab1d8c16f874a843f1b8402a805903960954168821e84ab1b843bf82d10395087e78787828397015402c81ca843b081439541cb8eba3c3c3b0411d809a047403a41af80ea013208ec04d023a157c3cc411d85c204743a382d10ef635ac850418f80821d32026c18f009a01043a0418f85be013486d411d85be0b82026c04d04aa013416b87a0809b1884026410b815e00da026c041009a042c16c90a10e99042e026874f00820b743ac405785b21d4a026c1090216013408e861f05ca01540298057023631741028397060e063a08ec04d021604741c98205023627ea08ec04d023624f2085c04d1ec2010430f81af0c32013408e805500a6015c49e8c5d0716493c8d98c6518be2aa41d3858702161e7a0d7c6190c3e013402a8053070606bc08e91b318be042c1c6805500a60f541f18c6282171f44173878a8213010407ed0a70eb20b3c3ab40d38f0a0b443b1404d8c32187c02640a785ae1d8a026c04d00d203f410e810b01a6042402c8053014e1b04144410b80aa01643e587c50f5a042c78d8e350d8243d43d840d3809a03f410e806900aa016402b821f0f2e1ef413387c703963d1c26280d30e15099e7a482570741087e02a8057043e118c1028f7719ae0b2c0a8815f19a6137c66c421f80b20aa43d28ff50f51087602a80590f921e7c3e887c307721e6c25e86e50dce1c2439f90b70eee097480882cd1e920b8c10f87cd025a40f43a840fd809a01a415f83e301fa1e7c3d587d107a2087417182eb05ce1ddc808878a843b01a41f1806300aa015c66b8ce1043e0874133815f1a25099e1cd815f0af903f6031806900aa016402b826707060e241b78ce519ae338410f821d02be03f42be922886df0f541b7438980d20e241ea838d8f5a0b9c3be438980aa016402b8ce519ae08749278cdb0b5633a21c1c77b05a20b86020875884cf1fb4689894712a612e403583fd127e111c170878f0f3a099c3d142e185c2016402b83830f521dc42f282eb21dd0e0e78d82670d82440c3ba42bf809a018c034805900ae1e5c3e487cb057e04243f68d1312a61f1c25485871e8e24fc38487730e7a389a15fc797096a0ffc1fe806b035d013608e861f0c3201a402c8053009a042405386c107720a261d2838c814f029c3c982cf0f05029e36f805500b21e6c1c4404d809a187c30c806300d2047c0ca80a70972135c71a81cb07060a2415487cf0f861b543d742a980aa016402983a504ce1b0493f87c08513015402c80530fa21f143d883a51e423eea0e5c0550f4e1f1c3e487cb094a1ef20cacdc3048d029e026861f0c32015402c8057014e1f1c3e487cb0f7a3d1c2c3870b0512034e37387b31e1e38d401b40a780d2015402c80530706029c2f78e3501a61f443e287b1074a3c8478740d381a61f0413387c281a7047c031805500b2015c3cd84bd0dca357c3638709043e0b1416182011e361f347e78f350e52149a053c10b01a6029c3cf82a905ae1daa085c05500b2014c3e887c50f760e947908e94809b187c30c8069009a0e52053c0d3014e1e7a069c05900a60e9413386c10dbe1eda053c0550f861ddc90887b8809b029c0ac80630ff2186405392350282018c034811b071205640698055009a1e643c287bf0f6a0b9c8d240d382aa38342f7904b039501360aa80d31c1a087c30f8057009a1d442f6850d0a764b8c3048fb1021624cc15f410b8c3e18643038ed503be042c15f404d833e06547d88307009906560ca838d86de1e3a170c2d70edd065602c805309f61bfc191854f0f5d029e08d80a6821306bc3cb40a7877648d430c861f00c6029c00c851306260c340ca821d249e444c08485f1077904260208751071a055400c830d062605646b9844f05c247a41568347021236320cac61f0c3228b451b85ed032a3b52053c3bb02b2018c03480a709da0e3a053c069023a029a1dec60525390eee30c861f00d20e561ca838302360e6a1cac05900ae1e5c3e387c90f963d1c384873d059e46ac0bd8773024617c412e839487370e6c1dcc79f059e1e2a1cdc39b074f1e24167879c8737099c1c4c78d059e1e8a1c1c0590f1e1eac3d687a91fea1e94091836f859e1df2179c75b05a21df215fcb331d7e124415f42e18f220b3c3c042a385be1d22143c0ad00d9099e02c805300ae3d541d2425580821db2129c3f507e20fcc069854d0039090e53482d1044f01044cd422385ae0e6a0fec257102d06de1708f6880cb0ec41db806507110686098817580823b72098c3ef02ea10540a48069034217e47529237089e04c4182836e834305d40a480691c560fbc339841500a2)) (q (ReplayFast.packedGroup 6 0x29e05380e992820b7411340a7817e2b5c3a280a681a701a4102849d0d1d01f6020899b15be157c16e80d315ad019603e806481a7208c4a040bf8abe157456f861f15b9029e468804105be266a041c2d705a5019605380650366020c0208561124102ce11b82d1031d029e0c380648107019441180650c0201d630d811480cb157c0328041010606d403a8ad70262246a03ac0831456177c0538af108e6010430187230db21c9437081b500ca01d40598059036e3cc2059c47309760fb46ee8e3f0ac20dfc57e92c71601029e04186230ac22c02041c2cf05b2020c02081b50c363e34179856112c1025672982628107010448d80410ad201048f98065012a010403a856105ce1fb404182ab054e2f02041c2eb01050256098846113c627c2041c1310e6a0f2416b862301050196020860100ca01d47c88edd12363cc423687ed012a016439280430da22f2415a40959c7644a203cc07907ba3b2c421405980b2029c30f8aeb0166029c04a80410466452204ac0a7017e025457540bf814e2962059c55715cd029e02080a7016602fc02c85ed23bd029e16b89db01a603a405340d385ae034c4e380590c3e277c1cf80fc81d3186402c40b3817e0b5c06989c700b204244bb848d091606fc4db80b301d102fe02c82d701fa0b5c069810912ee01b402c84d90c3202fa069c05901d201648f082d700b201b431082d700b206fc23a816d01a6276430f89df07ae04244bb860b09d20b643778917059e37a44c38e27045608742c7410980b2187c02080d305ae27644ef8059035a155c4ed40d385ae0254020855d13bd02fe05382eb05ae271c4e480bf08be096204ac61f00b30164053861b0211016608480d30c160e9c02c8211012a474202cc3a700b22e6c1d283b880b30e5c1dc83a700b201d406981fd008235ac4c341fd93b207f4548439787720e9c16883a5072d0ee61d3860b0212034c04a895885e301a412e858d1fd2059408d82f101810e9e2af8058874b208c02c439b9ad6001a1cbc04113b10426020810916f2277a084c04102120e5c02c855f05ae27621cbc059174e042602080591046452402c88230211015e02b9086872b09741788ba8823f160c2c5811e81a7010406982df222d034e06988a8871b01044fc4389806e1f8c0df43838a7e3eb400d834e86530ca42c8858517810dbe5d8871117650ca63588bb8862f11ac026405380a63f52026c4bd0099034628285ed065603448b686b703363802152c4bd05490bee38382f587d647da152c3eb0fe908de0c681be835f43fc02081d1020208dc7744175926a105204fc423035d019603a860100ca05d40328041013e433a0e0c1eb0a45027e0328041013e44d20dac60102e9019603a80651e4a0a92032c2fb00ea0c5c30e861b036a0bcc0208e13107e070417a801906520f9403242f5836a0c5c709883f05ea3f3a17dc1b505e60bec18b82a50372465a18bc11b03690a962af81b505e60a9217dc1b50abe0bcc020818712350bce1098074836b06d4411855f05cf010479842b5935a2ada152c0411235003e342800e848b173440b40bb817606fa03cc50500f23b2c2904217856a2efa0e8c245000f0744633800683a317448694007800e43fc11990d50492434c0d985cf0b921424114834f007a113c0adc15b22e1001e86982f30ba2001c282861b21fe188c30f90d5042e09240d983191a36003403382a505ce074403a85f30d2a345a179c0070a1243fc2b78fce800f174428285c90b9e04d430d90ff0c46471c30f84af0b4a0bc403a81d9000d0a9622882a5230107460a681d085cf0d2424742e58a0e08147f98ed885c32b6402089cc85a70b8456482d30aae2b32170c2d3159a0b842ae8ac685c301044a242d38c360b8416982e503662b1a169c623006e2b4416984bf158212f4561861f159e24bc18b42d38c3e188c8c6861f0082266456782d315a21cd483b82e30b0631147388a6685cb0b9430f8ace85cb0b4c2a88ac885c301048e542d3808226641698acb131a0a9c87b42d38aca187c03a8ace857f040c3a290ce800b00147674117800a045a0e6c00503990aa60028ea080ff001403f42a3800a24a2144c0050b5902de00280b68507001434c4267800a405212dc0050c4d0956002864c843f001432841cb800a1952007c005001d07260028716835f001473d418f8a8205ea0c6c3d7135d047e97187ea823b36d458b41098082450a07ec621037d03a630c80a681a70b5c2cc40c387563f3a053c0410c71026621891c2805303b409d80291d2e0b6473e40798bf2405a03bc0771ada16bc6cc40778b5216ac6b3407182da00da02cc04114b5015e08f83fa80ab01bc41e4053a0063f62026c0430d4e1bc479940078d2a351c3f54005809a01f40268561000a04740208054800b042402987390d4206bc026811d00ae0bac71390b70b0600142978059231e316416c818e800b014c392811d009a379435686a1035e15940388007000a01e403b85930e1a1aac33086890d360724141841d018603a483382fa80b3013402986a10aa214bc8c7826680af013402b85590ea1015e08481af00ae1f440208d451241015e0d7811d02120a9c30d805680a7010402980fc80ab0b5c3aa405380a6016402a81af0512013408e82d701320b4c3b18507031a347c12d409985121b841734059857e) (ReplayFast.packedGroup 6 0xcb41f0411980ca157404a824881af098c6ee83d8812b09ac04a856f021d02560208075012a074c06b85f902320c1c963807307e5035e03a809503a60754292861b03a204c4715873700aa1a940f98339003a0ea406b92c71c3a46cc15c8413154507ce2d985be83a301d404a81d31e1a04642d9830b0a8504662928339003a3cf41ed83af2492125a04ac075012a172c2e783ef24150256292807503a20c147868e05112e04c471583db0d4a02540f98dcf230a3154051851101ae046413b41d180ea16cc2a34075853e094412180411432074403a8242854b116c38f41d1a46a0742145c45f097e0bac145429f8c3e09441f2427b85c2154c5b64275836e1042138c04113450946310843d0aae188c124c041084d090e21e855300c901662588058845712cc02c4213896a0162105c38b00b104a60948058824f049c02c41af899a01620d2c4d300b105e626880588247048c02c417587fa01620b2c3ff00b104fe1fb8058826b178c0d2409f878e027a08fc61f04a1030616b8324810f00ac1ce4005808a0012029c479219d001e0298087086e001c069843680a7014c08f80870466030208fc1af086d03062ab843c80fb14042f0820b07020fac38391cf223e32da039c61b0c46019a029c55d00c9001e1ef82f30c3608ac02d8623037e01f415a80731c8a016400382cb058e044412e922d05cd001e02d80731c8a016430d82f30c4601f415a83ab037e0364003806509fa08ac0fd805305ce179417582a51d06093408880c080a7016c0398e4500b2186c311807d056a06fc06c800700ca13f4115901105e2044402983a480e7016c06c800700ca13f430d822b06fe01cc09a8315061a12e40ac91470592404421e85cd05ce150c2f2827a81a70814069808700b60f7c07ec11b0595034e1ef80fd0d1a034a07ec2f301fa084c11540fd8e72081408f8e271a1a0b9a069c13f00b21b840b2822b1a160f2409882b51e1e044406980fc82cb35ac0328d450a9e10f2084c4b9097a042209fc7ed04d504b602d8f1e821f01041f940f397060d3a02dc61b00b603cc311804100f903ce161805b01e6143c08787ed18de42741c7410f914609c2079cce723760f7a02dc2c30d86186c020831f0586188c171805b05ca05944a1843d00ca13ec0cf85e101e60b5c1cb82d3064614741ef86f90fda37a41fd861281e713ec21081bf0a3a0f7c37c87ed1bd204b402c405b833e010418f82c302a20b8c06c800700ca0f7c079843d00b60444091817500b1016e06c805b00b2059465b8381027e05e202dc4fd021e0dfc0a38cb700b6090c21886fe81e701041ef82c301e6057c85540f3863e01040cf80d9000e019402c80f3022205d6212817507d609d2079c04107be0b0c0a882cd01e6018c0a1422584ca13d2079c05901b20104003806509fa188c0cf831f05860b8c126825d22da0924112805b01e60a7c1a58ab0853f016420e8401053e1fd2079c4fd048610c4079431f808205441ef81571d850b0e161805900820e6a161c62303f6081419f83a300820f7c16181510936001c032860b01b2019c1fa814700b60c7c09f43a3858605441d1433f82a20b0c19f83a39d8609aa19fc041067e0e6e10282c302be100a19fc04107360f7a18fc4fd07023f6418f833e8737081402086230c36019c2024235846a0e6a1c9c041086d09ae02083de82cb08ac16b825880fb0f7c033c13100fa01a421b806709ae04d46bd858d02ca03a203ec07d086d05d61d2816b85ae0e5a03ec17500fa04fe16b83a480fb05d4098807d053e03640e8806509fa05ac09f82d7079104fe06c8059083a0fb41c08ef105ae093409f4175826207440328397077a029c06c831f074601640b5c3f1024605d203ec43703a2036403284fd00fa04c412e816b00b20e4c20e84d707da04fc16b825902f2178c778826b196504fe02c80d9027e08ac1d286e50dce178c1c087090e7e184c7cc857080fb04c41e482d700f90aae852805884e70bac13940d98fce0aaa032c06501b1047e032811e8177019405d405580ca015214fc065053d04fe032813e82570194095443d80ca1faa21bc0650d3d10c603285d6884f01942ee442580ca4552210c0650ff505e60328178883f01942dd441d80ca1a5220dc0651789104e032901e880b01945f4440180ca484a1fdc06516590fd6032923287e7019449143df80ca1c121ecc06516f50f360328b6a879301944e943bd80ca2be21ddc06516290ee60328b1c874f019451a43a580ca26c21cfc065163d0e5e0328abc86df0194595432980ca2c82193c06511c50bce03289a885cf01944c042b580ca270a155c06516210a860328a3084c701945d5425980ca2c62121c065165d08ae0328a0c844f019452f421d80ca2d5a0fed23100b106f6194836e836f0fc402c41b584ba17520c7cb7d00b1061e7b4805882d70fc415040e9864e03a208ac4af00b104267db80588203406c02c40fd840a118c7a482cb1c1a2ac2074c32f15a502a60548f3481a301b416b888e817f2fb424f8c22814f01f430f80a7017e2b5a053c0e9014e03446b5824281a303a4468882105be04040de899a814f090c0538add00fa03f4068855705c10346282903d20aa044c0688ecb02d503f605380fd07ba2acc56e8ad507aa2b6c074807d04660b842c28d990c32167207ec62100f9)))) (q (q (q (ReplayFast.packedGroup 6 0x10640008175087240cc663401f810e007c6c48041000201b404d83470269026e0188041000220ba043c007090e187c04380a1053e36240398ebf1d8a4a2c0f98cf6810f001c2438031030e1864000816b0259007e00380311d8e121c0008f9b0c320a446cb40018002007c2b14085824a08aa02ec46f08ea00da00fc01f029e33da00fc001182203b464d40018002007c0c58c9a803f001c00f8041000233dc06f8c9b00ba00c4240810b1d7e059c0b6814b02e50176003805d01be399c00f405d800e037c0aa801f000233dc2438ebf25560cec0a1861f035a17ec2ab844a803f000467b8d9501de326a000c0070c42037c75f80df0002007c0284001800e31d40a78cc7008a037c0a88d7902a6365c0a68cdd02fa04bc30c809b005a077c0f18d231ace02140ed8e89010e08bc000805d0c8636646a885a704aa168c29f924f1b25026e0a78cc7013636540728c9a8137053c66380df02a235e40a68cdd01363b146c082811bb2348a140c2810546061417e82ff0d163624701834d0832031a150c3d70e750a7e0188f0c8517010414d420b80624874449416188b612fc4d383d7044e0a9427181611346160c37880bd1e061b841bf8ddb041509b600386210d4509ae1568006835f02c40d742638c3e001a12cc2db05a5095e25c84bd00b5090e2f085e305c10196121836100c9090e1218c30849b004c70342439856127c5f74235897a04fa113c3d70df5045600385ef097212f42278f410229042e08581be843b131425e88f08143001c30f80a08403186400340bf840202fc10e837500cb01945f8421d9b72127c67140bf86f60db405f420184020dec1b68c28840330dc1ba8dbc8377361c6cc83571b1d05d60398174836f048c16440fd840a03f20d7c17d0bf632020d4c0411212154c896892105ae2c0486a90d30e8a0c2c2418336834b27444d38a0b051625fa0d0c007014241520c7c041187505de00385ed17f641520b5c16b10ce21da0b5c4c502d505d61bd8d8880e30b4c038816882d712f442e413585ae20da08cc119000d04c66e38dd106ce30da087c621000f043c0038392825b1de46cb412b836e0452078c37f04850366191826d0e1d035e25c84bd031d034e18e846720f102ee1b18885193102ae76388ac812b0abc0d48597252201cc0558c0d18223b1c1b68c0b060a025490e40ab855e06a42cb837506f636046c4830506a23b1c04ac095076600f40d68732812b3b8481e833480fb14b42d18c1680e70da41b08c1080d706bc02c4067827e2e12003c00704d5016e0918058806338d402d80310341016e0208066806338ac018405597c20df465a40319c6a00c415c8e3500aa11ec7ae805b083e0f7464d806b0ac6304407883691b2a10e46c4406b9c6a11ec352905b1de5016e1f784151c6a3d7423d80311e9e11fc04a83cf00aa0ae40be812b00d63204020805a80d70ae40be812b19ed019e71a83f280cb30cc24f8c3680b702ac1e880ba806338d4018810e80af10ec21684c2800f01f403280070082186c2ae8426800f046c0038177028900d60fe805902ea01aa003c29f00fa019401a80d9000e048c0d2862500b60b2c80882c903f6174c2e685d1042601641bf90fd0972451c788816b087a1c2415085430e7a17947af4035800e048c10282cb00b61892003c03501a6001c1028f490596095c02d8426800f0a7c01a81a500fa019406c805700b6425c003807305ca425c00382cb03f6404427e816b1e220a8417d82d280af01f403280d9053e034c01a81a504c60dbc25e8381228e10f4033822704ba0b340fd82011e221c2c21386e70376035c02b83f880cf0dbc1c084bd00fa019427e85e500ce17141268fed05921b9c171873f0241034e2d38624806b00d4312406786de0e04778813507d60f64098821c806b04440d2829f01a60ca41cb84bd006a04b41d3806707723eec37082d70de2001c8f28ffb00a9019e0208066825b0bac74191a50569034e02d81a500fa019406983bd006a036427e82350dc61b943848fd903f63c74163800700e6097421282f5054100d625e805b054e393c738862f087a0dfc2c180351c921e6a069c1a504b2036409682d701a5096603e806500b613f411a86e50e120b5c7ec91c1000d08d61c0879b1a1646541e68131006d05ae84b816a834b0964020816b85ae001a03ec1a5137608cc15881a5046a01040038d6b01b21d1421e841b02d6140416b825905de01f4053847b05a50ac60d2823502460ac42778624834b45346b58041046a036400382c303490b961c0816a85871d140b5861d05ae08cc21e850107760ef415085850daa15ac1698131014d0ad61cf8131077104960928d90834b0694158c123056207f402c85cf062601ac31b881a8563048c115429f80d213fa13bc1230291026604c805884a3210415842498492325c90e8c9906d21a945ee424986b60d4c64c4243827e0452055c3a501560c9a0edcc751ace0864691418b998e038467b41259b2e127c66e40a1835a04940c585050bda0cb41958333012a166c0be8e3517f6074c00e85d522da028430c903d05ee1adc0ef8d4f07a6076c6bc4125846604940c5c40d0315049628285ed0baa0cb4195903d167a029409241d18d4a122c8ef4095812a18840e883e483e71f942ae85fa83a3187c04a41198c3e0f7204ac0950232) (ReplayFast.packedGroup 6 0x1a04ece01000d026e246800681331214003408d8902001a043c605000d02162f8800680e717bc00340658bda001a030c607000d00ae24580068017001c00082b700e6324c03281e503d6323c645822d03023afc005802b101e4bbc656852b0aae3d046fd8a5500c100ae01582190d0e1a2434086970346157473a4077a0920afa039c00103da019600380010c0e015201ec2b7000d00be041800f800e00041568003800e01040078001000600f4002802f00ca106403986f10da201dc17580850c0e00040368cd1196a0274063808701c619946a48c351caa06140f58d2a80ef00bc03b4087800201b407181e5186901de003800100ee2684042806d0c0e00046688cb50bd6038c0e08c3480ef001c0048321080e102c83c83e7056e01b405688a100bf048c02f4073800e01942f7800f0082000c01e8005005e002427484e302c612e425e813f02021124242807680cb001c0078041007a001401791dd00ca25bc05384bf0e3e0fa427185830de21bcc36886db080e4084214834104fe1bdc29989a322460c844d04065800e01048ee800f007a001401782eb12ea12fc38f83e909c6160c37886f30da21b6c203902106820d1c190897b224625e2017c007000211ac017403d800e000c0398041001e00046528ccf005e011404b84d90002037c07280e301c236b460e8d011d8a07ac0f2817d1b4234a46a1812f02a605340c080b71b5e338433784bd2575000e0a7808700e601040078003011a0014004810107d600f406f846b02aa0a3c0238ae902ba09941bf8d151ba203b42fb80b500c902360ae8dae8007000425c84bd0202002400184da810f001c00784d9000203e415b807780824314007807700d901ce0398085800e0adc000407380822bbc862800f09b201b40be807300ef01dc4508167015a321203bc0070082003c862806d08d613644558f37190a11c406086ef017a187c6f491ab0b6d01ce00382ad0001017e91b8058807b00f400340478e8625cc002853c807b0004017c2b700d9009609182ca803f081c06140139b5a35bc6a48cb5186a396c668400f8082043c0df400992da42a2002c2d305d625ca001c007055a0adc0aa815d01310006003801f000602540008d89005e359c009800f005a08b4001827d000a007c02f80ff198e0ba464d8097013e011a000c007000609f4007802d000a007c02f848500023b1c6c8802f1ace08b40098009182203fc66382e91936025c0af82830786365a004c0070006007c02580948007001c007802d003e017c242807301fe04146638c9b19ee1864001852b0bda187c0e38d7905ee00947638a5d0ba60b040434003800e017c00f807301fe331c0828cf7005e359c009800f005a121401e83531b2236241e08531001201dc0014073805e003c0fb402f800e003c002801f00be121424581e9182205d41ba8d81243a0c140bb84e68027017c00f808b011e041467b4003801e00b4116805f003e000413381c900062a7415480ff1821003e0038005003e017c24281df182205d41ba8f0d1b010016003861f0026070c0fa80731b22348c009818100be007c00080ff198e326c0178097001e362418181cd000a35e403bc423008f057c6cb400f800e01dc02f801f01fe331c64d80971a4600bc02780731b22004c0c080470916021481e87331b02092c28d83010422003a042c007003e017c242835280ef004c0e181f080e7001c30c8007003e017c2428ec70026070c012803d800e007c02f84851d8e36242458073010a14c41ad80ff020a013c63a82e11b02331c64d8cf71ee60d141a183990389009600385ed0a8e152428685a08027001c691801f00be12140008041005a00f407f810503c6331c64d8cf71ace18640178013010a31d40ed814b0452073c09d8f091116226c1498891049e12fc1424013800e007c01e80130bda075481e861903c6359c02f810519ee348c2468485008200946c0851b06b636247c5808d00ee0c3c5c185810236021a012c0071b22007c2f681d5207a017c0828cf7011e03fc66380450c32013c691848b008237c46e682d51db6362474583c1010e055c1628d79004a3542043c007003e017c246848504261de40924013800e00f40f18d6700be007c0828cf701fe331c64d80450c32348c242801304fa3adc32f86610c8a19ec71c8c75010a3644043921d1b120f0408b85a31b31021e0428d6700be007c0828cf7011e00046c083b106b63c046c4812f028a3e6c0b8816f02ae23dc6cb4085800e007c02f848509163dd47638d8106b63622009c007003e017c242848b06a636241ad8d810026076201ec0071822007c02f8485091605d41ba83531b0240f419a8733007a0ed202fc0071c02017c6ca8085243a0dc46c04085800e478400f4081837a0c841e2405f9b2a0d946c4401f80be007c2ba8c10803f007c1be8d9480bf001c00f8e0100be33dc00f8d9500820004036810f0102362410581691936119c3f14081803e0d946ca401f810e007c02fc10f02f9007e02f8d81010e007c000837518223afc6ff8011026e0edc128405f810e007c64d8ec51822008c7628c11025e00040ba8153060a017c63a8f750282021202fc00701023b9c74b863b0422191402f83991dc2187c0fc4087800e18840438c9b0082007c00080d0810f3a8c67b8c110112326c011801f0922)) (q (ReplayFast.packedGroup 6 0x23404e8491002e098c008808500f6046400083d115760b3c0b6854104ba471c6c6815319e9023604e8491007200dc00b826310fe221c0b78347097e01ee1a9832d1b1a1de40c3407787aa46c201cc09d0922005c03b801704c60044042859d02d20aec6c7836906b6305c0688d86806f005c01b804125d100de053804102620b840538263013a114412180bb006e05b401c80770b3a2ddc2c88719059e33f4545817d02a60aaa03bc011010a02740618f251dd209740cd4039813a0f5c2c5800102fe168c67e403785c2098c2ab8862802f004402080d48023098c04e8011011a0f9401b809d002210e401c86c48023027401b80110136055401c815d07ca1b147638f0d017e08aa008c03701ba0064008801702b63a940cb4039806e027401c8037013a03fc0aa8031011a053c75f814302e604f401b809d01fe05c2037c3e50bfd00e607f92aa806f098c08783e500de01dc20c803900f63b1c01b81771f163d140d9823880f701bc01c803700ee10644218176807301bc03b803908320aea01cc10f016e000401b803903be043c13182010082168c5218124807301bc01b81b304c6039201bc06f207a457429480e904c6043c1f2810f013a00ac03785290632148c27c903d00ee080413184510082000401b829b07ae2d645058a610bce2f2a01bc09d00de40f48ae8b650a4614a401c810f0b92098c951802b1dea02a40888f35063201dc100845100f61d1401b8e150d9e1b7c08b812680f701bc7928238806f00dc0768309103901de037807b014e01dc81e811a80ef01bc03d80a7013a026413181b300ee04f4072c24b103d01e6020892080ef01bc0dc807b014e01cc01880e5021e0104282807720aa00c4131807880f701bc03d8263021e068403d8263021e010408981a30215044e03785050a4240f40d5811300ca043c131804100f201de4968076823f08cc89f407b80de01ec170811b03660104437411b80de00c4072809d013214a4074c1d91d5501ee0378263021e0104074855702e60b5c490807b037d03a60378263021e010416b82db25d22454453807b8e8a0632037c09d008203a403d809904c601bc17085570cc501be087818b04c601bc074809d00f602641218041023e0e8408f809d08a212fc08d8309068e388481083210dba294439f90be82370274228811b176629341eb82728237027422880410642385c16b811a823f0274228813b026a047c57e83211c2d04d625f8309068e04d4580413b95e62bc40c28a28826b0c84710406f84c6062c037810f006e03a404e807b0132010422889b5026a0c242de407b8276098c074807b106e06b441a407b808201ec09dc10f008206a41d081bd0352062c09d826300de03a404e8451008205b408a84e50de21b440e28227147229340e1897a838b02742288041147625fc52881c38642408a0dec1a90276062c074809d08a2179417581bd02da04547c341bd8352010408783a08353098c08780e903522bcc578854f15ed06a6037818b0276098c07481bd022a06a404e8451044e157457e41c1889632020dec041134626840d7c54f134d04ee087806f0177124404e406f84c602ec04e802b01d204ec0378837035b153c41d406f81760274015806e8277010404e802b1dfe02ee0c580e9027605440568001006202741a9860b02a602ec13185a3035a3b141b68c6c835b327c551860d182d04ee04e802b006203a46a783530d4a06b409d835b19e504ee018809d0056353c0c5860b021e1a940c387791d7e06bc62d8c7d199604ec0a5821c835f00c404e802b01d2038412441ad998a33d40708c98825b0eb41ab812c83470b5c389418b8402062a0cec28b07ba0a84000418b83160b5c0ce804113f2153c1318a0a833b062c0748041040237ba0c5c0e904c6062c1008b0c83170804582854f162d06161f4809d08a2010427d83210a9e38544d388a50d9d05c602081710aba40020b9c09d008200c404c81ae81d3098c087817302ea043c1318173030a063410080411f522484505819d07ca0104490912d00d23ea404e8451076e491418c80e906fe062c2de418d80820f740c68000830b05cc1008263021e027402082d7030a44b47d48921033a068c1ee8abb07a200020d1cb1708a201a41f283b7248a0c64074837f05a6062e3698276830b05cc131810f02eb0f5c085417384c6043c02081bf05ae43742ae8af682e305f40f98c80822b08d408a416f813a00ac1ee83d3000105a60b4828a81ef1e1c07b82eb111e05cc14382d282d30e1c2c589ee826b088c169413185ae2752096cd751ac20be4679409d821e027400080b784c60f9204ec0b70139049608d82d7023f2c241eb8af2813b0ddc04e811f243a0d846c5411f813a047c6c183570419047e04e836b06be0d4c6bf411b837e0f5c4fe40ef945a3872071c0e301f203bc176411781de38b2085c3e50001038e0718b3506f20d7c60d40e3983a369c1b38dac801300244ca89aa816702cc07140f9826203e4618835f187103e61bc8dca81df12ec262828a81db096447440e58356093202bc4c3081e174c02b8a5c81c70bdc0718dbb1b42239c23381d681c70bdc0718dad06e63072071c8e7064224aa04ac16d08d60b4a003c095000d03460e880068187047c00340c18cd2001a05bc42b000d02d60d68006815b4a4400340a1927e) (ReplayFast.packedGroup 6 0x98c00980ab098500e60188013021e098c0c483dd04f201d415e4021821e098c00980310022008c1f28021031100ce0b686af1e6d005e02080170066162c13189a6802f160c2c585910066010405e801704c600d47da40338aa600ca01bc2e3161e2534738811c80670b7401940359aaa3c9a019c5910b160b5c0198263160100ce1318b0f246a2532000c1e5000100be0438000805b0784000402b83ce0002014c1eb000100760ee80008037006c1b683751839006e6d0837b1831006603689b90fe10046008801380c20002008c001007a0194087817d0022098c1008013087e1044060806300d23cf412981d3256d004e0088007021e02b4009817d005200ac0a681530292018c06480190036311c1c881fd00b200742e9813880370194087817d00520044100814d0292018c06482630036074c2a285a104063b8a00dc10f02fa0044003820102a200a40568013005605340a982330292018c0648019067a2dbc00f826300364c042bc8fc70a7e02e200dc00100ca168410789010a890066032810f02fa00440318041000e098c100801b003200b40c98e8b060a31bc8bc402d815a0194087817d000e00445b78b83061a008405f803480570004119804100ca043c131820103d607740d881a7066a2dbc0158ad300320c3405181950b4100ae19a80b28027043c747817c802300041358201021e004c01181510062054c13a817d082e004449b80c1065e0d3400f8ebf0e6e038a014c10f1d4a05f2013c1110946048a011c03d0001004e087826307ca000401e80130043043c2ba817c802700040878263007a05f402080210026008c02e8c351d4a0c6c02a4023800200f41ac40138002098c0878007007a092c100801300ba008c23391ea804700bc42c401382a230d410a83691b8a0e0c0a780128043043c00b83d72105005e1318920802b25fc4d382eb1415004620b917f02820302006c3d514c9001e13580018402043c0088001000e000400682630022075498681f5002a165489e826118aa426c10d824b1dc60c344034015801a004402080db016a0352000c00d013a00042ba80ff020a00440ea814502ae455a000c26307ca098c000804122590006000804107ae4382006c09d001a026400a8dd904c6008404e800d013200c40208bdd0046098c1f280210022003404e8015002e02142178191004e302c13e841917ba10e45f380970866031c32f86450d763d04607812f04c600045e890851da2159429c8bd70b3a050401b402780620c1401f8ee10662139a00bc6c50042098c006803907ba005c80c8c0a802f00841ad8c0c802b098c010809d001a026400a8017181a1b141ad803907ba01f46058bf32032112a011c17302ea0e2200bc09d001a026475f80110046110475581372516027400680990062005c014826d192e009c3f24029801a098c0b9809d013200c4020854f2001009e19080708047078c04e800d01323afc0208229251644d200ac01506220d3a00ac021002a2ff404e800d085e00440508f410872098c010841904fa37ec1a782fd002a302c5f38bdd0066011404b80c70cbe096c0c08183005a30045da90bc802b0274006834f002a0264028402184c600440428021013a0034011834f1dee097404c8439009605fc12f402386f60002010c04b0052008c8268263004e0f7481c83af004100a61b4800d0832004413e809d005210d4662803919ea022457080e70e5d00a6014800d002239dc0258457033100a6006802b00520dd46bf4029807233d40188335075e32640148c7280730a34008402b80961b12006c011001a00ac0258006805700ac006809d1f36098c2d18011010a098c1f2800101be054c0af80cf02b2132414e91570092098401c804f03c61ba406683070376026c096807e8073004413e8c1717e630245f38beb077e024411e8dbe805700ac13185a280570044131809d001a09f4015803901fe077c082802d06a60f94521800105c2152c03780eb047602440e440398022001c006402b8022003401580070022021404e800d008203fc08281e31e0a1c5414c81b502ae0514867402b84c6027400680390056305c6b680ff020a33346508cfd012e023c1a98011199a367413e8d8f0a96027c053824104f500ae01c809d001a0044042827d00f630540f78c07079608c401580fb052a0a5c5f991c71812023c07a82f903961aa43b3402b84c60274006802b01be2f9c0458c0b010215941a98011181601141e5827d0bfe30341ee82ff08460e64062865f0cc21aec0ff838517ae4bc4607408b808a08c41e5801104fa487419a8c0d0846031433081ff043e2f5c1d7808a80f701ec0468211001a027407f826306a6042c024828906c2358a024c0450092331204dc36d1ac10236006809d01fe39cc046800d013a0414027804102061384077408d802202341ca8df4811b00440428f050e2a06d495a407b801a01ec114809d009e03fc0088085011a37d40998f970dd1023600880850c7901ee006809d020a052c0208221226900e60088085013a003400392a301fe013c291829d02ae02a201bcc6b02d2305a00bc17d008220640e0400d813a005c1318039092200dc1eb8001001a0f72037ccf519f6108c65c4037813a124400b8263006e06741a9832d00de37641a44037806e098c03d8347031d01ee01b8039097e))) (q (q (ReplayFast.packedGroup 5 0x6ba01dc20119da14bc2d18d068073080400482f70022168c017802b006b03cc10b402b802218c2012c00f040201040068025005a00ac40b8495006a09142e985d1048e3b54159812900d600de1f1823700150096087800f20fa00a45d2803b040a00941128807032a0c1c1868f770925009610284c10195003e03c800f0082157448d400f808208040068079000e003c0878001037e01741eb8f370de21bbc3688de905b22434489892523561c6c205400f8002001c006820100f20b4c4d5846f021e06fc1eb800f008e0f7422b8161014e007c2ab89a2803f05940339055014a0ea4109400d821e0b5c00f800d004a00dc0038a2f0002001c169846b05a211dc5078039007a0b8c0db85d121a61574515403d80020b4c7c180a7027e095c1eb8e4b203a1024378403980020b4c23583170e860f545104037801a09a400388c0804b0b5c00680071451007e16b801e801b0b5c006801f821e080458b8afb002f0f5c1f2800a801b000416b82d3001a1b3c237800105ae0b4c7ed80a71fba007a006c10f000200fc16b82d304d2009470f80a7001a44cc4908103002e04fc02f4021a46e016a00bc00105a60f5c3a1400d80020b5c16980251c3e029c168803f04d2005c8678fa9003e0c5c0068742803f04fc00981790071005e00082d705a6009470f80a705ba0b7c01f8de904d2093c100803d008a04240008de90bca0b4c719860f05c6160c0108017006e2c2400885bf003e018c02484a10ace18b2010c00105a6468c88c8b07002208cc2df8aff003e018c024831700422ae2024c123028d01163818de9225a236c2c391a3097212f40789131243223641198568807b000416f85e505a609a491a803d225a235c029860f0c22035c17188cd1c9e0dfc06c402585a200fc6f485e505ae09a457b90df210605ec0128af5246a43742a78af322b2160c30882e301f9009600082d102f609a484190df0e0637a42f282d31ef60b8c022819f036609bc86e869d11ca1b5c0fd8fdd0049011684187030dbe01140fd856d11ca13e429190dc808b00041698e6d004a0b2c8de8ab4807f000416b846f05a500f657780fc807301cc0498058806302bc0414021864601da000c10f04c600041f280308003008400080130b86082a018c01316de008c35280218062001c00980230eca0084056803906ba00f4100810f002600c401f80f902d609d201fc0310402043c009877904e900f6018800700261d94087802f04c63b1c01e83d3007e3c3402b403f8402043c0098031025605ac6e8837d186d00f6010801306b900e60568031007a3c3401880ad007a0cbc0098039005e467479e403d821e) (ReplayFast.packedGroup 4 0xe3200dc00100ca06fc1eb827d0bca000c09086111ef60f740808583017a3e4c104401784fa282c0d285e51f0e12e425e813f0202016417b8155020d003e100810f000e003a009d1ff01c23e22007c97f130600040df83d7001b0f94001400b821e010400682010036001c007800b0026449c00b810d05d6269a00bc00d0082005c0df4013808206fc003800508d6002417180bd00260084396802514150016000800513890096003804105c6002401080bd002606fc1eb8024805325c44d94025800206fc27480470de223b44e24021836e048c2e98020802700040df816302da02544d389ab0202000416981bf225e01344cb400b802605440068041037e003c1f280251f26002c1eb90f2804b00340208036803b16ac2d4803280270004009805d194d006e000800d04020104003800f246a009417b8009005a043c00e8029066a006a014c0df00523d3200dc3dd0035007600680410402001c01282f70012043c01c802d001e2eec034801d005e052c008802b0b4600d201cc1bf01be05f4641816d02ce2282016c10f005a08fc0038041001a0804012800905ee06fc01c803b00ca14342a28583190605b44d389ab12de17941eb85b080770094020800d0c62037c006800f000e010491a8201004a00b401c81bf00120bdc01d86f502da)) (q (ReplayFast.packedGroup 3 0xf5c11391b104e20c6419090550de9000e0878001001e09f410081bf00ba004c0b1801102a2168c1f28003141606944fe8701029e0452001c00107ae000c6d8801d1355004e000805d037e037c007827d0016080400b816d05a6269c4d5801307ae155c2ae85e5014e000c3ec86f506aa0f7400f8456802f000402e81bf01be08040058025002e3afc0a1801b141627044d380271f55006e000800b001e009402e81bf0402006a012c00101be02c42ab855d103240041199134802f000402e81bf001e0804005801700370f5c2ae84e90dde37a400d855704e2280400e8e26803708040df83d709d21bbc6f4801b023e) (q (ReplayFast.packedGroup 2 0xb5c2ae883480070d64000c0410002000c018800a800708040018007002a0004007810f037e08040018007000a11ac06f800b01ee0f5c27486f1001a1b441718009000a06fc4d582d9124a008406980430051003e000810f037e08040018007000a11ac06f800b01ee00240b1816d020226ac0df84bd134e) (ReplayFast.packedGroup 1 0x26300460104000806d05ae000c000883b000a08cc2ab8836800b0004020801880070104000806d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27852 : (runProg 6 (evenMask 217) (s27852,get4 s27852 0) p27852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h74 h79 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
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
  have good : Claims4 f s27852 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4788,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,Z5411,Z1054,Z1054⟩,⟨Z2136,(R Z6819 u28 28),Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u7 Z335 7),Z4896,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨Z2274,(R (R Z7072 u28 28) u74 74),Z2274,Z2274⟩,Z3489⟩,⟨⟨Z582,Z5042,Z582,Z582⟩,⟨(R u1 Z1666 1),(R Z5640 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7456,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3800⟩,⟨⟨(R u1 Z814 1),Z5325,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5817,Z1879,Z1879⟩,⟨(R Z2771 u125 125),(R Z7743 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4387⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4813 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5432 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2204,Z6856,Z2204,Z2204⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u65 Z427 65),(R Z4939 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5575,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7136 u28 28) u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨Z632,Z5205,Z632,Z632⟩,⟨(R u36 Z1726 36),Z5736,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7525 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z882,(R Z5346 u96 96),Z882,Z882⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,⟨(R (R Z2875 u87 87) u103 103),Z7771,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4849,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1191,Z5479,Z1191,Z1191⟩,⟨Z2234,(R Z6887 u74 74),Z2234,Z2234⟩,Z3357⟩,⟨⟨(R Z514 u15 15),Z4970,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1485,(R Z5608 u96 96),Z1485,Z1485⟩,⟨Z2409,Z7229,Z2409,Z2409⟩,Z3671⟩,⟨⟨Z680,(R Z5238 u96 96),Z680,Z680⟩,⟨Z1765,Z5773,Z1765,Z1765⟩,⟨Z2659,Z7598,Z2659,Z2659⟩,Z4059⟩,⟨⟨Z915,Z5379,Z915,Z915⟩,⟨(R u7 Z1990 7),Z5861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7818,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4635⟩⟩,⟨⟨⟨Z270,Z4871,Z270,Z270⟩,⟨(R u121 Z1277 121),Z5507,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2250 36),Z6926,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3425⟩,⟨⟨Z547,(R Z4990 u96 96),Z547,Z547⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5624 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2472,Z7365,Z2472,Z2472⟩,Z3735⟩,⟨⟨(R u79 Z754 79),Z5300,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5793,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z7689 u28 28),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4283⟩,⟨⟨(R u84 Z1001 84),Z5395,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6743 u74 74),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u57 Z3029 57),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4792,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5415,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6839 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z339 7),Z4903,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),Z5550,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2281,(R Z7079 u74 74),Z2281,Z2281⟩,Z3501⟩,⟨⟨Z592,Z5048,Z592,Z592⟩,⟨(R u65 Z1694 65),(R Z5644 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7463,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨(R u1 Z827 1),Z5333,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1903,Z5825,Z1903,Z1903⟩,⟨Z2829,(R Z7749 u28 28),Z2829,Z2829⟩,Z4407⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5436 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2212,Z6860,Z2212,Z2212⟩,Z3321⟩,⟨⟨(R Z436 u74 74),Z4944,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1424,Z5580,Z1424,Z1424⟩,⟨Z2332,(R Z7146 u74 74),Z2332,Z2332⟩,Z3611⟩,⟨⟨(R u79 Z641 79),(R Z5209 u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1744,Z5744,Z1744,Z1744⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7534,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3861⟩,⟨⟨(R u84 Z892 84),(R Z5350 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1951,Z5849,Z1951,Z1951⟩,⟨(R u52 Z2884 52),Z7778,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4857,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1221 84),Z5492,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2238,(R (R Z6891 u28 28) u74 74),Z2238,Z2238⟩,Z3376⟩,⟨⟨(R u79 Z520 79),Z4977,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5612 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2426 u15 15),(R Z7253 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3677⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5242 u96 96),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1791,Z5779,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z7623,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4079⟩,⟨⟨(R Z940 u20 20),Z5383,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7826,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4663⟩⟩,⟨⟨⟨Z293,Z4876,Z293,Z293⟩,⟨Z1288,(R Z5512 u96 96),Z1288,Z1288⟩,⟨Z2254,(R Z6961 u28 28),Z2254,Z2254⟩,Z3437⟩,⟨⟨Z553,Z5016,Z553,Z553⟩,⟨Z1558,(R Z5628 u96 96),Z1558,Z1558⟩,⟨(R (R Z2480 u46 46) u64 64),Z7391,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3752⟩,⟨⟨Z774,Z5308,Z774,Z774⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5799,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2735,(R Z7693 u28 28),Z2735,Z2735⟩,Z4299⟩,⟨⟨(R u84 Z1008 84),Z5399,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57),Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5421,Z1076,Z1076⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6843 u28 28),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4928,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5560,Z1375,Z1375⟩,⟨(R Z2290 u100 100),(R Z7103 u74 74),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3524⟩,⟨⟨Z599,(R Z5195 u96 96),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5648 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7470,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u65 Z847 65),Z5337,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5831,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2836,(R Z7754 u28 28),Z2836,Z2836⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4830 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5441 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z6866,Z2219,Z2219⟩,Z3333⟩,⟨⟨Z459,Z4948,Z459,Z459⟩,⟨(R u84 Z1434 84),(R Z5598 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7158 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z653,Z5229,Z653,Z653⟩,⟨Z1757,Z5753,Z1757,Z1757⟩,⟨(R u52 Z2623 52),(R Z7588 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3868⟩,⟨⟨(R u84 Z902 84),Z5371,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5853,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7790,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4587⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4862,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1244 57),Z5496,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z6895 u74 74),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u79 Z526 79),(R Z4982 u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5616 u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u79 Z2440 79),Z7283,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3708⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5246 u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5783,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u52 Z2668 52),(R Z7647 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4235⟩,⟨⟨(R u84 Z945 84),Z5387,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z2041 36),Z5871,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2962 121),Z7843,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4727⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4884,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1316,(R Z5516 u96 96),Z1316,Z1316⟩,⟨Z2258,Z6988,Z2258,Z2258⟩,Z3446⟩,⟨⟨Z561,Z5022,Z561,Z561⟩,⟨(R u79 Z1591 79),(R Z5632 u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u128 Z2497 128),Z7435,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3759⟩,⟨⟨(R Z780 u15 15),Z5316,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5806,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7727,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4327⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5403,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3048 121),(R Z4771 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4800 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5425,Z1088,Z1088⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨(R Z2294 u100 100),(R (R Z7130 u28 28) u74 74),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3550⟩,⟨⟨(R u79 Z626 79),Z5201,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1712,(R Z5652 u96 96),Z1712,Z1712⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5342 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5840,Z1924,Z1924⟩,⟨Z2856,(R Z7762 u28 28),Z2856,Z2856⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4834 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5468,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2224,Z6878,Z2224,Z2224⟩,Z3351⟩,⟨⟨Z493,Z4952,Z493,Z493⟩,⟨(R Z1443 u96 96),(R Z5604 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2401,(R Z7192 u28 28),Z2401,Z2401⟩,Z3661⟩,⟨⟨(R u30 Z658 30),Z5233,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1761 u100 100),Z5766,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2655,(R Z7592 u28 28),Z2655,Z2655⟩,Z3882⟩,⟨⟨(R u84 Z906 84),Z5375,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1981 7),Z5857,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2924 128),Z7803,(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4611⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4867,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z5503,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,(R Z6900 u74 74),Z2246,Z2246⟩,Z3413⟩,⟨⟨Z535,(R Z4986 u96 96),Z535,Z535⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5620 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z7340,Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5286,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u36 Z1820 36),Z5787,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7659,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,(R Z4263 u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5391,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2054,(R Z6731 u74 74),Z2054,Z2054⟩,(R u57 Z3019 57),Z4737⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4891,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5520 u96 96),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u36 Z2262 36),(R Z7000 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3470⟩,⟨⟨Z578,Z5037,Z578,Z578⟩,⟨Z1614,(R Z5636 u96 96),Z1614,Z1614⟩,⟨Z2507,(R Z7449 u28 28),Z2507,Z2507⟩,Z3775⟩,⟨⟨(R u79 Z791 79),Z5321,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1836 36),Z5812,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7736 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4369 u96 96)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5407,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2123 121),Z6788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121),Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1056,Z5412,Z1056,Z1056⟩,⟨Z2145,Z6820,Z2145,Z2145⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4899,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),Z5541,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2275,(R Z7073 u74 74),Z2275,Z2275⟩,Z3491⟩,⟨⟨Z589,Z5044,Z589,Z589⟩,⟨(R u1 Z1672 1),(R Z5641 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z7457,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩,⟨⟨(R u1 Z817 1),Z5326,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨Z2825,(R Z7744 u28 28),Z2825,Z2825⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5433 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,Z6857,Z2207,Z2207⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5576,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7137 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3575⟩,⟨⟨Z635,Z5206,Z635,Z635⟩,⟨Z1729,Z5740,Z1729,Z1729⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7526 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R Z5347 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5846,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u87 87) u103 103),Z7772,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4852,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),Z5480,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2235,(R Z6888 u74 74),Z2235,Z2235⟩,Z3372⟩,⟨⟨(R Z515 u15 15),Z4972,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1487,(R Z5609 u96 96),Z1487,Z1487⟩,⟨Z2412,(R Z7248 u28 28),Z2412,Z2412⟩,Z3672⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5239 u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u36 Z1767 36),Z5776,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2660 u116 116),Z7600,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4065⟩,⟨⟨Z917,Z5380,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7820,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4639⟩⟩,⟨⟨⟨Z290,Z4873,Z290,Z290⟩,⟨(R u121 Z1279 121),Z5508,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2251 36),Z6927,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3427⟩,⟨⟨Z548,Z5010,Z548,Z548⟩,⟨Z1553,(R Z5625 u96 96),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z7372,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3737⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R u36 Z1825 36),Z5794,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7690 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z4291⟩,⟨⟨(R u84 Z1002 84),Z5396,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6744 u74 74),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u57 Z3030 57),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5416,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6840 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u7 Z340 7),Z4921,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,Z5556,Z1370,Z1370⟩,⟨Z2284,(R Z7090 u74 74),Z2284,Z2284⟩,Z3503⟩,⟨⟨(R Z593 u74 74),Z5054,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u65 Z1695 65),(R Z5645 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3808⟩,⟨⟨(R u65 Z840 65),Z5334,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,Z5826,Z1905,Z1905⟩,⟨Z2830,(R Z7750 u28 28),Z2830,Z2830⟩,Z4411⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5437 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2214,Z6863,Z2214,Z2214⟩,Z3323⟩,⟨⟨Z452,Z4945,Z452,Z452⟩,⟨(R u84 Z1428 84),Z5582,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,(R Z7147 u74 74),Z2336,Z2336⟩,Z3613⟩,⟨⟨Z644,Z5221,Z644,Z644⟩,⟨Z1746,Z5750,Z1746,Z1746⟩,⟨Z2613,Z7557,Z2613,Z2613⟩,Z3863⟩,⟨⟨(R u84 Z894 84),(R Z5351 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1954,Z5850,Z1954,Z1954⟩,⟨(R u52 Z2885 52),Z7781,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4543⟩⟩,⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5493,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2239,(R Z6892 u74 74),Z2239,Z2239⟩,Z3378⟩,⟨⟨Z522,Z4978,Z522,Z522⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5613 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2428,(R Z7254 u28 28),Z2428,Z2428⟩,Z3689⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5243 u96 96),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1805,Z5780,Z1805,Z1805⟩,⟨(R Z2664 u116 116),Z7631,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4099⟩,⟨⟨(R Z941 u20 20),Z5384,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z5867,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7827,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4671⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4881,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u30 Z1294 30),(R Z5513 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2255,(R Z6972 u28 28),Z2255,Z2255⟩,Z3441⟩,⟨⟨Z555,Z5018,Z555,Z555⟩,⟨Z1560,(R Z5629 u96 96),Z1560,Z1560⟩,⟨Z2485,(R Z7413 u28 28),Z2485,Z2485⟩,Z3756⟩,⟨⟨Z776,Z5310,Z776,Z776⟩,⟨(R u36 Z1829 36),Z5800,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7694 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4303⟩,⟨⟨(R u84 Z1010 84),Z5400,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2089 57),(R Z6769 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5422,Z1077,Z1077⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6844 u28 28),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4931,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,Z5564,Z1377,Z1377⟩,⟨Z2291,(R Z7123 u74 74),Z2291,Z2291⟩,Z3545⟩,⟨⟨(R Z620 u15 15),Z5198,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5649 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7479,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3825⟩,⟨⟨(R u65 Z849 65),Z5338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5835,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2848,(R Z7755 u28 28),Z2848,Z2848⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4831 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5442 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6869,Z2220,Z2220⟩,Z3337⟩,⟨⟨Z461,Z4949,Z461,Z461⟩,⟨(R u84 Z1435 84),(R Z5599 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7160 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z654,Z5230,Z654,Z654⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2625,(R Z7589 u28 28),Z2625,Z2625⟩,Z3875⟩,⟨⟨(R u84 Z903 84),Z5372,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5854,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z2912 128),Z7791,(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4595⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z5498,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6896 u74 74),Z2243,Z2243⟩,Z3386⟩,⟨⟨Z529,(R Z4983 u96 96),Z529,Z529⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5617 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u79 Z2443 79),Z7295,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3710⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5270,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5784,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z7648 u28 28),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z4251⟩,⟨⟨(R u84 Z947 84),Z5388,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z2042 36),Z5872,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2963 121),Z7845,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4734⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5517 u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u36 Z2259 36),(R Z6994 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3447⟩,⟨⟨Z564,Z5029,Z564,Z564⟩,⟨Z1592,(R Z5633 u96 96),Z1592,Z1592⟩,⟨Z2498,(R Z7445 u28 28),Z2498,Z2498⟩,Z3760⟩,⟨⟨(R Z783 u15 15),Z5317,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u36 Z1833 36),Z5808,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2745 u61 61),Z7729,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4343⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5404,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6783 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3055 121),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5426,Z1103,Z1103⟩,⟨Z2194,Z6849,Z2194,Z2194⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u1 Z398 1),Z4936,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5571,Z1389,Z1389⟩,⟨Z2295,(R (R Z7132 u28 28) u74 74),Z2295,Z2295⟩,Z3551⟩,⟨⟨(R u79 Z628 79),Z5202,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1720,Z5714,Z1720,Z1720⟩,⟨(R u52 Z2576 52),(R Z7502 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z5343 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨Z2862,(R Z7763 u28 28),Z2862,Z2862⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4835 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,(R Z6884 u74 74),Z2226,Z2226⟩,Z3352⟩,⟨⟨Z496,(R Z4953 u96 96),Z496,Z496⟩,⟨Z1447,(R Z5605 u96 96),Z1447,Z1447⟩,⟨Z2402,Z7193,Z2402,Z2402⟩,Z3663⟩,⟨⟨Z663,Z5234,Z663,Z663⟩,⟨(R Z1762 u100 100),Z5768,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,(R Z7593 u28 28),Z2656,Z2656⟩,Z3883⟩,⟨⟨Z907,Z5376,Z907,Z907⟩,⟨(R u7 Z1984 7),Z5858,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7808,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4619⟩⟩,⟨⟨⟨Z247,Z4868,Z247,Z247⟩,⟨(R u121 Z1271 121),Z5504,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2247 36),(R Z6907 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3415⟩,⟨⟨(R u79 Z538 79),(R Z4987 u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5621 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,Z7348,Z2459,Z2459⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5292,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5788,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2677 52),Z7663,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4271⟩,⟨⟨(R u84 Z997 84),Z5392,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2070,(R Z6733 u74 74),Z2070,Z2070⟩,(R u57 Z3020 57),(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4892,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5532,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2269,(R Z7038 u74 74),Z2269,Z2269⟩,Z3471⟩,⟨⟨Z579,Z5039,Z579,Z579⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5637 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7450 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z797,Z5322,Z797,Z797⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5814,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7737 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4371 u96 96)⟩,⟨⟨Z1023,Z5408,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z6789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121),Z4784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4790,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1058,Z5413,Z1058,Z1058⟩,⟨Z2151,Z6825,Z2151,Z2151⟩,(R u128 Z3104 128)⟩,⟨⟨(R u7 Z337 7),Z4901,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5544,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2278,(R Z7077 u74 74),Z2278,Z2278⟩,Z3495⟩,⟨⟨Z590,Z5045,Z590,Z590⟩,⟨(R u65 Z1689 65),(R Z5642 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7458,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R Z5327 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z5820,Z1894,Z1894⟩,⟨Z2826,(R Z7745 u28 28),Z2826,Z2826⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5434 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2209,Z6858,Z2209,Z2209⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1422 84),Z5578,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7140 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u79 Z637 79),Z5207,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1731,Z5741,Z1731,Z1731⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7527 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R Z888 u20 20),(R Z5348 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5847,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2877 u87 87) u103 103),Z7775,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u20 20),Z5486,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2236,(R Z6889 u74 74),Z2236,Z2236⟩,Z3373⟩,⟨⟨(R Z518 u15 15),Z4973,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1490,(R Z5610 u96 96),Z1490,Z1490⟩,⟨Z2413,(R Z7250 u28 28),Z2413,Z2413⟩,Z3674⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5240 u96 96),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1770 36),Z5777,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2661 u116 116),Z7604,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4067⟩,⟨⟨Z928,Z5381,Z928,Z928⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7823,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4647⟩⟩,⟨⟨⟨Z291,Z4874,Z291,Z291⟩,⟨(R u121 Z1280 121),(R Z5510 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,Z6931,Z2252,Z2252⟩,Z3428⟩,⟨⟨Z550,Z5013,Z550,Z550⟩,⟨Z1554,(R Z5626 u96 96),Z1554,Z1554⟩,⟨(R (R Z2477 u46 46) u64 64),Z7383,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3738⟩,⟨⟨Z770,Z5304,Z770,Z770⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5796,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2719,(R Z7691 u28 28),Z2719,Z2719⟩,Z4295⟩,⟨⟨(R u84 Z1004 84),Z5397,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6749,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u57 Z3031 57),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4794,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),Z5417,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2164,(R Z6841 u28 28),Z2164,Z2164⟩,Z3231⟩,⟨⟨(R u7 Z341 7),Z4923,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,Z5557,Z1372,Z1372⟩,⟨Z2287,(R (R Z7097 u28 28) u74 74),Z2287,Z2287⟩,Z3505⟩,⟨⟨(R Z595 u74 74),Z5193,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1698 65),(R Z5646 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7465,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3821⟩,⟨⟨(R u65 Z843 65),Z5335,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5827,Z1914,Z1914⟩,⟨Z2833,(R Z7751 u28 28),Z2833,Z2833⟩,Z4419⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4828 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5438 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,Z6864,Z2216,Z2216⟩,Z3325⟩,⟨⟨Z453,Z4946,Z453,Z453⟩,⟨(R u84 Z1429 84),Z5584,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,(R Z7153 u74 74),Z2339,Z2339⟩,Z3615⟩,⟨⟨(R Z650 u69 69),(R Z5222 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1755,Z5751,Z1755,Z1755⟩,⟨(R u52 Z2619 52),(R Z7568 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3864⟩,⟨⟨Z897,Z5367,Z897,Z897⟩,⟨Z1957,Z5851,Z1957,Z1957⟩,⟨Z2888,Z7787,Z2888,Z2888⟩,Z4551⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨Z2240,(R Z6893 u74 74),Z2240,Z2240⟩,Z3382⟩,⟨⟨Z523,(R Z4980 u96 96),Z523,Z523⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5614 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u79 Z2431 79),(R Z7256 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3696⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5244 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5781,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2665,(R Z7633 u28 28),Z2665,Z2665⟩,Z4191⟩,⟨⟨(R Z942 u20 20),Z5385,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7831,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4683⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4882,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u30 Z1305 30),(R Z5514 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2256 36),Z6978,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3443⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨Z1566,(R Z5630 u96 96),Z1566,Z1566⟩,⟨(R u128 Z2486 128),Z7414,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3757⟩,⟨⟨Z777,Z5313,Z777,Z777⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5804,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7696 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4307⟩,⟨⟨(R u84 Z1013 84),Z5401,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2095 57),Z6771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3046 121),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4798,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5423,Z1079,Z1079⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z6845 u28 28),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u128 Z3247 128)⟩,⟨⟨Z387,Z4932,Z387,Z387⟩,⟨Z1381,Z5566,Z1381,Z1381⟩,⟨(R Z2292 u100 100),(R (R Z7128 u28 28) u74 74),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3546⟩,⟨⟨(R Z621 u15 15),Z5199,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5650 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7480,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3826⟩,⟨⟨(R u65 Z851 65),Z5339,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u69 69),Z5836,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2850,(R Z7759 u28 28),Z2850,Z2850⟩,(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4832 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6874,Z2222,Z2222⟩,Z3339⟩,⟨⟨Z462,Z4950,Z462,Z462⟩,⟨Z1436,(R Z5601 u96 96),Z1436,Z1436⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7163 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u30 Z655 30),Z5231,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1759 u100 100),Z5755,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩,Z3880⟩,⟨⟨(R u84 Z904 84),Z5373,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5855,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z2913 128),Z7798,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4599⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4865,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z5500,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),(R Z6897 u74 74),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3388⟩,⟨⟨(R u79 Z531 79),(R Z4984 u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5618 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u79 Z2446 79),(R Z7322 u28 28),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3712⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5275,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5785,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 Z2671 52),(R Z7651 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4255⟩,⟨⟨(R u84 Z952 84),Z5389,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2044,(R Z6713 u74 74),Z2044,Z2044⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4735⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4887,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5518 u96 96),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u36 Z2260 36),(R Z6996 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3449⟩,⟨⟨(R Z571 u28 28),Z5031,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u79 Z1595 79),(R Z5634 u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u128 Z2499 128),(R Z7446 u28 28),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3762⟩,⟨⟨(R u79 Z785 79),Z5318,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5810,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2761,(R Z7733 u28 28),Z2761,Z2761⟩,Z4355⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5405,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3056 121),Z4777⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4807,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨Z2196,Z6851,Z2196,Z2196⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u1 Z402 1),Z4937,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨Z2308,(R (R Z7133 u28 28) u74 74),Z2308,Z2308⟩,Z3569⟩,⟨⟨(R u79 Z629 79),Z5203,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u36 Z1723 36),Z5715,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7508,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3837⟩,⟨⟨Z859,(R Z5344 u96 96),Z859,Z859⟩,⟨Z1928,Z5842,Z1928,Z1928⟩,⟨(R Z2872 u103 103),(R Z7767 u28 28),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4836 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),Z5472,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2230,(R Z6885 u74 74),Z2230,Z2230⟩,Z3353⟩,⟨⟨Z497,Z4956,Z497,Z497⟩,⟨Z1461,(R Z5606 u96 96),Z1461,Z1461⟩,⟨Z2404,Z7198,Z2404,Z2404⟩,Z3666⟩,⟨⟨(R u30 Z664 30),(R Z5236 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1763,Z5769,Z1763,Z1763⟩,⟨Z2657,(R Z7594 u28 28),Z2657,Z2657⟩,Z3884⟩,⟨⟨Z908,Z5377,Z908,Z908⟩,⟨(R u7 Z1986 7),Z5859,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7809,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4623⟩⟩,⟨⟨⟨Z268,Z4869,Z268,Z268⟩,⟨(R u121 Z1274 121),Z5505,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6920,Z2248,Z2248⟩,Z3422⟩,⟨⟨(R Z543 u67 67),(R Z4988 u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5622 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2461,(R Z7357 u28 28),Z2461,Z2461⟩,Z3722⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5296,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u36 Z1822 36),Z5790,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7669,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4275⟩,⟨⟨(R u84 Z998 84),Z5393,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z6738 u28 28) u74 74),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u57 Z3021 57),Z4741⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4893,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,Z5535,Z1341,Z1341⟩,⟨Z2271,(R (R Z7043 u28 28) u74 74),Z2271,Z2271⟩,Z3472⟩,⟨⟨Z580,Z5040,Z580,Z580⟩,⟨Z1659,(R Z5638 u96 96),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z7452 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5323,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5815,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7740 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4379⟩,⟨⟨Z1032,Z5409,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6796 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3060 121),Z4785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4791,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,Z5414,Z1067,Z1067⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6829 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u128 Z3116 128)⟩,⟨⟨(R u7 Z338 7),Z4902,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z5549,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,(R Z7078 u74 74),Z2280,Z2280⟩,Z3500⟩,⟨⟨Z591,Z5046,Z591,Z591⟩,⟨(R u65 Z1692 65),(R Z5643 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7460,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩,⟨⟨(R u1 Z825 1),Z5332,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,⟨Z2827,(R Z7747 u28 28),Z2827,Z2827⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4819,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5435 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2210,Z6859,Z2210,Z2210⟩,Z3319⟩,⟨⟨(R u65 Z431 65),Z4943,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1423,Z5579,Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7141 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u79 Z638 79),Z5208,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1743,Z5742,Z1743,Z1743⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7530 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R u84 Z891 84),(R Z5349 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5848,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z7777,Z2878,Z2878⟩,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4856,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1207 u20 20),Z5488,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2237,(R Z6890 u74 74),Z2237,Z2237⟩,Z3375⟩,⟨⟨(R Z519 u15 15),Z4974,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5611 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2423 u15 15),(R Z7252 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3675⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5241 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1773 36),Z5778,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2662 u116 116),Z7615,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4071 u96 96)⟩,⟨⟨(R Z938 u20 20),Z5382,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z5865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7824,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4659⟩⟩,⟨⟨⟨Z292,Z4875,Z292,Z292⟩,⟨Z1282,(R Z5511 u96 96),Z1282,Z1282⟩,⟨(R u36 Z2253 36),Z6955,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3430⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨Z1557,(R Z5627 u96 96),Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),Z7388,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨(R u36 Z1827 36),Z5797,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2731,(R Z7692 u28 28),Z2731,Z2731⟩,Z4297⟩,⟨⟨(R u84 Z1007 84),Z5398,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,(R u57 Z3032 57),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5418 u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6842 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4924 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,Z5558,Z1373,Z1373⟩,⟨(R Z2289 u100 100),(R Z7102 u74 74),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3506⟩,⟨⟨(R Z596 u74 74),Z5194,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u65 Z1700 65),(R Z5647 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7469,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u65 Z845 65),Z5336,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5829,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2834,(R Z7753 u28 28),Z2834,Z2834⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4829 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5440 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2217,Z6865,Z2217,Z2217⟩,Z3326⟩,⟨⟨Z456,Z4947,Z456,Z456⟩,⟨Z1430,Z5586,Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7154 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3618⟩,⟨⟨Z652,Z5228,Z652,Z652⟩,⟨Z1756,Z5752,Z1756,Z1756⟩,⟨(R u52 Z2620 52),(R Z7578 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3866⟩,⟨⟨(R u84 Z901 84),Z5370,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1963,Z5852,Z1963,Z1963⟩,⟨(R u52 Z2897 52),Z7788,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4579⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4861,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z6894 u74 74),Z2241,Z2241⟩,Z3384⟩,⟨⟨(R u79 Z525 79),(R Z4981 u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5615 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2439,Z7260,Z2439,Z2439⟩,Z3707⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5245 u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5782,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u52 Z2667 52),Z7639,(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4203 u96 96)⟩,⟨⟨Z943,Z5386,Z943,Z943⟩,⟨(R u36 Z2035 36),Z5869,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2961 121),Z7834,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4711⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4883,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5515 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2257 36),(R Z6982 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3445⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨(R Z1578 u15 15),(R Z5631 u96 96),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u128 Z2490 128),(R Z7434 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3758⟩,⟨⟨(R Z779 u15 15),(R Z5314 u96 96),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u36 Z1831 36),Z5805,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7723,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4311⟩,⟨⟨(R u84 Z1017 84),Z5402,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2112 121),Z6772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3047 121),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5424,Z1082,Z1082⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z6847 u28 28),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u1 Z389 1),Z4934,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5567,Z1384,Z1384⟩,⟨(R Z2293 u100 100),(R (R Z7129 u28 28) u74 74),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3547⟩,⟨⟨(R Z625 u15 15),Z5200,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1706,(R Z5651 u96 96),Z1706,Z1706⟩,⟨Z2556,Z7483,Z2556,Z2556⟩,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z5341 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5837,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2852,(R Z7760 u28 28),Z2852,Z2852⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4833 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,Z3341⟩,⟨⟨Z465,Z4951,Z465,Z465⟩,⟨(R u84 Z1440 84),(R Z5602 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2347 u125 125),(R Z7164 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩,⟨⟨Z657,Z5232,Z657,Z657⟩,⟨(R Z1760 u100 100),Z5759,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2652,(R Z7591 u28 28),Z2652,Z2652⟩,Z3881⟩,⟨⟨(R u84 Z905 84),Z5374,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5856,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2914,Z7799,Z2914,Z2914⟩,Z4607⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z5502,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R Z6898 u74 74),Z2245,Z2245⟩,Z3412⟩,⟨⟨(R u79 Z532 79),(R Z4985 u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5619 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2448 u103 103),Z7338,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3713⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5279,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u36 Z1819 36),Z5786,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7656,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4259⟩,⟨⟨Z958,Z5390,Z958,Z958⟩,⟨(R u36 Z2047 36),(R Z6721 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3018,Z4736⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4888,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5519 u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2261,(R Z6997 u28 28),Z2261,Z2261⟩,Z3469⟩,⟨⟨Z577,Z5036,Z577,Z577⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5635 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u128 Z2500 128),(R Z7448 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3763⟩,⟨⟨(R u79 Z788 79),Z5319,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5811,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2764,(R Z7734 u28 28),Z2764,Z2764⟩,Z4359⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5406,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3057 121),Z4778⟩⟩⟩,⟨⟨⟨⟨Z35,Z4812,Z35,Z35⟩,⟨Z1108,Z5430,Z1108,Z1108⟩,⟨Z2198,Z6852,Z2198,Z2198⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u65 Z424 65),Z4938,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5574,Z1391,Z1391⟩,⟨Z2310,(R (R Z7134 u28 28) u74 74),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z631,Z5204,Z631,Z631⟩,⟨(R u36 Z1724 36),Z5723,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2596,Z7518,Z2596,Z2596⟩,Z3840⟩,⟨⟨Z864,(R Z5345 u96 96),Z864,Z864⟩,⟨Z1931,Z5843,Z1931,Z1931⟩,⟨(R (R Z2874 u87 87) u103 103),Z7769,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4837 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5475,Z1182,Z1182⟩,⟨Z2233,(R Z6886 u74 74),Z2233,Z2233⟩,Z3355⟩,⟨⟨Z503,(R Z4966 u96 96),Z503,Z503⟩,⟨(R Z1473 u61 61),(R Z5607 u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2407,(R Z7217 u28 28),Z2407,Z2407⟩,Z3670⟩,⟨⟨(R u30 Z669 30),(R Z5237 u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1764 u100 100),Z5772,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,(R Z7596 u28 28),Z2658,Z2658⟩,Z3885⟩,⟨⟨Z909,Z5378,Z909,Z909⟩,⟨(R u7 Z1987 7),Z5860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7812,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4627⟩⟩,⟨⟨⟨Z269,Z4870,Z269,Z269⟩,⟨(R u121 Z1276 121),Z5506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z6923,Z2249,Z2249⟩,Z3424⟩,⟨⟨Z546,(R Z4989 u96 96),Z546,Z546⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5623 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2463,(R Z7358 u28 28),Z2463,Z2463⟩,Z3733⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5298,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u36 Z1823 36),Z5791,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7675,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4279⟩,⟨⟨(R u84 Z999 84),Z5394,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6739 u74 74),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u57 Z3022 57),Z4742⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z4895,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1353,Z5539,Z1353,Z1353⟩,⟨Z2272,(R Z7049 u74 74),Z2272,Z2272⟩,Z3475⟩,⟨⟨Z581,Z5041,Z581,Z581⟩,⟨(R u1 Z1663 1),(R Z5639 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z7453,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨Z811,Z5324,Z811,Z811⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7741 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4383⟩,⟨⟨Z1044,Z5410,Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3069,(R Z4786 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27852 ok27852)

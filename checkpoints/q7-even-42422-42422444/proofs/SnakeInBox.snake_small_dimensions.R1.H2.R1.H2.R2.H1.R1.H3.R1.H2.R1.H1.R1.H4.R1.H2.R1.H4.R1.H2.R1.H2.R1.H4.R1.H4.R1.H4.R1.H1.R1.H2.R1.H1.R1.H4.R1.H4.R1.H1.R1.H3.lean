import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s16187 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150566944242804670516) (lf 155653) (lf 155653)) (node (lf 8120508441) (lf 936830091722440724) (lf 8120508441) (lf 8120508441)) (lf 132506789388457) (lf 112162400469046)) (node (node (lf 14362787991) (lf 8634103149472806371386) (lf 14362787991) (lf 14362787991)) (node (lf 57729796874249) (lf 7674593220167616217120) (lf 57729796874249) (lf 57729796874249)) (lf 2023543) (lf 7527028270378879615000)) (node (node (lf 2886000675) (lf 675614712641273864) (lf 2886000675) (lf 2886000675)) (node (lf 122609976631447) (lf 7674728344649111994430) (lf 122609976631447) (lf 122609976631447)) (lf 3522875) (lf 7896017203845363302440)) (node (node (lf 26941055082509) (lf 8191237149027105013768) (lf 26941055082509) (lf 26941055082509)) (lf 123710025179345) (lf 98966247473176) (lf 963864884029227052))) (node (node (node (lf 79791760605864921497911300) (lf 9150422830154240180278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 516127) (lf 7969885233938512265236) (lf 516127) (lf 516127)) (lf 876645) (lf 136351925076026)) (node (node (lf 84122774184073) (lf 8855446073854818779212) (lf 84122774184073) (lf 84122774184073)) (node (lf 13960323268) (lf 8560262115688654241824) (lf 13960323268) (lf 13960323268)) (lf 1693419988264484952) (lf 8264961083723387158552)) (node (node (lf 127005875314855) (lf 891787497707880456) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106505241) (lf 8560181070686570725444) (lf 48934106505241) (lf 48934106505241)) (lf 3260747) (lf 8855256902879259574312)) (node (node (lf 3288703017) (lf 738671705165299724) (lf 3288703017) (lf 3288703017)) (lf 127558718603460) (lf 116558702215196) (lf 8412724198492798189612))) (node (node (node (lf 5435957261) (lf 8265096208204882935862) (lf 5435957261) (lf 5435957261)) (node (lf 55531042086981) (lf 8781505945485701529622) (lf 55531042086981) (lf 55531042086981)) (lf 131957436268774) (lf 128657088397396)) (node (node (lf 10404368998033204142098) (lf 9150593984532266614870) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1728595) (lf 7969885243834116915238) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 9150548914451132366872)) (node (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (node (lf 136903762043033) (lf 8781695128555888640080) (lf 136903762043033) (lf 136903762043033)) (lf 3490145) (lf 8486466136592473571368)) (node (node (lf 3557072917) (lf 4966268940) (lf 3557072917) (lf 3557072917)) (lf 131407143526567) (lf 123156577386536) (lf 8412535051706494795828))) (node (node (node (lf 117110136348821) (lf 8486511180285328752694) (lf 117110136348821) (lf 117110136348821)) (node (lf 48933166964805) (lf 96760244813850) (lf 48933166964805) (lf 48933166964805)) (lf 16175145169) (lf 131956428636256)) (node (node (lf 6375596059) (lf 74768535617544) (lf 6375596059) (lf 6375596059)) (node (lf 118761551593620) (lf 1044953867785797674) (lf 118761551593620) (lf 118761551593620)) (lf 3195163) (lf 9150404801462079504412)) (node (node (lf 32438747504683) (lf 7231916385199915925512) (lf 32438747504683) (lf 32438747504683)) (lf 1794258) (lf 3473785) (lf 8633886968994110799916)) (node (node (lf 855784546461073558) (lf 1071953475719790604) (lf 855784546461073558) (lf 855784546461073558)) (lf 66527500754985) (lf 136350985551916) (lf 8633995059783214399540)))) (node (node (node (node (lf 286739) (lf 8486529193584326639668) (lf 286739) (lf 286739)) (node (lf 1414164371814629418) (lf 720657307058569236) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1117020816129425576) (lf 125356540198966)) (node (node (lf 1677910037) (lf 1053958868151468104) (lf 1677910037) (lf 1677910037)) (node (lf 58829174317131) (lf 8191147090228696973344) (lf 58829174317131) (lf 58829174317131)) (lf 974951) (lf 9150341748868272947224)) (node (node (lf 88253503491431971867082756) (lf 7231799291609604079624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9076798002144061571222) (lf 8191246185913173721150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162439) (lf 8633886966795087544360)) (node (node (lf 1417380) (lf 7969885227341442498568) (lf 1417380) (lf 1417380)) (lf 1859683) (lf 116558433779736) (lf 8412634126500250615852))) (node (node (node (lf 11275534473) (lf 1008906378532159542) (lf 11275534473) (lf 11275534473)) (node (lf 1564858) (lf 855766396733440022) (lf 1564858) (lf 1564858)) (lf 925773) (lf 15033172040)) (node (node (lf 119307280507017) (lf 9150639015030982262860) (lf 119307280507017) (lf 119307280507017)) (node (lf 7449731147) (lf 8191327236412815376420) (lf 7449731147) (lf 7449731147)) (lf 210014640652382) (lf 8855256894083166552088)) (node (node (lf 15436529831) (lf 1071931485487054856) (lf 15436529831) (lf 15436529831)) (node (lf 53332287332377) (lf 1071965570347909190) (lf 53332287332377) (lf 53332287332377)) (lf 3391829) (lf 9150422822457658785832)) (node (node (lf 11879678120) (lf 855765297221763084) (lf 11879678120) (lf 11879678120)) (lf 127558718357668) (lf 126454307012636) (lf 8634103141776224976940))) (node (node (node (lf 1543675923) (lf 9150539923744552026166) (lf 1543675923) (lf 1543675923)) (node (lf 15302557893) (lf 7969885235038023893014) (lf 15302557893) (lf 15302557893)) (lf 16040935654) (lf 128657222615126)) (node (node (lf 18143888236557) (lf 9150639022727563657306) (lf 18143888236557) (lf 18143888236557)) (node (lf 14430150867) (lf 8560262118987189125158) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 9150611964845915668504)) (node (node (lf 128104447402149) (lf 747672309900558344) (lf 128104447402149) (lf 128104447402149)) (lf 1117015867454570708) (lf 3457383) (lf 8412724196293774934056)) (node (node (lf 12148048020) (lf 87963749056524) (lf 12148048020) (lf 12148048020)) (lf 8781695141208057757862) (lf 131952670539816) (lf 9150404814656219037748))) (node (node (node (lf 116560313417877) (lf 8486529194683838267446) (lf 116560313417877) (lf 116560313417877)) (node (lf 57729796874311) (lf 1071953475719790618) (lf 57729796874311) (lf 57729796874311)) (lf 974947) (lf 131956697071716)) (node (node (lf 1318945) (lf 792708304429219848) (lf 1318945) (lf 1318945)) (node (lf 48934106488855) (lf 8191210149419573297200) (lf 48934106488855) (lf 48934106488855)) (lf 3309861) (lf 774711499716657192)) (node (node (lf 58827831877675) (lf 7969786148149640167432) (lf 58827831877675) (lf 58827831877675)) (lf 6510338139) (lf 3416479) (lf 819749695013699628)) (node (node (lf 1107989974220062870) (lf 999917870841004044) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66527500738633) (lf 112162266251316) (lf 8265096207105371308084)))) (node (node (node (node (lf 2483134469) (lf 9150639001836842729524) (lf 2483134469) (lf 2483134469)) (node (lf 1532082) (lf 720657309206052884) (lf 1532082) (lf 1532082)) (lf 7181262891) (lf 136351656640566)) (node (node (lf 5972893719) (lf 1117010363385823304) (lf 5972893719) (lf 5972893719)) (node (lf 12175328519692063703115) (lf 8781505950983259668512) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16712130791) (lf 6715425574329711493144)) (node (node (lf 125906229502117) (lf 7969669054559328321544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777753) (lf 7969930293024530235454) (lf 1777753) (lf 1777753)) (lf 3293511) (lf 7527091329569755938856)) (node (node (lf 4228259887) (lf 936823494653067272) (lf 4228259887) (lf 4228259887)) (lf 15772459235) (lf 131951596797976) (lf 7896161321232462676012))) (node (node (node (lf 42334217805837) (lf 1116992771199664182) (lf 42334217805837) (lf 42334217805837)) (node (lf 516129) (lf 8191075027137100775446) (lf 516129) (lf 516129)) (lf 630829) (lf 16107044936)) (node (node (lf 119307817394313) (lf 9150548947436481200212) (lf 119307817394313) (lf 119307817394313)) (node (lf 62128917192781) (lf 7969786164642314584102) (lf 62128917192781) (lf 62128917192781)) (lf 2040033) (lf 1008889885857742872)) (node (node (lf 57727649128487) (lf 7674566185375712411656) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526963769417) (lf 8191327255104513048646) (lf 66526963769417) (lf 66526963769417)) (lf 3424599) (lf 1080956277062434856)) (node (node (lf 131953275011240) (lf 972858889278226444) (lf 131953275011240) (lf 131953275011240)) (lf 57731273252903) (lf 94569274638376) (lf 9150638997438796218412))) (node (node (node (lf 29139004497941) (lf 8634040096878999814198) (lf 29139004497941) (lf 29139004497941)) (node (lf 56630687899719) (lf 855771894291628058) (lf 56630687899719) (lf 56630687899719)) (lf 7583965233) (lf 125358956118106)) (node (node (lf 10738704532) (lf 9150639026026098540640) (lf 10738704532) (lf 10738704532)) (node (lf 1744981) (lf 1071953475719790634) (lf 1744981) (lf 1744981)) (lf 3211535) (lf 7895963154052764991516)) (node (node (lf 128104447385737) (lf 8781397851398063046664) (lf 128104447385737) (lf 128104447385737)) (lf 1117015867454554264) (lf 3482023) (lf 9150638995239772962856)) (node (node (lf 4228309031) (lf 972865486348091404) (lf 4228309031) (lf 4228309031)) (lf 1908841) (lf 11543314476) (lf 954862082686779444))) (node (node (node (lf 30238650343447) (lf 8855473083357955145782) (lf 30238650343447) (lf 30238650343447)) (node (lf 57729259986953) (lf 999903577189629978) (lf 57729259986953) (lf 57729259986953)) (lf 1666396739890462770) (lf 136354877866086)) (node (node (lf 6509830169) (lf 999873890375270408) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215151126) (lf 7674737344151785357360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326247) (lf 8633850937998068514856)) (node (node (lf 10994736874783114616866) (lf 7305766411889671651336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 123160269373654) (lf 3441023) (lf 8043600165833586163756)) (node (node (lf 450585) (lf 7010438369321756573716) (lf 450585) (lf 450585)) (lf 66528037642281) (lf 123157382692916) (lf 9150539922645040398388)))) (node (node (node (node (lf 581639) (lf 7896044233139708969014) (lf 581639) (lf 581639)) (node (lf 4228341807) (lf 8781370836397368541204) (lf 4228341807) (lf 4228341807)) (lf 15973834978) (lf 125356808634426)) (node (node (lf 2214797321) (lf 1117018059967332424) (lf 2214797321) (lf 2214797321)) (node (lf 42336231399437) (lf 7969885240535582031904) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 6863008534118911098904)) (node (node (lf 125356406571173) (lf 747672307484540936) (lf 125356406571173) (lf 125356406571173)) (node (lf 48934106603545) (lf 8781650082664010203198) (lf 48934106603545) (lf 48934106603545)) (lf 3490121) (lf 8264961092519480180776)) (node (node (lf 7449468971) (lf 8191327221019652587528) (lf 7449468971) (lf 7449468971)) (lf 13134550210374361710628) (lf 98966515908636) (lf 8855392013067104190508))) (node (node (node (lf 9887797121271134814221) (lf 8412634131997808754742) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1613893) (lf 7010555464011580047382) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 128656551526476)) (node (node (lf 972865490711117960) (lf 8855464092651374805076) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15034097868) (lf 7969849215037097885734) (lf 15034097868) (lf 15034097868)) (lf 3293443) (lf 8855392002071987912728)) (node (node (lf 3288670245) (lf 738665108498317320) (lf 3288670245) (lf 3288670245)) (node (lf 123709622509781) (lf 1071978764487606346) (lf 123709622509781) (lf 123709622509781)) (lf 3490139) (lf 8265096200508301541416)) (node (node (lf 12550840499) (lf 91262015455244) (lf 12550840499) (lf 12550840499)) (lf 128108608643271) (lf 11274879016) (lf 7822239241346715402292))) (node (node (node (lf 46732801187861) (lf 8634058111277509328950) (lf 46732801187861) (lf 46732801187861)) (node (lf 1884359) (lf 999887084514967578) (lf 1884359) (lf 1884359)) (lf 132507192074417) (lf 136354072559706)) (node (node (lf 10738704532) (lf 9150666050922397696102) (lf 10738704532) (lf 10738704532)) (node (lf 119311307415701) (lf 1071961172301299754) (lf 119311307415701) (lf 119311307415701)) (lf 3162391) (lf 9150395794262824747036)) (node (node (lf 8560081976655523119240) (lf 74771757088776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1558297154224275482) (lf 3375481) (lf 7527082324569524437036)) (node (node (lf 7986405399) (lf 104457765732364) (lf 7986405399) (lf 7986405399)) (lf 66528037642343) (lf 125355869110316) (lf 1080962874132201524))) (node (node (node (lf 118209782161559) (lf 9150666024534118629430) (lf 118209782161559) (lf 118209782161559)) (node (lf 48933166948361) (lf 130849266286618) (lf 48933166948361) (lf 48933166948361)) (lf 1859795) (lf 6715317487938654404632)) (node (node (lf 15033704604) (lf 5903624711100845686792) (lf 15033704604) (lf 15033704604)) (node (lf 122610110881991) (lf 1071953475720003632) (lf 122610110881991) (lf 122610110881991)) (lf 3178809) (lf 6862999535715749363752)) (node (node (lf 26941055131685) (lf 8781505937789120135176) (lf 26941055131685) (lf 26941055131685)) (lf 1843297) (lf 16643981319) (lf 8633895976193365557292)) (node (node (lf 991285) (lf 81366679240724) (lf 991285) (lf 991285)) (lf 128108608659625) (lf 131953475846196) (lf 8486466143189543338036))))) (node (node (node (node (node (lf 286725) (lf 8412724202890844700724) (lf 286725) (lf 286725)) (node (lf 11511308763640348606488) (lf 972858889278275604) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 136904835899561) (lf 116560447045686)) (node (node (lf 1253401) (lf 9150639005135377612858) (lf 1253401) (lf 1253401)) (node (lf 57730333745161) (lf 7969741125347505913888) (lf 57730333745161) (lf 57730333745161)) (lf 991351) (lf 7895963151853741735960)) (node (node (lf 1351717) (lf 5903633718300100444168) (lf 1351717) (lf 1351717)) (node (lf 118211661586583) (lf 891817184790626366) (lf 118211661586583) (lf 118211661586583)) (lf 3350935) (lf 8043591156435308150824)) (node (node (lf 11812577444) (lf 8560172030501967134728) (lf 11812577444) (lf 11812577444)) (lf 123710025179297) (lf 100065759117336) (lf 1026915279751938092))) (node (node (node (lf 11275534473) (lf 954863182198407222) (lf 11275534473) (lf 11275534473)) (node (lf 4228341815) (lf 8191327227616722354196) (lf 4228341815) (lf 4228341815)) (lf 876621) (lf 13690830920)) (node (node (lf 119307280507029) (lf 8634103159368411021388) (lf 119307280507029) (lf 119307280507029)) (node (lf 7449747535) (lf 6494001601647080685604) (lf 7449747535) (lf 7449747535)) (lf 16712016089) (lf 8412535036313332006936)) (node (node (lf 12215189671) (lf 74771756957704) (lf 12215189671) (lf 12215189671)) (node (lf 66526426882073) (lf 7969930296323065118788) (lf 66526426882073) (lf 66526426882073)) (lf 3293515) (lf 9150404808059149271080)) (node (node (lf 7583703085) (lf 747678904554258444) (lf 7583703085) (lf 7583703085)) (lf 127558718603428) (lf 119857237147676) (lf 8634085127377715462188))) (node (node (node (lf 3288473609) (lf 8412670160794827784246) (lf 3288473609) (lf 3288473609)) (node (lf 125908377247941) (lf 7305793441184017317910) (lf 125908377247941) (lf 125908377247941)) (lf 131957436268774) (lf 131955623329876)) (node (node (lf 10404369013426501148690) (lf 8486529212276024311894) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5839167571) (lf 8781541983078813581350) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 8265123213309972791320)) (node (node (lf 7046766601) (lf 7010510420318724866056) (lf 7046766601) (lf 7046766601)) (node (lf 123709622493337) (lf 8560289168072744091736) (lf 123709622493337) (lf 123709622493337)) (lf 3514795) (lf 9150548923247225389096)) (node (node (lf 12148162724) (lf 118753161592844) (lf 12148162724) (lf 12148162724)) (lf 131407143297191) (lf 125355600674856) (lf 8486322028001467220020))) (node (node (node (lf 98966516727957) (lf 8634085132875273601078) (lf 98966516727957) (lf 98966516727957)) (node (lf 57729259987013) (lf 104457765732378) (lf 57729259987013) (lf 57729259987013)) (lf 16175145137) (lf 136354475212896)) (node (node (lf 4228112407) (lf 720650709317550088) (lf 4228112407) (lf 4228112407)) (node (lf 1761367) (lf 7305766433879904206896) (lf 1761367) (lf 1761367)) (lf 3277083) (lf 9150638988642703196188)) (node (node (lf 58827026571307) (lf 7305703361494888349704) (lf 58827026571307) (lf 58827026571307)) (lf 14899962066) (lf 3506553) (lf 8855247897879028072492)) (node (node (lf 1107989974220161190) (lf 972881979022753804) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 66528037642341) (lf 100067638165556) (lf 8855355988668131672116)))) (node (node (node (node (lf 548899) (lf 8855464075059188760628) (lf 548899) (lf 548899)) (node (lf 1414164371814629402) (lf 6493974571253223391252) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1117024664621465768) (lf 126456051843126)) (node (node (lf 18143619768329) (lf 1117009263874179144) (lf 18143619768329) (lf 18143619768329)) (node (lf 58829979623499) (lf 7305766425083811184672) (lf 58829979623499) (lf 58829979623499)) (lf 974935) (lf 6715389545532692463640)) (node (node (lf 99517413531813) (lf 7305586267904576503816) (lf 99517413531813) (lf 99517413531813)) (node (lf 9076770979996205891734) (lf 8560181067388035842110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211591) (lf 9150395800859894513704)) (node (node (lf 11812577444) (lf 8191246156226359771144) (lf 11812577444) (lf 11812577444)) (lf 6913040483) (lf 119856968712216) (lf 8633995055385167888428))) (node (node (node (lf 42333143965709) (lf 1026920777310076982) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564854) (lf 999881586956779542) (lf 1564854) (lf 1564854)) (lf 925741) (lf 15301640264)) (node (node (lf 88520954912905) (lf 8265105231896812109908) (lf 88520954912905) (lf 88520954912905)) (node (lf 6375989319) (lf 891803990382428198) (lf 6375989319) (lf 6375989319)) (lf 210014640652350) (lf 9150404799263056248856)) (node (node (lf 1384489) (lf 7010483398720960593928) (lf 1384489) (lf 1384489)) (node (lf 66526426865737) (lf 7969930297422576746566) (lf 66526426865737) (lf 66526426865737)) (lf 3424597) (lf 954855485617012776)) (node (node (lf 131953275011240) (lf 891794094777597964) (lf 131953275011240) (lf 131953275011240)) (lf 1892455) (lf 128653330300956) (lf 8855464070661142249516))) (node (node (node (lf 1812111379) (lf 8265105215404137693238) (lf 1812111379) (lf 1812111379)) (node (lf 125358554316997) (lf 8191327228716233981974) (lf 125358554316997) (lf 125358554316997)) (lf 1974385) (lf 131955757547606)) (node (node (lf 15944730714125) (lf 8634103170363527299168) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698586323) (lf 8781623047872106397734) (lf 14698586323) (lf 14698586323)) (lf 3260685) (lf 9150666008041444212760)) (node (node (lf 97318121824393) (lf 7969741112153366380552) (lf 97318121824393) (lf 97318121824393)) (lf 1008925627905638552) (lf 3285391) (lf 8634085125178692206632)) (node (node (lf 1499191) (lf 855771894291628044) (lf 1499191) (lf 1499191)) (lf 9076843046387410583718) (lf 136350717116456) (lf 8264979113515059462196))) (node (node (node (lf 954862087519273109) (lf 8634103147273783115830) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 44535120453641) (lf 891817184522125338) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 136354743648356)) (node (node (lf 2214830105) (lf 855758700151930888) (lf 2214830105) (lf 2214830105)) (node (lf 52232641372183) (lf 8560145030894435418160) (lf 52232641372183) (lf 52232641372183)) (lf 3227943) (lf 7822194198753371848744)) (node (node (lf 58827831894059) (lf 8191147077034557440008) (lf 58827831894059) (lf 58827831894059)) (lf 6510338135) (lf 3359103) (lf 7527091331768779194412)) (node (node (lf 450613) (lf 1044953867785797644) (lf 450613) (lf 450613)) (lf 66527500738601) (lf 116560312827956) (lf 8412670159695316156468)))) (node (node (node (node (lf 73735) (lf 9150666023434607001652) (lf 73735) (lf 73735)) (node (lf 12752216242) (lf 7674566191972782178324) (lf 12752216242) (lf 12752216242)) (lf 61030076801067) (lf 12482838586)) (node (node (lf 18143619751945) (lf 1053965465221333064) (lf 18143619751945) (lf 18143619751945)) (node (lf 12175328519692063694914) (lf 7305793446681575456800) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130775) (lf 7896017195049270280216)) (node (node (lf 98967590600869) (lf 8191029983444245594120) (lf 98967590600869) (lf 98967590600869)) (node (lf 53332287348821) (lf 8191327250706466537534) (lf 53332287348821) (lf 53332287348821)) (lf 3342663) (lf 7822239234749645635624)) (node (node (lf 7449485359) (lf 999873890375778312) (lf 7449485359) (lf 7449485359)) (lf 15772475619) (lf 136349643374616) (lf 8412670155297269645356))) (node (node (node (lf 9887652997286160605188) (lf 7822338321638029361206) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 401441) (lf 7010510428015306260502) (lf 401441) (lf 401441)) (lf 1957999) (lf 16643981384)) (node (node (lf 720660063086346376) (lf 8634085149367948017748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62128917192777) (lf 8191147093527231856678) (lf 62128917192777) (lf 62128917192777)) (lf 1974497) (lf 1116976278525247512)) (node (node (lf 2751782921) (lf 7969714090555602108424) (lf 2751782921) (lf 2751782921)) (node (lf 53332287234073) (lf 8560262136579375169606) (lf 53332287234073) (lf 53332287234073)) (lf 3490135) (lf 1116985074618269736)) (node (node (lf 3959857203) (lf 1071938082556772364) (lf 3959857203) (lf 3959857203)) (lf 61029808136231) (lf 98967321215016) (lf 9150666019036560490540))) (node (node (node (lf 46731190542357) (lf 8855401025763917086774) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217785703672605851654) (lf 891800691847462938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454063665) (lf 126458467762266)) (node (node (lf 10738704532) (lf 8855491123045232099428) (lf 10738704532) (lf 10738704532)) (node (lf 1531272257522516036) (lf 891817184522125354) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303) (lf 8633832917002489233436)) (node (node (lf 128104984289417) (lf 792708304429465608) (lf 128104984289417) (lf 128104984289417)) (lf 1794139) (lf 3359091) (lf 9150666016837537234984)) (node (node (lf 4228309015) (lf 999887084514967564) (lf 4228309015) (lf 4228309015)) (lf 62129454243941) (lf 112161729380396) (lf 963869282075738164))) (node (node (node (lf 84022336846697872777953286) (lf 9150620988537844842550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933703852101) (lf 1071961172301299738) (lf 48933703852101) (lf 48933703852101)) (lf 2023651) (lf 131957099724906)) (node (node (lf 123705863938201) (lf 1071931485486940168) (lf 123705863938201) (lf 123705863938201)) (node (lf 103367511405016791359471638) (lf 7969885249331675054128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162411) (lf 8855211866882985787432)) (node (node (lf 10994736881380318609451) (lf 855758700957646856) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15034212570) (lf 3506559) (lf 8264961094718503436332)) (node (node (lf 991287) (lf 7674521155976508391444) (lf 991287) (lf 991287)) (lf 66527500509225) (lf 125356405981236) (lf 8043744285419708792884)))) (node (node (node (node (lf 1122313) (lf 8264979114614571089974) (lf 1122313) (lf 1122313)) (node (lf 4228341791) (lf 6493992585651732906004) (lf 4228341791) (lf 4228341791)) (lf 1949931) (lf 126456320278586)) (node (node (lf 5972959257) (lf 1080990361923141704) (lf 5972959257) (lf 5972959257)) (node (lf 13960323268) (lf 8560181050895361425440) (lf 13960323268) (lf 13960323268)) (lf 16577650871) (lf 819738699897421848)) (node (node (lf 88858040197222780681601030) (lf 74769609474056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53332287348809) (lf 8781695118660283990078) (lf 53332287348809) (lf 53332287348809)) (lf 3162443) (lf 8412535045109425029160)) (node (node (lf 4228243495) (lf 8560262102494514708488) (lf 4228243495) (lf 4228243495)) (lf 128108474425541) (lf 100066027552796) (lf 9150539918246993887276))) (node (node (node (lf 9961593105864873607174) (lf 8855355989767643299894) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 46734412161093) (lf 8781442895090918227990) (lf 46734412161093) (lf 46734412161093)) (lf 7449960551) (lf 131955086458956)) (node (node (lf 50031738724379) (lf 9150639019429028773972) (lf 50031738724379) (lf 50031738724379)) (node (lf 16107839692) (lf 8191210143922015158310) (lf 16107839692) (lf 16107839692)) (lf 3318163) (lf 9150539907251877609496)) (node (node (lf 2751766537) (lf 6493992579054663139336) (lf 2751766537) (lf 2751766537)) (node (lf 136903762043093) (lf 8191327260602071187536) (lf 136903762043093) (lf 136903762043093)) (lf 3318163) (lf 8412670153098246389800)) (node (node (lf 12550856883) (lf 2818785292) (lf 12550856883) (lf 12550856883)) (lf 128108608643239) (lf 112161460944936) (lf 7896026217641687826484))) (node (node (node (lf 99516339658901) (lf 8855419040162426601526) (lf 99516339658901) (lf 99516339658901)) (node (lf 15436792007) (lf 855775192826560538) (lf 15436792007) (lf 15436792007)) (lf 16175194321) (lf 125359358771296)) (node (node (lf 2214846487) (lf 9150666053121420951658) (lf 2214846487) (lf 2214846487)) (node (lf 118761551708356) (lf 1071965570347876394) (lf 118761551708356) (lf 118761551708356)) (lf 3227927) (lf 819740898920677404)) (node (node (lf 1044928033423917192) (lf 999873890375516168) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14899962066) (lf 3408249) (lf 7822230229749414133804)) (node (node (lf 34638307581975) (lf 4966400012) (lf 34638307581975) (lf 34638307581975)) (lf 62129454243913) (lf 126455380754476) (lf 1116991671688036404))) (node (node (node (lf 12215058583) (lf 1026922976333332538) (lf 12215058583) (lf 12215058583)) (node (lf 57729259970569) (lf 999917870841004058) (lf 57729259970569) (lf 57729259970569)) (lf 1859763) (lf 6346436649659320827928)) (node (node (lf 15033704600) (lf 6493920521460625080328) (lf 15033704600) (lf 15033704600)) (node (lf 122610110881943) (lf 8191327243009885143088) (lf 122610110881943) (lf 122610110881943)) (lf 3359035) (lf 810740296735686696)) (node (node (lf 26941055131661) (lf 7305793433487435923464) (lf 26941055131661) (lf 26941055131661)) (lf 53332690018337) (lf 85772107743256) (lf 8855256905078282829868)) (node (node (lf 335897) (lf 855765297221812244) (lf 335897) (lf 335897)) (lf 132506789404841) (lf 136351522422836) (lf 8855401024664405458996))))) (node (node (node (node (node (lf 548869) (lf 8855446060660679245876) (lf 548869) (lf 548869)) (node (lf 1531963) (lf 1071938082556821524) (lf 1531963) (lf 1531963)) (lf 136905372803241) (lf 119858981978166)) (node (node (lf 18143619768341) (lf 963886874261880904) (lf 18143619768341) (lf 18143619768341)) (node (lf 99135754527527676485877828) (lf 7305703374689027883040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8121147495) (lf 8412471985918548705304)) (node (node (lf 55528894308389) (lf 675614713715015688) (lf 55528894308389) (lf 55528894308389)) (node (lf 9076798002144061571270) (lf 7674737351848366751806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408193) (lf 8264952085320225423400)) (node (node (lf 11812577444) (lf 891787497976676360) (lf 11812577444) (lf 11812577444)) (lf 15101321425) (lf 102264782405656) (lf 1053936877918814252))) (node (node (node (lf 1245321) (lf 963870381587365942) (lf 1245321) (lf 1245321)) (node (lf 12819316918) (lf 8560262109091584475156) (lf 12819316918) (lf 12819316918)) (lf 876589) (lf 14227767368)) (node (node (lf 88520954929289) (lf 8855464088253328293964) (lf 88520954929289) (lf 88520954929289)) (node (lf 5302214727) (lf 855774093314965540) (lf 5302214727) (lf 5302214727)) (lf 136905708339416) (lf 8486322012608304431128)) (node (node (lf 15436415143) (lf 972852292208508936) (lf 15436415143) (lf 15436415143)) (node (lf 53332287332425) (lf 8191291225207982391364) (lf 53332287332425) (lf 53332287332425)) (lf 3342667) (lf 7896044225443127574568)) (node (node (lf 7583703081) (lf 81366679191564) (lf 7583703081) (lf 7583703081)) (lf 1044961022799544484) (lf 123155772080156) (lf 8855446056262632734764))) (node (node (node (lf 5435957257) (lf 8634031089679745056822) (lf 5435957257) (lf 5435957257)) (node (lf 14228750533) (lf 7674728322658879438870) (lf 14228750533) (lf 14228750533)) (lf 16108085482) (lf 136353669906516)) (node (node (lf 1286173) (lf 8634103164865969160278) (lf 1286173) (lf 1286173)) (node (lf 6107603027) (lf 1071947978161864742) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 9150593950447406153752)) (node (node (lf 97318121824421) (lf 7231871349203642138632) (lf 97318121824421) (lf 97318121824421)) (node (lf 136903762026649) (lf 8781695132953935151192) (lf 136903762026649) (lf 136903762026649)) (lf 3391845) (lf 8412697174696010661928)) (node (node (lf 12148162708) (lf 130849265893388) (lf 12148162708) (lf 12148162708)) (lf 9076870068535266394310) (lf 126455112319016) (lf 8633895980591412068404))) (node (node (node (lf 116558702772373) (lf 8855446061760190873654) (lf 116558702772373) (lf 116558702772373)) (node (lf 40136939708425) (lf 130849266024474) (lf 40136939708425) (lf 40136939708425)) (lf 132506789224625) (lf 126459138850916)) (node (node (lf 6375596055) (lf 738665108095467528) (lf 6375596055) (lf 6375596055)) (node (lf 52232775721031) (lf 855780691190202416) (lf 52232775721031) (lf 52232775721031)) (lf 3293467) (lf 6641602578033813061672)) (node (node (lf 32438613270563) (lf 792708306174345224) (lf 32438613270563) (lf 32438613270563)) (lf 1826911) (lf 3187075) (lf 9150395803058917769260)) (node (node (lf 1107989974220161174) (lf 1044939574134423564) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 62129454227529) (lf 102266661453876) (lf 9150503893848021368884)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855473082258443518004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12752216242) (lf 7010483405318030360596) (lf 12752216242) (lf 12752216242)) (lf 1117024664621449384) (lf 128655075131446)) (node (node (lf 2214797335) (lf 1008923970718318664) (lf 2214797335) (lf 2214797335)) (node (lf 12175256455500821782594) (lf 7969849211738563002400) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 974903) (lf 774702703623634968)) (node (node (lf 125905692598437) (lf 675614715862499336) (lf 125905692598437) (lf 125905692598437)) (node (lf 9076798002144061472918) (lf 8781541996272953114686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227975) (lf 6863008542915004121128)) (node (node (lf 3288719403) (lf 8560181037701221892104) (lf 3288719403) (lf 3288719403)) (lf 7181492323) (lf 123155503644696) (lf 8855355984270085161004))) (node (node (node (lf 42334217707533) (lf 1053942375476953142) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819316918) (lf 7010483406417541988374) (lf 12819316918) (lf 12819316918)) (lf 827469) (lf 15435874376)) (node (node (lf 119307817394325) (lf 8634040113371674230868) (lf 119307817394325) (lf 119307817394325)) (node (lf 1712209) (lf 1071947978161602598) (lf 1712209) (lf 1712209)) (lf 210014640521278) (lf 954846689523990552)) (node (node (lf 2751782949) (lf 7231844327605877866504) (lf 2751782949) (lf 2751782949)) (node (lf 48933972287513) (lf 8191291226307494019142) (lf 48933972287513) (lf 48933972287513)) (lf 3490133) (lf 963862685005971496)) (node (node (lf 16107577516) (lf 81368826675212) (lf 16107577516) (lf 16107577516)) (lf 61029942616135) (lf 131951865233436) (lf 9150611975841031946284))) (node (node (node (lf 1812127763) (lf 8412679167994082541622) (lf 1812127763) (lf 1812127763)) (node (lf 125358554316997) (lf 747685501624123418) (lf 125358554316997) (lf 125358554316997)) (lf 7584211049) (lf 136353804124246)) (node (node (lf 18143888187405) (lf 8855464099248444571744) (lf 18143888187405) (lf 18143888187405)) (node (lf 14698602707) (lf 855780690384781354) (lf 14698602707) (lf 14698602707)) (lf 3293453) (lf 6715371533333206204444)) (node (node (lf 97318121808009) (lf 8191102041038283653128) (lf 97318121808009) (lf 97318121808009)) (lf 1117012018962530456) (lf 3309935) (lf 9150593959243499175976)) (node (node (lf 3691405351) (lf 891800691847462924) (lf 3691405351) (lf 3691405351)) (lf 9076870068535266164902) (lf 98967589650476) (lf 9150422829054728552500))) (node (node (node (lf 1237015) (lf 8855464076158700388406) (lf 1237015) (lf 1237015)) (node (lf 57730333745223) (lf 104458571202586) (lf 57730333745223) (lf 57730333745223)) (lf 811091) (lf 128658296356966)) (node (node (lf 53328528777241) (lf 74771756843016) (lf 53328528777241) (lf 53328528777241)) (node (lf 65426780905495) (lf 7305793455477668479024) (lf 65426780905495) (lf 65426780905495)) (lf 3260711) (lf 8043555127638289121320)) (node (node (lf 58827831861283) (lf 8560081958509419560968) (lf 58827831861283) (lf 58827831861283)) (lf 6376087639) (lf 3383707) (lf 7822239236948668891180)) (node (node (lf 8120623157) (lf 675621309711040532) (lf 8120623157) (lf 8120623157)) (lf 57731139051561) (lf 117659824472116) (lf 8486457135990288580660)))) (node (node (node (node (lf 188423) (lf 837769591081353270) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 119859250413626)) (node (node (lf 2214797333) (lf 1117015860944044104) (lf 2214797333) (lf 2214797333)) (node (lf 1679437) (lf 7674728328156437577760) (lf 1679437) (lf 1679437)) (lf 16712130743) (lf 8855247886883911794712)) (node (node (lf 125355869667493) (lf 720650709317664776) (lf 125355869667493) (lf 125355869667493)) (node (lf 48934106603593) (lf 8560262132181328658494) (lf 48934106603593) (lf 48934106603593)) (lf 3408201) (lf 7896026211044618059816)) (node (node (lf 3154468903) (lf 7969930263337716285448) (lf 3154468903) (lf 3154468903)) (lf 128658297356515) (lf 92369446043676) (lf 8486457131592242069548))) (node (node (node (lf 9887797112474236461060) (lf 7896125297933001785398) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 175926021586976) (lf 7969741119849947774998) (lf 175926021586976) (lf 175926021586976)) (lf 62129856929895) (lf 125358016593996)) (node (node (lf 972861642219094152) (lf 9150593983432754987092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 132506252353741) (lf 8560081975002093977638) (lf 132506252353741) (lf 132506252353741)) (lf 16644964576) (lf 7896161310237346398232)) (node (node (lf 7046766631) (lf 8191075019440519381000) (lf 7046766631) (lf 7046766631)) (node (lf 66526963769369) (lf 972891874627551306) (lf 66526963769369) (lf 66526963769369)) (lf 3359067) (lf 9150503887250951602216)) (node (node (lf 3959873587) (lf 82465117093900) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798918) (lf 100066832859176) (lf 819754093060210740))) (node (node (node (lf 46732801155093) (lf 9150548930943806783542) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768159698950) (lf 87965896540186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577312605488242360368) (lf 128657491050586)) (node (node (lf 1310877) (lf 9150639028225121796196) (lf 1310877) (lf 1310877)) (node (lf 1531272257522515988) (lf 104458571202602) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687) (lf 9150341751067296202780)) (node (node (lf 792726454291169416) (lf 855758700152176648) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232909840411) (lf 3506547) (lf 6715425585324827770924)) (node (node (lf 3691307031) (lf 891803990382395404) (lf 3691307031) (lf 3691307031)) (lf 66527500755045) (lf 119858310889516) (lf 1008905279020531764))) (node (node (node (lf 84023517438318590189256710) (lf 8855491097756464660534) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57729796874309) (lf 1071965570347876378) (lf 57729796874309) (lf 57729796874309)) (lf 2023635) (lf 136355146301546)) (node (node (lf 10805805208) (lf 5534689829625983565832) (lf 10805805208) (lf 10805805208)) (node (lf 119311441748167) (lf 8560181059691454447664) (lf 119311441748167) (lf 119311441748167)) (lf 3195179) (lf 9150359772062875484200)) (node (node (lf 10994736881380318601250) (lf 7674701293364533772296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15034212566) (lf 3539327) (lf 8412535047308448284716)) (node (node (lf 434217) (lf 720657306387431444) (lf 434217) (lf 434217)) (lf 132506789404901) (lf 126455917625396) (lf 8265105214304626065460)))) (node (node (node (node (lf 40134926082057) (lf 8412553067204515938358) (lf 40134926082057) (lf 40134926082057)) (node (lf 516155) (lf 7010510426915794632724) (lf 516155) (lf 516155)) (lf 1925346) (lf 128655343566906)) (node (node (lf 5972893705) (lf 1117024657037197384) (lf 5972893705) (lf 5972893705)) (node (lf 1704141) (lf 936836688792600608) (lf 1704141) (lf 1704141)) (lf 2039929) (lf 7822239225953552613400)) (node (node (lf 88859811120685952419553286) (lf 855758700152045576) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 66526963769431) (lf 7674737355146901635140) (lf 66526963769431) (lf 66526963769431)) (lf 3195211) (lf 8486322021404397453352)) (node (node (lf 7449600047) (lf 8781623031379431981064) (lf 7449600047) (lf 7449600047)) (lf 125909316706469) (lf 102265050841116) (lf 8412679162496524402732))) (node (node (node (lf 1140957193) (lf 9150503894947532996662) (lf 1140957193) (lf 1140957193)) (node (lf 55530505183301) (lf 7969849206241004863510) (lf 55530505183301) (lf 55530505183301)) (lf 110620845065368920025317422) (lf 136353133035596)) (node (node (lf 50031738740763) (lf 8634085150467459645526) (lf 50031738740763) (lf 50031738740763)) (node (lf 131956429430988) (lf 891803990651093030) (lf 131956429430988) (lf 131956429430988)) (lf 3178761) (lf 8043744270026546003992)) (node (node (lf 3288670217) (lf 7010501413119470108680) (lf 3288670217) (lf 3288670217)) (node (lf 119311441764505) (lf 8560262142076933308496) (lf 119311441764505) (lf 119311441764505)) (lf 3408225) (lf 9150539916047970631720)) (node (node (lf 102266796671155) (lf 104457765601292) (lf 102266796671155) (lf 102266796671155)) (lf 131407277777095) (lf 117659019165736) (lf 8043600170231632674868))) (node (node (node (lf 117108525703317) (lf 9150566945342316298294) (lf 117108525703317) (lf 117108525703317)) (node (lf 15436792007) (lf 891803990382395418) (lf 15436792007) (lf 15436792007)) (lf 16175194289) (lf 126458870415456)) (node (node (lf 2080595991) (lf 666607512983797768) (lf 2080595991) (lf 2080595991)) (node (lf 118761551708308) (lf 1071971067906097194) (lf 118761551708308) (lf 118761551708308)) (lf 3277079) (lf 7822239228152575868956)) (node (node (lf 1044931881915957384) (lf 1071931485487185928) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14899962066) (lf 3424633) (lf 7896017206044386557996)) (node (node (lf 105015642841255) (lf 118753161723916) (lf 105015642841255) (lf 105015642841255)) (lf 62129454243881) (lf 128654404042796) (lf 7822338320538517733428))) (node (node (node (lf 14362542231) (lf 8412679170193105797178) (lf 14362542231) (lf 14362542231)) (node (lf 57730333810761) (lf 1044953867785797658) (lf 57730333810761) (lf 57730333810761)) (lf 1728691) (lf 6641584554839210524696)) (node (node (lf 123156108116120) (lf 7010429355525432049672) (lf 123156108116120) (lf 123156108116120)) (node (lf 119311441649815) (lf 8560262124484747264048) (lf 119311441649815) (lf 119311441649815)) (lf 3391803) (lf 7527082322370501181480)) (node (node (lf 24741897609229) (lf 7674728314962298044424) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457315920) (lf 92369177608216) (lf 9150404810258172526636)) (node (node (lf 991273) (lf 891794094777647124) (lf 991273) (lf 991273)) (lf 136904835915945) (lf 102266795671606) (lf 8412697181293080428596))))) (node (node (node (node (node (lf 548871) (lf 9150593965840568942644) (lf 548871) (lf 548871)) (node (lf 34638576050203) (lf 6125039689778361270292) (lf 34638576050203) (lf 34638576050203)) (lf 1117024664621465828) (lf 123157516910646)) (node (node (lf 13745439023113) (lf 1008922871206674504) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135754527527676485861384) (lf 7969786161343779700768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147479) (lf 8633832914803465977880)) (node (node (lf 55528894341157) (lf 7010438362724686807048) (lf 55528894341157) (lf 55528894341157)) (node (lf 8191327264458147414166) (lf 7969885257028256448574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567) (lf 8486313014205142695976)) (node (node (lf 1441965) (lf 7674737322161552801800) (lf 1441965) (lf 1441965)) (lf 15101206689) (lf 10201137176) (lf 1116987273641525292))) (node (node (node (lf 1376393) (lf 981884780365283382) (lf 1376393) (lf 1376393)) (node (lf 12819316918) (lf 720658405899059222) (lf 12819316918) (lf 12819316918)) (lf 925797) (lf 14630469704)) (node (node (lf 119307817394327) (lf 9150611993433217990732) (lf 119307817394327) (lf 119307817394327)) (node (lf 6375989323) (lf 7969849213937586257956) (lf 6375989323) (lf 6375989323)) (lf 7449862207) (lf 8633895965198249279512)) (node (node (lf 126456052383911) (lf 999873890375385096) (lf 126456052383911) (lf 126456052383911)) (node (lf 66526963769429) (lf 8560226106682844512324) (lf 66526963769429) (lf 66526963769429)) (lf 3375445) (lf 8264979106917989695528)) (node (node (lf 132503030833321) (lf 792714901499052044) (lf 132503030833321) (lf 132503030833321)) (lf 125909249589412) (lf 125354795368476) (lf 9150593961442522431532))) (node (node (node (lf 5436219409) (lf 8855392018564662329398) (lf 5436219409) (lf 5436219409)) (node (lf 15302492357) (lf 7674737329858134196246) (lf 15302492357) (lf 15302492357)) (lf 16108085478) (lf 125358687682646)) (node (node (lf 18143888236565) (lf 8634112172065223917654) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107619411) (lf 7969930279830390702118) (lf 6107619411) (lf 6107619411)) (lf 3195149) (lf 8855464059666025971736)) (node (node (lf 92919941079177) (lf 7305658325498614562824) (lf 92919941079177) (lf 92919941079177)) (lf 136904298930329) (lf 3424615) (lf 9150566937645734903848)) (node (node (lf 99517749035156) (lf 747685501624123404) (lf 99517749035156) (lf 99517749035156)) (lf 9076870068535266394278) (lf 128654135607336) (lf 8855256909476329340980))) (node (node (node (lf 116560313385109) (lf 9150593966940080570422) (lf 116560313385109) (lf 116560313385109)) (node (lf 48933703852103) (lf 855780690384781338) (lf 48933703852103) (lf 48933703852103)) (lf 16174948529) (lf 128658162139236)) (node (node (lf 6375858207) (lf 74769609359368) (lf 6375858207) (lf 6375858207)) (node (lf 52232775720983) (lf 7969849220534656024624) (lf 52232775720983) (lf 52232775720983)) (lf 3391773) (lf 6715389554328785485864)) (node (node (lf 58826892337187) (lf 7674638242969750470664) (lf 58826892337187) (lf 58826892337187)) (lf 53332690034775) (lf 3219847) (lf 6863008545114027376684)) (node (node (lf 1107986125593821334) (lf 114354578604044) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 62129454227497) (lf 12080185396) (lf 7896161325630509187124)))) (node (node (node (node (lf 872488965) (lf 9150620987438333214772) (lf 872488965) (lf 872488965)) (node (lf 1556667) (lf 7305631310497920057364) (lf 1556667) (lf 1556667)) (lf 1925227) (lf 131953610063926)) (node (node (lf 1677910025) (lf 1053959967663112264) (lf 1677910025) (lf 1677910025)) (node (lf 12175328513094859710530) (lf 8191210140623480274976) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 7986798679) (lf 7822194189957278826520)) (node (node (lf 125906229469349) (lf 7674521149379438624776) (lf 125906229469349) (lf 125906229469349)) (node (lf 9076798001593970114710) (lf 1044939574134521918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260743) (lf 819747495990444072)) (node (node (lf 3288719399) (lf 8781541966586139164680) (lf 3288719399) (lf 3288719399)) (lf 15504023779) (lf 125354526933016) (lf 9150503889449974857772))) (node (node (node (lf 42333143932933) (lf 1080963973643829302) (lf 42333143932933) (lf 42333143932933)) (node (lf 516145) (lf 7969714098252183502870) (lf 516145) (lf 516145)) (lf 827437) (lf 15704342600)) (node (node (lf 119307280490633) (lf 8855401042256591503444) (lf 119307280490633) (lf 119307280490633)) (node (lf 53331750395977) (lf 7305703377987562766374) (lf 53331750395977) (lf 53331750395977)) (lf 2040049) (lf 963853888912949272)) (node (node (lf 3288670247) (lf 7305631303900850290696) (lf 3288670247) (lf 3288670247)) (node (lf 66526426865689) (lf 8560226107782356140102) (lf 66526426865689) (lf 66526426865689)) (lf 3359063) (lf 1026913080728682536)) (node (node (lf 16107577512) (lf 936830091722391564) (lf 16107577512) (lf 16107577512)) (lf 61029942616103) (lf 136349911810076) (lf 8855491092258906521644))) (node (node (node (lf 1220629) (lf 8486466144289054965814) (lf 1220629) (lf 1220629)) (node (lf 47833655337027) (lf 87963749056538) (lf 47833655337027) (lf 47833655337027)) (lf 62129856913457) (lf 123159932829786)) (node (node (lf 1279039888305586188) (lf 8855491120846208843872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 119861130461395) (lf 96761989693482) (lf 119861130461395) (lf 119861130461395)) (lf 3162383) (lf 7822176177757792567324)) (node (node (lf 128104984289445) (lf 8560036922513145774088) (lf 128104984289445) (lf 128104984289445)) (lf 1117015867454570648) (lf 3375473) (lf 8855491090059883266088)) (node (node (lf 3691405335) (lf 87965896540172) (lf 3691405335) (lf 3691405335)) (lf 9076870067985174806694) (lf 100067101294636) (lf 918833285130944564))) (node (node (node (lf 30238247673875) (lf 8634112154473037873206) (lf 30238247673875) (lf 30238247673875)) (node (lf 48933166964745) (lf 972881979022753818) (lf 48933166964745) (lf 48933166964745)) (lf 679987) (lf 131956831289446)) (node (node (lf 6509830173) (lf 972852292208394248) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215151174) (lf 7674728336952530599984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309863) (lf 8264916056523206393896)) (node (node (lf 10994520702001000833058) (lf 7231979435594699227144) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 123710025195735) (lf 3408255) (lf 7896026213243641315372)) (node (node (lf 450601) (lf 5903633724897170210836) (lf 450601) (lf 450601)) (lf 66528037642313) (lf 119858847760436) (lf 8855392017465150701620)))) (node (node (node (node (lf 319495) (lf 7822257256844736544822) (lf 319495) (lf 319495)) (node (lf 4228341815) (lf 8191075026037589147668) (lf 4228341815) (lf 4228341815)) (lf 15973834978) (lf 123157785346106)) (node (node (lf 1677893641) (lf 1053967664244621384) (lf 1677893641) (lf 1677893641)) (node (lf 44535388921869) (lf 7674737335355692335136) (lf 44535388921869) (lf 44535388921869)) (lf 16577781975) (lf 9150395792063801491480)) (node (node (lf 125356406538405) (lf 738665108095582216) (lf 125356406538405) (lf 125356406538405)) (node (lf 66526426882133) (lf 8781623061066245931070) (lf 66526426882133) (lf 66526426882133)) (lf 3457353) (lf 8043600163634562908200)) (node (node (lf 4228243499) (lf 8560226073697495678984) (lf 4228243499) (lf 4228243499)) (lf 1876069) (lf 94568469331996) (lf 8634031084182186917932))) (node (node (node (lf 9887797121270329483268) (lf 8265060179407863906358) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 5033746499) (lf 792716001010860054) (lf 5033746499) (lf 5033746499)) (lf 7584211051) (lf 126457528238156)) (node (node (lf 972865490711134344) (lf 8634103163766457532500) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 131956429430988) (lf 8781442903887011250214) (lf 131956429430988) (lf 131956429430988)) (lf 3195139) (lf 8265096191712208519192)) (node (node (lf 57727112241161) (lf 6125057697579801018376) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526426767385) (lf 1044953867785797706) (lf 66526426767385) (lf 66526426767385)) (lf 3391835) (lf 7896161319033439420456)) (node (node (lf 12282405043) (lf 87963077918732) (lf 12282405043) (lf 12282405043)) (lf 108203214782563847118569510) (lf 102265856147496) (lf 7527091336166825705524))) (node (node (node (lf 46731190509573) (lf 8412697182392592056374) (lf 46731190509573) (lf 46731190509573)) (node (lf 1753287) (lf 972865486348091418) (lf 1753287) (lf 1753287)) (lf 132507192074449) (lf 131956025983066)) (node (node (lf 1286292) (lf 9150639029324633423974) (lf 1286292) (lf 1286292)) (node (lf 119311307530437) (lf 1044939574134423594) (lf 119311307530437) (lf 119311307530437)) (lf 3326223) (lf 6715425576528734748700)) (node (node (lf 1044931881915957412) (lf 891787497708011528) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1558297154224275530) (lf 3252619) (lf 810742495758942252)) (node (node (lf 7986405415) (lf 96760244813836) (lf 7986405415) (lf 7986405415)) (lf 57731273498697) (lf 123156845821996) (lf 1026919677798449204))) (node (node (node (lf 84023517546408279781031942) (lf 9150639002936354357302) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120437257) (lf 114354578604058) (lf 44535120437257) (lf 44535120437257)) (lf 2023603) (lf 136355548954736)) (node (node (lf 123156108116120) (lf 666607513386516488) (lf 123156108116120) (lf 123156108116120)) (node (lf 119311441748119) (lf 8781541988576371720240) (lf 119311441748119) (lf 119311441748119)) (lf 3309867) (lf 6715425583125804515368)) (node (node (lf 1417261) (lf 7969849198544423469064) (lf 1417261) (lf 1417261)) (lf 14967062742) (lf 12214255623) (lf 8486322023603420708908)) (node (node (lf 434201) (lf 747678904554307604) (lf 434201) (lf 434201)) (lf 136904835916005) (lf 128654940913716) (lf 8412679166894570913844)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8855274924974350483510) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 516151) (lf 7969849205141493235732) (lf 516151) (lf 516151)) (lf 925803) (lf 131953878499386)) (node (node (lf 88520954929301) (lf 8412724216084984234060) (lf 88520954929301) (lf 88520954929301)) (node (lf 1679556) (lf 7969930276531855818784) (lf 1679556) (lf 1679556)) (lf 8121032793) (lf 7896026202248525037592)) (node (node (lf 88859811120685952352403462) (lf 882780298318921736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882121) (lf 7969885260326791331908) (lf 66526426882121) (lf 66526426882121)) (lf 3244363) (lf 8633895973994342301736)) (node (node (lf 1450033) (lf 8781650052977196253192) (lf 1450033) (lf 1450033)) (lf 128108474179749) (lf 10469572636) (lf 8634040091381441675308))) (node (node (node (lf 3288473613) (lf 7896161326730020814902) (lf 3288473613) (lf 3288473613)) (node (lf 55531042054213) (lf 8191210135125922136086) (lf 55531042054213) (lf 55531042054213)) (lf 132507192090855) (lf 125358553464916)) (node (node (lf 10404224882845128286226) (lf 8855446079352376918102) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16107962577) (lf 7674737338654227218470) (lf 16107962577) (lf 16107962577)) (lf 3227913) (lf 8265105198911463276568)) (node (node (lf 7046832169) (lf 747672307753074696) (lf 7046832169) (lf 7046832169)) (node (lf 123709622509721) (lf 8781623070961850581072) (lf 123709622509721) (lf 123709622509721)) (lf 3440993) (lf 8265105207707556298792)) (node (node (lf 1482805) (lf 108856348983308) (lf 1482805) (lf 1482805)) (lf 135805324288167) (lf 119858042454056) (lf 8264961099116549947444))) (node (node (node (lf 117110136316053) (lf 8412724203990356328502) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535120453701) (lf 972868784883023898) (lf 44535120453701) (lf 44535120453701)) (lf 132507191877809) (lf 128657893703776)) (node (node (lf 4228112411) (lf 675614712372756488) (lf 4228112411) (lf 4228112411)) (node (lf 117112082825364) (lf 999917870841004074) (lf 117112082825364) (lf 117112082825364)) (lf 3293463) (lf 8855256896282189807644)) (node (node (lf 1044931881915941000) (lf 7010555456314998652936) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1818843) (lf 3449251) (lf 8264952087519248678956)) (node (node (lf 105015642742935) (lf 855780690384781324) (lf 105015642742935) (lf 105015642742935)) (lf 66527500755017) (lf 131952938975276) (lf 7896125296833490157620))) (node (node (node (lf 117659959230615) (lf 8486529196882861523002) (lf 117659959230615) (lf 117659959230615)) (node (lf 48933703852041) (lf 7010510433512864399392) (lf 48933703852041) (lf 48933703852041)) (lf 135255098540210) (lf 6715371531134182948888)) (node (node (lf 2885984291) (lf 7674512142180183867400) (lf 2885984291) (lf 2885984291)) (node (lf 135804250415255) (lf 7305793463174249873470) (lf 135804250415255) (lf 135804250415255)) (lf 3506491) (lf 7822230227550390878248)) (node (node (lf 3020251149) (lf 7969876220142187741192) (lf 3020251149) (lf 3020251149)) (lf 1585320401457315872) (lf 94568200896536) (lf 954857684640268332)) (node (node (lf 991257) (lf 81368826724372) (lf 991257) (lf 991257)) (lf 136905372803301) (lf 12214403126) (lf 8855419039062914973748))))))
set_option maxRecDepth 524288 in
private def p16187 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19ca153c667083e19a210dc10b031107b64d489d080af2dd44a7807b010207b419f80a71396089402b81f30153166c30380bb01de294202bc9cb00f607b405380a90146020419e833f05f62dd44a78083178a2f3c2cd85770c0602ec0778219043627d44db8a5514b224540fe8057054e00f42a54bcf8446253a4e5c08102362f3a0f6c081023607b45e749a99352283406589ca83db02040f68b5b16ea253c11281f30b36180c05d821d17a229ba4e8c9d114a12f4619585fe83db08b40f64bc9884a10bc5e4860c979b0afc14e41ed8102046c0f68bcd179f07cc3024bcd96ea253c0f9859b0c0e02ec25985650c1e106c10e860d0a6b10dc53941ed80f6013c040811b16ea253c0f6805f03e6166c301860501760b1419382d50a4e14d41b48358979729bc54680c913c507b61bc8b75129e020403482c906c207b42f185ef0b3202ec281822306d229c20f6c08116ea01a41648361129e2f2c19881ed0bfd2f2e1bc81ed0b36181428180bb06d229ea5e4c5670c112f1e07980d4978b085c3034bc38c222e860f585fa96eb035438680d6929f253c2ce8b750e1a03525bac94f01ae167255ac1eb0bc927ee05180a701a127464fd80cd137926a606380c9135125b606589d0929f03142fe8225129e188425880f90c2e140c077821f151e0d7c30ac3690c29253e0f985fc91370514092455780f20b2412c830a85270a9411b825509de0a4a1c1c38306e9133624484aa87870f0c4b6813315690f0e09f812f027a253a0ccc3e907c6226a0bac5570ab1039e19c82c916e902f65d08358806b05ec01984cd02dd002e1e18128800f0aa420a819900820a5c01a84c509e6141c1478291000e002c07380bd02e92f062648032977f126423f4bbd82d210dc56c4bbb83a628d25dcc2c306260b52295c2c30a552ede1b5856b176b0dfc5d9c5410ae514ae189856b05aa14ac2b84bb1843e2dda5d7c05b03892eb6166835c874f11ec1d34bab86d20dfa5d4c1b904212e6e23682d29733126c1874b97836e28aa5cac49b03c92e4e08781c8972311e412283a096b70b2416e41c7836e071a515c49b00f2079220bc391082d28a6294836b0a7a0df2267c10b16bd12f60dc820c81cf0aa426740e381c6037425e40e381c628a40728a7081c7038c06f80e7145512f607080df147d008611b827104a612f40104077802a0bac2a38b5b00ed2e3e1c98416971b0e4c2224b61859a0dbc1ad4b5f836e070a508c45f1321273e114856d845615a60dd82108acb111c222855f872610722aac2d90491154e1c983ca8a3b06cc10444dd8a3a13744d645518a6611c22a6c01f171e26b20f4c0ab0045078603e849b03c504760f0847703d1005e00b811c8a8f0a9c5cc40db87a22d82024c0db0091150e13f8b5e8043004c010401f8026007a129c01904a5095600c8254823f005c08f4077802a01da03ac01500e914c62af85468a37157c29844e78ad2139a267c565099d141e2b2851a8a03141c28045418a861502299c5430a6514b62a1852c8a33150c28c45498aa2152228bc5510a2d12e62b684b88a7714ec2a644e98a7613a2238c55508e112e62a98470801b12e4006451d802e14724d6c04d002a2e4a386c09f00f5159e1c8841c8a4b149406480c7135914964e780cb1421140e1b9837502370b341b0408581ba075408d40738a061492024c049010a01ca26ac269173500ee26a803a8a130e0c18544bd8a1212f208ec11d007514760ca8b8c89df142c276c5670a39137e064857a89a7003c01b44bf8076134c25f802089af135c01d44cf899e00ea261c21d0e19119623281ae8237004c261853b09de046c00480031721130e00984c309be2e5a08ecb95023912de006803b09da12da27bc53b09ed144e281851289a3134401d44c9897e13225d3c20702dd2e96163836706b12e8e2b784fd8ad213f2266c4f70a7613325d0c56f0a6f15a429b4b9f8a66150c2b945298ad214a22b5c48b06d612b22abc56d0ad62e02279c56509e513ae2ab84ea897f155c25f44fb8ada13ea263c567098d13d62b384f4972b2e542754b9d89a600ea5cdc03b04a6134c286c5570a192e6611b82eb04a92e5e00f800100e52e2e5c5803a89b7155c26d4b958aae134a5c5c4d516b201ca26cc56509b1152e00f803b171612f2271c54b09c52e4e06e807289c3159c27045098aca1422276c56709a1137626e854b09d92e46039801f171f13642b284bc8b2f03242cb44bb897613ba5c6c10102352e2e2b284ce9713120c2558b4f969e12825c3c10f03852d9e19882b307de2d9a5c2c07903cd2e0e24283df09412e0624184ac96ff016c5bd4b7d891e09441774b7b836e07125bccb6f06fd2dde24684ac96eb018416e4b73837207125b8c37d16df14a42b4853c96db0b2419e805d05b914e60dc805f038914ae2af852a89ff14e42a184fe96d7149c29ac56d0a692da617785270a5f15b42974b6789420df42aec55d0abe14fa5b2c31516c70b0c1694b6196c22654134898896c32d7c4cb826d130d2d7e13e826713192d76055802496b7143c5acc54b09b92d5e05280f496ab11cc23c830896a712442524b5181620092186c14d004d0c1e1868475060d15162b48544969f15645a6c56d0ad52c260da821704110ece58c8b0907662aea5a5c367058e0d5a5a4c1f303fa1c825a3c2510509) (q (ReplayFast.packedGroup 6 0x22d418f8886911b0c5c195888c987308ac10748c1912a0c544604c3791620c6c4454c3585620acc3e74c33863a1f4a618c44507892ce61b4843b05162ce2617c335063a0cc43574c2d81f60352615cc2b06460cdc4464c2b8d620c7c35f4c2983f207ac0fb86aa919f017406b48a383ea1c8a3d9c8cf084a107c3d947e191461f82613c3f709493096212841f0ef5308e1c7825898430b2419d82da983f07e45fe4c1d84ae0f2a60dc243053d2d3e1b5831d169d1e96212841f0f4930660f58864982f07ac0fb86a0982b0d04609c3fd16a52f9e1e884a496f3100c25248d386262de2467c8db08561ec23d7c2c917cd1e8e467842b0f451ea63d7842b084e1ea23d7c8d3085e1eba5f3c33b17cd30460fe8700981f0cf41824c0d855e0df2548c05d1521302e20083a88efb07ac3be4c09892e11fa603c1bb0425062e0d3818a96972d2c25042d3864a08fc1694c0584620dfa601c421115115b62b6820e98030dac25443b583f21b821c6c38d08760ed22a1c3310fa114b62a085330a5a122c161836b0a852ffe0dd849903cd2fee24d8079061122a621287ac9147108c212878e8eb3109421187588f171e2c21088a88f17228c217842d0f15228e3d48431114522a621284230f111f863d8843111511d863b084310fc12fae5f58bfb0fe12fae0fc8bea97fb07ac4334bd997b22fe60fc8bf89433069c4da483d83d620f2502c1f50e6926ce5028a19019226ca5dcc38f07ea0e8a5bcc36b16f22ee25fdc1eb10912fe60fa874c90bb07ac42e470b8e1607bc3e44b4b8ab614dc5a54bf7905607cc44c455d86fe15742504bf5804a05725f9c49d09692fc60fe86fe97df07cc4354bed891a087c2554beb83e61ee25f4c1f30f792f9e24983048f8707cc3e14be583e61efa5f1c3f7071e2f725f0c403021a0ea25efc489087212a25eec49107892f6e10f87b496d70c7419888848a870b4c177825f06f9036e06d854286af0d5c5b582d297b31c140fe880691a323441b488c897af0da41d94a5186da2942230c1f503f21d42150c3a108c20a821dac25107692f5611f8b6497a714b42b189ec97a30c94189888e979f07cc3e044cd88721332456c31b11592f1619283130fa5283602c80ef141608bc5064bc1864a0c9c189889090271f1c0f98812974f1a5c0f986908aaf0c9419387da83231ed40f987da80130aa4004400183220002042c1330109039619e855680ef039403b4a53855a294a28cc2710a31030e07080c2971b07fc5e2419987aa06622a3c0190a8d012600a804889a700f426945dd886217725b8c24705b5047e23d83ca8203040408f49c38a520b524b6c9c312da295a529c26b04f5273624c838f0789036e4e680da8a8727344cb85431335273652989cc803f003c00f435d85960d725a7c483169e12a2590c2110459007e01e8bc1003d2a5602680dd096d2a4e16282d29387033406389c284f72a4c13b827b165d2a4e58e828116412a461d0847905bd24be496893104be24ba487c25f121d1466134851894a709bc13582711679155e24d855693e72a4c1358a94939b273413f8281166527365958283165d1466131897c879b0e3c1d14287850e14642b143c9879a11cc1e449bf937e294c06589cc937f033406389be89df13bc146491580d202ca471c07111f2237406488f680e301c447180cb122901c606680c711c101be038806f096d27be1e58b8d0799240e04889028aa3023447a453b9206022447c44e58132025c04789ee899712bc15f443d843e2942049c5730a820df2045c08b012627ca1d3cb7105a5063608883a7038502fe1c783ca8097123c2a88b7c806b10cc20a8a910c3a2e3c30d40338096032c0604009851e10f429d85228003081c0bd8033017e000400480348067139427184f709962e9c001803281870d540614035831a00d208fc195023d2f160fd81f70e152dd624284a096330b2424d847e86af0da41ab43dd8ce20f742e54abb82220622548c43b08361872536c52f05e1298e239841c94a328fc0ea8aba8c9f0db41b5864e88af115c15f4a4d86ca0d7a513c567137911c6238852d05a51626218858893f310cc25549ed890612824e8c47b038526f6124829e8bbb10b421185d90ace17721bdc5a103da081c1bd49b5821a060a4a7c33916b50f861f085c307aa17121f0c3e107d619921bdc37b03d90ad615a829c8c7305a42d0c9d10b4203240658a088b4327444d280c713911626212842f0c7115d616282d480ab01542ba858100b216222bac05300a217aa02ac57b0b3201542d0450185960d821bdc9b903b627b451380cd136902a6007801e80af27e402b8b75129e01ec040822501520dec2d781b50aea140410580bb023619622bac575149a196405d89bd03de07ac2f085cb043617ea526c2cd06c60d945bb49bd937a05fc531437b868212c4257811b06e603e42b2841b06f629342d185a50b5a16ac1b484371631293605d8a4c86f7298c5368a6f14e22944539837b082a197a526c64f0cae195421b80ef152102a604086110962046c07c80a90c0927e610e894e937329344fb80cd137127d61f2863293a326ec52780cd13f1180610b860080430a9401049cb883e10a421386398c72159c31a49a98b9a10942fb46078cda10942ed45778aee19cc21585dc8aef107c2a5c4250bbd0a9e15384270842) (ReplayFast.packedGroup 6 0x1bac0d28798895b126c03c830a85e3122c17884ac89e72d8c1618b6889af10fc5c744d189a22af41d68ac489a30ec41d78b2886b30d644d542a98552268a263c4450aa6111a262c9b11406032450a4359941e03244fe42a993ee032450341078cd6178408385fa8137023404c809b12210a5e4c5835513090a4621584270f0506d60da820a812b025407484e50aa10a3e1c783f70745011e1c78046832707cc0fc87b682e70b0c18b8bd305a905c60db8aee82df01845bd407387260f1a023c3f9074500e60878b5e806f13fc1ac400790e607ac4074005846e0a9400c80dd09ae134403984f5098e0a340b780bb0071000e20a819305520a5c003817b000a000c147817109ee148a003c29702f610540c980470552001c01b84c509e6141c0b980bb052112fe00984be951f060c2d844cb8962132a28ac5290a29056608c81588a9b00f4007854c940b02ec5d2496b8366082a037c265164d005600a806e911700545c5488786fa2ecc25647e5821a0f323e2c10b03851d6602f86c28e7b07fc35346f988020e8a361c34305b91a1e077837e85430da45bb406785421004033809f821e1e1a033c2a1143212cc3438c1b013e019a360cb43166209c44cc406780ce1b0204fc6870542100404f82431521027e343856d054210042b3809f05391a660fc846783d61842071c07917f611f45ca409f91560dcc11480c51116035c06a8467013e2d740ae80e30d322234361812115111a661b982290d32193c37c812115121c262f681f90c991be637c86fd8cea10942f046f983f207cc3aa84250f891a1e1508a190d0d1afe1c786be8deb164c0fb85fa8dcb07fc0fc85808d7f12640908c1c8d0f159c34346ab8d7e2b9c1198a8c8d3327a456f8afb14f62c4c000c03f00011a5e60f8be48d1309141d446878eb21f822abc55706620cd42c345578b1a0cdc3144463815e0572230c21d0d310d5e24c83ca85bf25ac2ab42a185422aec16f88cf0d0d0b7e150818705be0a840c384b30ace2f642318b9106c21cf40fe81f90f361d94381870906ae1bf216fc467053906ee0dd8b84854311842bf84610d12090c15082df00ba1a1e34386968543090c23c82a08d131b9437a84310df11a1e0fc86aa88c3118433d84b30d121184343867b82262ee2230c461096619ec344c543171a1a22343c4b3171a150c3f8467b83fe07f42308567151e2dfc34384250cf5150e5bf8c2c88c3118425985428ecb07f444346f9940a1f92230c6f90ace1d94230473d8e7a2f6237cc56d0ace1be2372c1fd03f21b9421886fc8aff018406b401d8afe16c400e85d0971b016c06b4767843e08743b348ab823622aa5c4c47d038925ae5d3833112d52bc623c83608ecb109437ac6f503ea1d92577c12517092ace188830711192a3e0fe81f30dce109438f49d196fe06dc0f04085811e02120f0c1e1023920064b38aef04ca2bc237cc1f90df207f4384843b0e0d1cf639e846113a207d43f287db06ae20024e8c7470e660d5c39a496b904620a41938830916b087440a46f9951e1be410e8b88910f07e437d44c3843e130a3d3cc2f18551e6e0fc8bf08eb307e43ac478793a20e8a17fc3270efd0bde3c387a7064a1e6a0a0c2ff05ee11fa098c131156605044a64131826204dc4b546b18d621ab419a88868d630cbc19386b090cf07e460846c590ce1b1461b88b48df307e40fe86f896fb2f1461d87e696d70b1c1b68b7c8e2f1c5c1b48718951f07f40fc870707be1bea2a1c54303f2150c39e8bf903ea0c943994a8980f209641834a8780f20472424c05b0391206610e821f10311b0e2a181f903d6155e2ab88488d7f08bc1188a868d7b1af4361836d0d7d2916522822f04662a3a522cae904622a22458c7f10d111a5e34b8b8d16d51aae5c681fd0cf91a2635581ef03e21a22355c6ab03f61c8a3f8c1ff03e607f433f473d8e7a07d43f848a3843e087441043c38786050c09f81351281225661e86f703e219f2448c483179d222e06b80670e17035405680d68d8303ec06844cd843a1332190c3210d77228c385432183f2225218cc3210d820cb418c88908d6b0cac19b86b4864322c435d832111151b0635983150d81290e522890904d6290a460c07b0615204624e81ff11811a5e5c6869688c311844084c4d83e607e43e24c4b83f21ed2624c1f90fdd2f3e245848d10a92e7e0fc8bce8fab1fd418f87d485e32e7c178446f88de0d62536ca6d0ab1311e0f9871691ab07cc38948a9915223525c2c49b17091ec621784210f612ff65fe880697d307e45f4483d907a1f9242ec85d10011e5e21784210f2d311619d84a4817b122c163836d017a12b2621c86503d620125dacbb5095931061a084a48f531ea420f842508421eaa61fc34505b91af61b4836b0d7930f60fb81eb03ea19fa61dc31b0fa130de199888a96cb12bc5e64a29864a28a45b24c29895e20123b0c23b16c90e961c783a486af0b14145832504760d5a3acc7590ec12efe1c78bbe90cf219c3624bc1864e0cac19786b0912b07cc0fe86f690cf0ca419688948aaf219c19288308a87150c3ed8807064a1fc22a1cbc10aae150a5e0c7d506561fa25d3c841065620a2451c1eb11451b1636286b3064a1aea5b5c1f50d1123066148ba691570dd41af417582ea27b2446c88d17822dac61b488d9156223446048ab9156))) (q (q (ReplayFast.packedGroup 6 0xdec30c4195934a26840bc89a6805700ac01340af88ea0d82015c0af08ea06541b0802a832b02bc23a836314c61244258818b979a041e2208106815f12c42b2841b0a062f341af810707a208ac10780570962140c1af8be70aca106c4f78c31029611e4187802516a202bc385818b0b56107c2d6418b845607b440c864f1489046e08085f90213107c2fb410183d607dc2c140e1801a038401384af092a0f4425885650a06106c1af8101179a041e08381090c6a0f4c31d4109821219843398b390cad04261e9841f0ccd041e337841f0cd9038600683d10cd6009c070867707a619c424c8101824227ba070c66b01c2135c00840e1801a009c33a80c3180e188410e80e1036e1f142f08169020204843388449020b10ec56c4101836e04744e881e10b5e2d5c05081ec81c3301c31080e1023205340c340e18316178408381691549030e2b4822880eb07d42fd4011935619c2006c00d0f320044006823d075a01d41eb83d30c6612bc11484470c3e08744bc40758cd61864114821d00ea25e2008c569001a08f400a83b10ce201d420d866d187208b40084075895e111a00ac129127e246400a8449083a11ec5908943042600d61038033843e17f200ac1291292005c4a883ad083619b2008c0570252103c2248011002a005c1d880198c16088c30d4017927e10544a8401592aa10544bc4011825225cc486894909a2076c305400d801a004423b84991641004601a8033002201b400683ab047a0f4400b89ef00320f1423c847b07260c3c59081cb024201d400a899305d6192c2de83e70c8d0056061841511e6267c00a89288187262c48d40758b8e199c1f386728033159400bc03500660044036800d042a08f400b8479061e12bc1c983ab0cb219d432682e905da0bac4c988f1124e256c1528237082a0a2c06e899f0c7a0f0415a894d0cc6065400c8886802f00341e883cb002e0774115401787a20f2c0068b21024212bc00b403586be140c1e8836108ea11e41e284b30ac9005e4d1866a80230eac11e8011002e237c486803306a6140401a8249121100d611b82a504c60a6427782528067005c11e837306ee00ac24b807500660e0412485190c6500ce3358035006501d616483390615005e00683d1002e0c0417d811b06e600ac335803516e200ca01ac2b510e500ce322866b047a092c31e82410c6609b44bf401781020ddc0ef8af106ad004600683d10022246c4ac890512b60d5401a4011801a0f440088035002e23b4470835511e1005e006823d0066248c4c982ab01c208ac1d583d1039612640ef83c9098e252409a8195002e00fc0208a1112c900ce1e8800d006a08f4019828b00ea020424c81df07920d5c2638393095e19d203ac075006b00d4115407786c6196201ac49903be0f241ab84c708f20d8c2578658806708f411b82a5001a0eac0198035051a147c28684eb04aa094c17182630102072c0ef8101128900d611b82a5075601d4040803509e2144c1298263123e0d544c04075846e0a941d582e304aa144425d8035045500ce11e800d075600cc1a9800d075608f4123824900ea144425d8035164201ec040847d08ee303a03ac237054a0eac1e8825504a60b8c136808100fa12640ef83c9098e0ad4327829d0d82253422f8345026a05742e540358396077c080891906aa2532019c237054a0a3428f850d09d6095412982e304da020403e82490396077c280810112960d1432c4011875608f448088df122624341aa82ab01c208dc008828d0a3e148428684e304aa094c01982e504c623d448885551211004648688df052a0a641238908801b08f400680110069006600c804109a900ae2588372802b03740268237054a0bac1aa80770a8e0a4c285850f09c213b45ac80c301820a3403a816b02da00ac0178014806b12441d583d1096212bc2af85650a06083c5ee83c906be015c23c8123061e03fc0a28187006a25544bc895f089e239a01ac057020a20643278993124e267c1038034820b246c4ac890512b601340e9807681ff057c0c481ac802312441e88c0713aa12c4257855f0aca140c0d78187022a26144aa895b094e2572006c23d00320f4408285fb097a1884233861100ae088c48388eb12e624744aa804d03aa08dc4a181230256245c49e801101fe05f400684e90211245e4aa88eb028a042c4af817b0bc1119e1e8866b093227544d141058cd606fc2338499180e275431085cb022e041449e8917040e24e24eac121079611ec0f149a38b960fb4319498b809a01dc4ad49858306239c4a383e70cce17640b48618928f171c54781690b6d239e2ef867302d2187a0c0c8e7127206044a94297840e25c211ec947052e157c11e867490e727d433b423d92ae261420a898f0cd6262c2b282b50c7a268c319823d12f50a5e4908957130a12c4257855f0aca140c4c7829706be21ca4a3c799128e26c633589ab87ae18ca4d1c63d04960a2c28086589317198c281892113160a5c1b58659175a19324a3c92112ae261425884af0aca140c1af898f08360a5c439c4150ca9203e4c783af128d1e6633886650c5a0f94257866e89a7042c424418582160612264c4c909a5154e1e784068aa31fec15987d282ab04a40aa452383f217b2283c32b0e5913fe08683a289ef090c16d4003957e2b0c557800313a912fe00784be89eb) (ReplayFast.packedGroup 6 0x6bc00781870225003e0128183002a00740078194814703e42d08a090af603c42d24015830623dc47c80150b2e237203ac229005500ee09b803a806708942ca802b806607b200dc4af0ac9003e0be817b1435003625884b3000b029c33b4003801a00140078003003606dc5c3800f136219c200dc3d1013e12bc25884470a06106c1af818a8007003c00680050006006c03a802b001a003c09480050006006c1e8815b021e26c2015c12907a200aa03ac00d001e04a4002800300360f44338802b82b6057408584af0359003e006800507a2003c04f84af0043157c153400f875600345d480050256000c1e886210056184403a80a30f8a17841128217171e19d40b489d9001e00f456a802115a5028e23b847b078901d60018005001a00ac5d4821b00ae184431080130bc2089410b80750cee06b40d18a67159a2b8c4ef8ae5147205940b082a5046e00f40078a9480eb10cc26b867502d22c245d18bec805706dc3e28b8700231784217866a801b028c0018005001a006c1e8802b00ea069c4da866b002204840ae40758146000c002801b07a201d424c8121017e04640ad40758006001400685e10ce201d40018005001a26c203ac003000a00342b384250ce900ae0518003000a0034009801b07a219dc03a85e1035a068c057867107a619ac2b38675088610d457c8af715a229a44f0802b054a08dc0b4816302ce00f40078a950c4228ec0ef8c06815f126409080bf02b101d60018005001a19dc03a83d1021a26d41e6813e814f109c20f866b0ace19d2051c003000a00345e1407593ea19aa01ac5650835003601a83d10ada015c00d800d0922052c080400d806a08ac2b6800d025201d40518033843a00ca051ca6b0762296a03ac1570be900d600683d1092a12bc061856913aa12c42b2850308360d7c03a80350c3619b410e853480eb195c30f866106d20874538403582560f6c21c8a6514e629d44e28a79032e0884152803d097d00361e8800d0ada08a400d80350bca087403a80570bc6052c2488493015e04a41bb85ed14a217ba03ac3d10ada08a424a84af13aa17e42fa83db0bcd00d61e8800d0ada08a400d8035092a12bc01784b113aa052c2b283450a06029c4fd80a308360afc5e6835f048a041c04380c10c52167c5068624806b0f442b6822900ae052c248849314c602bc094844906ee055c03a84d1006a07ac1d983550c09055e0f5860a829712941a383450e1603e448a400d801a041406a4101820216040f885e2820b12c407d408787a209c413d400d81ea0032017c49509490036031800d005e09c42c3827103ee179a006c59903ee15ea002c003001a0012028c4af007f06bc0c3401781d60144505400d802e030c006403b80ca03d4063822500ae16742cd857b042e28cc0438a1c802f08ac006c4b1095e15941078503035e106c1af8187028606bc2db85b103ba1722002c0030286172a001c00d0ace001401d8105024a000c2b484af0cea19c431080e1157617840b4844900e9000e01d8105002e003401f84b1004e159c2218bcd024a0af400185c50cde197431b81a50562259a001c00302ae2542082c017001a041425789b5028b159c2bb400380ea13441d783ad0006297203ac075075e0eb45554105801a005c4da85e10ace19d401d8671000a15a4310816908921884114843b043a2b6203acadb07622ab200bc07500760014006856707a2030433a8671027e069c2f08017074611ec2398b5f042218840b481450296079c37a80a5014204120a2c957075a11244ae4017801a01d4060803b0ce2159c33a8145029a1124268843b002e055e1d8898e827f0304338867707b618ca060c4af018206b203ac1af095e00342e581a9157601d2063c9b90552031c06589c6820b168406885ae8077001400683d1071e27341ab8121007606bc006800507a227341c7835708ba00ee01d8121020a2ee40c38567022612bc5d486750b9618842f08169027e254a082c5670889038603a85ca807704840134005801a0f44002803b071e038455d84ff024602fc2488bc281c306b40d48bb9021e055c5e1403b801a038400281ad007608ac257820681c303840068abb000a06bc25786ba81c30304006403b8076009c060c10d031100fe1ee86768077009c1e8809f035a12bc5e1402f937e0d62002c22b000900560c0801511ca05e4474401582f605f449d4005801a159c07080150af2184433a821300ae18840828217123a2554475897312be241c0b5816902da00fc152823701ba0134002803b096e0a2c271802f0181084e1098610840f18443388129040e1884109cba91741081e08282170762250a00ac00d01c2159c0ab8015095e081a00ac00d0ace11240948015101d081e224866f0c1619b421b821f12f1055e2b38be3095e1112082c957052e248200ac3b100290386070820f02ae159c25884af030e140c222835f17c604a410e810503ba175c2ed8bd70ba90416473866f020a19ca0eec21d03462ef4574865f06d219520abc3d1041e17f4013809f1569038630880e103de172a070c5670cea18444da85e101c204a40a38bb90cee083c0d18621042e05a456640e18c220f440ab810f174100ae55b83b115ed003600680e1005619ac4d586710c660f9433b84d703b7108433a411f88ee047a015c4af0055074e06886090b4e)) (q (ReplayFast.packedGroup 6 0x87405e8646807707cc304401582b600540ae40318182051400183d1006218c41f883d90b721f94316403180060f441f983df07de17243f2866e805b00ec028802d00622aec10d80bf0116135c068403180a201c2016c05100762ea40078083000603042b38abb035a00c4112805700d20fbc03a80a30ba205a40d1802d0c022b32051cba90c2501d62b3862e805b05a45678a61146e275c566828901ba01340168219042e222a034c54b0ce500c655d81ad0ace2ea4007800307a22dfc034863b0b5a239c2ef803113ae127c0fe823313ba17244e4810f0162057a034c00f16fe06dc00183f107de01a403a81a3014605a406189d70062167a061cb870b75028e5d48b870b6d01d655d8b870b6101a62b38b870b8d014601d806900a2030c0604069814601a403a865081870d8423c841d020101a6051803b0006189c1f983df0b7e194c02ac10f008d00ee01d80550186035403440d783f21732062c1f90bcd030e061800280ab003c00180c501e622ac02a40c58076000c03480c38a0201560fc85ee807700ec02a80c50966030a068c42d0846199a061c003018607e42fc40c3818622aa062c0d701f1030e00183d907de03042b383d116c211141b08af108ea18b412b83c48183030400183e907de19a2060c0030c620f8c31540a3856a22aa03ac00307d2189a028c051000500ee01d8055815e17ba01dc0d1000600ec0fc8598807700ec00185a1018607e405184110bed00ee28080d1000600ec07580ed00ea0f8c2f985a700aa199a03ac0d10bf219cc02a85ac807714040688567007617e433985ad0c8601562d08055018500ee00183ef0ace18bc00183ef01a2167c06185a1082a179c2b385010076189202ac4150077016401d40518cae0fbc313403b888a26ca007c0c100760304028800f040a01542b3839700ea000c55d80ff07e22e4c00ec0d10b2a16c431c80cc801f015403a80af07a200742fc800f0f0d007606280af00a2000c1f781070039003e02a8075021e003a083c5e700c2167a062c0550ace01d4062806302032aec2bb405580ea015400140ff81a216b447385a081db000c32183e30c7d03ae2af800301d619a41ec866481d70664001407580a2035403a40a381d6000a03ac0af000601d405140eb8ace135c2f983d50be9028e0ff858080eb01440518033175203ac5bd803300e903ae00181ff0af5028e05180ff01da041c5d48101000602fc07585a707d61652075c051000604641f585bf0b8e16dc075857c8233194430c858f0cce03ae05d80eb0516295207bc16901ed041e26b808b0203086c03840ed81fe028c05780510006018c2f980ed07aa135c2fa40ff814602bc028856701fe018c07640ff81462aec03840f78062276c4dd828b01761872076c5ef0b3217a42fb828b0185028e05780510006127415a80a30b02166403185f1066a040407685f318360d42076c0af00060fa42f340a3856a0144001849d0aae028c31383f307be0fa407b86508147000c15a80ff0aae2ea4028849d020e161c2cf861301da02ec52b8a4f136e0d440bf8c1b0ba2086c051410780060ad407f85571752014424e83f307be0fa407b85a70cca18642c784d7017603b43338a550822293a07bc2b5183601941a881010b2a03dc2d4410192da131207fc0030c520fcc1ef83e90b82197432d80f7821e2ee2066c5c70ace170a061c5250186295406689c0818714944ff40c18dca000a05fc0030c6a0fac2dd4017802e045a057c1f90005028e001862b07d616e2045c3e1000501c62c485dd0ba5014607d84b300a1015602a83e303fe164202ac1ff0b1d014600181ff0b220fbc2c3403b9752000c0ff8584801f000c00785c907de16e2007c00307e208042c8400d80fa0792001c00d001e000c45586588067140400ec0d500c9000e0078003001a007461685ae803b0d4c00780030b26003433180c501da03dc1b9836913a6296406580bb142e18845d48062802f069c08c4003801e007431e80170a021964006866300060ae43198257055e0b2419e8b6d16b60b6c2d782470ace19d41458a77166a279c14180c9132202ac54e401d802e0a74006800f0006096412b82bf05920cf426b84f7003719d4210866a802f000c00b841d0726096200bc00f001a22ac33a86630cb2005c211863c802f19141628369002e0c943194017853a0a7c1568239074d003e0018259001a000c1e8849104ae003c6208c2c801f000c12b849107a23104001825709220f44622800304ae0f440078017005e048406182fd0239005e007800d003612bc03d806501f20f4415f80171752027c2af80750b5610842d3401780ca009402a801d002e26bc5008a130116137a00bc2810bce18c42c3859f08a6005a00ec8f711f2237447d88ff0192114c2d6401b895e0f44012800f0036157c08d401b895e03fc00ac10b0359003e0328025001a03e4001825707a200545d4800f003a01ec0918225003606a455d803303a600ec1f680710b3d007624881b70186079417e8b528037000c12b8491001a0f4403d8123003a006c1e3850316a9007600a8ba90246003c0328025001a03e4001825705ea0be41b18033007604c403885a506d2168a007c01500ca003407c800307a2028c02881a9001e04546118567095e124422283c716f6048a00ac065001a03e402a80a3095e) (ReplayFast.packedGroup 6 0x21ec43e838d10fd03660f982ff0c19030606080d905b60a3206cc1f305fe030406c8c4d03fa0bec38f40d983e60bfc06c8875084e21aa06cc1f305fe218c24e80d9105a019c17f81f301822db44228327000621ac11f89ed0ab61514294842f05a61de4236818902060e62146c2ff1899036617f81f310a2121c0018863063a12842b1882d01b2080442240d985fe07cc42888630182017418e848700060364074828c85ff0bfc1908abb03e610942e7432183e6108430442ff83e612741aa8425083e060c19082fe86ab10845cf432194320c8200bc017030d0b6e07982da866f0cdc195831f0fcd0cde3e983170fa1034e079805d01a5030606087f080eb0e3c03a4335855e1f8a060c1f30e7a07cc0608c2504362042060c1f301822f242e740c18182204217ec769085620ba103c48b040d001e17e80068427084c213841f10d50c261fc83a480ab015426780c1008e0c240f982128613109c20f8bee80ab01541918308865f02fc21787668647126409081b704f6078a18cc05f17121b0a187c47508f230c20aec12902b90c260f983090eea10843bc4309884a10bc43543018f2e1e4c21288b685ff07e43aa42fd83f21f0a162c2c50f06109444b42fb821e212217cc77b086220ea043c0870a3225ec13a898685ef1b9c218871085eb130c2554157893a055a16bc39d05ad0bc61c78c1c85df1bcc212874e85db026c35e89e91332292c2a68a7a85af0b5c23f42df804e02d2155c1f90fd90a860fc87f883cf03bc368416d86da0b1c0f181e7042a01b4178416186d62ed2085c22305420da405d8160819718cc0f982ed05562fdc0ab82f5012a205436d81fd0e1e032c02f810b05dd032e41480cb104e03bc241882305be05b45da882506ca2eb2176c4b305d9094e1b7825285eb2fdc0f982ab02ae07f438784d305df10bc3b442ed85da2fdc0f98427105d0bb644c842711390ba607980d285cb07f40f9870e838f017c0e3419180be2dea0abc15703f2064216dc05b01b10b1621784210f090af60278b72856307e42fb42ab85561acc0f88830855707cc0ff869a855306fc0fc8156854b04443c34299891a088c5da429784ca2a5a149c12f12750a46046892c80df0c5c5b1400f801e265c0378b2e851b0dac2ae41498292154a007ca53001e2632145c25d165d0a261a0849316f10a0e58d8b0f082a2b5a0a3c147004d0a0654d823315e902f605d80bc84f72ea4114427984f207cc0f7874284f31c540fe885484e712640db81e484e309c40f781fd0dc109c636681f30da9083e0fc820e84c707e43ec4089811e022447e425593e2025c483410b82160722129c2cd0611092e5b98b7b044d090638c8723064e1c4a11ec23d114e10c43d6423d885e10b43c742378f6222a2025c31b058e0d9c0254131867604c2112c2250ab5032e1b480ca81c708a407141b583da16ba0b1c0bb058a00de01b81b4819702ec0b140a9876a1b5a000c0cb000100f601e80a8845b0ee412c42258a5215d2110c4270fc5068e0d18bb084330e4410bc40309fd084e436842110e9064e0c9883c841f07fc34a420b843a25aa103c2c706da0bba100c3150a59077e2458c00801f09a4007400181be0002050c0a100f5027e201809e83bb1b9437a417f82fe0c6206ecbe910b902c605880dd04de099c130897c816302c40ee827904e6261a0eecb1d04fe25ea058c0b1163d074e1188174834f0dac44341a397661a1a0ccc369110d065e24984a4832b0e3c1fb844517b9062e53684a0830b096c59940b181622caa0c1c81303d607e443c41818302236421d88da830310dc21c88d682ff05fc18f86b482ff05fc191832f110905fe35683170d5d05e62498c4082e305e40c0817f02e2100c148417186260ca43c0868d0dd205c40fa875682e3060c0be83f702e1060e0f78768830305e417f837905ed05fe3bf817988960de4192833105ee05e427a8403084e1e4a0bcc32506f20cc417b831b0f220ccc34782b306220f440bc879507ee305437581ef0eda07d43ad817d822a2d7a0bcc489087211542a78b4d095612a45f6821506ca038c3b6416d86262eda0b5c38908d227e420c416795e210720b2c21d0ad5058e5c081618ade13f429b846f0415057e34b8bfc82b315443fa4157906207ac3ed414b86d222fa0a2c1451462023c49a414581320234489413f88ea11f40f2413784a20eda058c0dd04ee262204dc09b016104c616484f6823711ec23981e2808f04340234119843e1182083c459035d0406041807a81ff0a8c0ce8b9c81db117c15f40eb8a120c3a06ec0dd12fe09ac59140dd84be09944ca40d18d8a1ac45e0833706621ada061c06516f503060d38184817f087c10e881c816302c4499808f145d02c604e8902802f005c0c44073887e01ca057c21d043e206a04ac21f116900c627280950a75003e135825f1305000e01880af0006003c0fe8397084a0332057c003001e00c405880af0b6102c60fe8002815f2aec051c1f90b6500c6018800f1432159c00180a307be181c5dc810f03f226a2051c5d1084a18ba045c1f90be901d61648c0880d308a4543405183f217a201dc1f90bd5003e001803b001e0fa421785d08077000c00783eb07d202bc2dc821b0bcd003e001800f005b07e42f9400f801e00b4001803b175218640db8b7f0b4e02ec30c82291456)))) (q (q (q (ReplayFast.packedGroup 6 0x127413881d3034e017c07c802a834f12740d381fd0e2e130c0ba41d3838606d600584b30369070e0f9816717d212740e1815f06d2120c0e983311895074e0e9855c8387127421384b3030506d62138b4882cf059c06c41a783fa09020d0c427085e1d8a0c5c7ff0fde030611f80c0830307fc0fe868082f710b400181f90fba1f3c0bd87de82ff08944f64073884e01ca0bdc23f013d05be24581a682d310b4110416386623032087c1f9021d028e0fe80a281cb272c31d406381ca018a0adc487090a0a82031c063129d046608c82f882931cac18f8736823310ac214876a821f1f541988c328217132401e40eb83f20cda04ac819012a094400c40e7810202d2060c32b152502ee2b380d8813f0c7c5e9806e806f088c05d8036810f07f446a407f83422b32032c4870315007600e85b680ab07bc418401180e610a444f400b80220c8c0054011802212bc2588bcd00fd00e601c823300c900e64008363010d004602a80110016133c01c823680230044513807e802301fc0058c1b099e0154008408f896622aa03fc07f0016023c267809f0f15023e02a807f0016133c3f0407f80fe12bc1ab407f8016133c01c823d00ab086c02a4073919a10b4450405580aa00e4005405580fe023c1fd8055001612640908072811f002c0db821101ce002c0db80c1011e01fc259800b0a86002c06180c10112002a060c07f0016042c06084b301d5030603f84b30016042c0b781cb093a04ac08780fd069e1404012807d0181043e0058191021701fc24e810b09662232085c07f0966039c00182c50602042c2ad85610ab214a42a48b4d021e120c08c8425051a1e840b2879c8233231446581651101043e210842f17aa1e7a085c4a116ea121c4638421118503ae0c887a681cf01c403f841b08b60a72065c0ed018503061b882ec811f0e5458c408984f62e5a03fc07f0bb210ac334407f884e10bc2ef4065925e27cc13b8296806308ac1064015951608cc571400b82b612cc005400f945a075453f400b975200c40ad8bc7001e030400580250962015c22082271146060400a85928037022412a40159482023c4bc400f82b612c4018810b038a01840e1810f175e002c00a807f06a2101c00740158062042c0e2800b02b6107406a847908e60d52005cba90015003e11380cb02fe0d3400780250121002e005815b096200c42af80c1088a05a2007c2270232019458a400b801600c40ad83f907fa032c16d857f004a095c1a6824906ce02c2005cba902b600c407384b1002a1f140e18baf038a2e1c00d80d5035a003c5fa800b01d5003e24b829108f20c3c1e58a27028e003a00dc031002a07140e18b870f8a125c0ad84b101aa006c1de80eb971e03040b1401b89620a4423c8565029100560ad803105b600c40ad8497003612c40758025002a002c5c780c102d1006e0bd815b09620fe40188b8f0182006a0bdc49702b600c41de80eb88fa015c07580d482d3000c113867511460a0a0b1c2270cea1784310867711462ef20adc03101db2e3461640319752086c07684b3006203b40ad816301b205a404f86fc82d300c4076815b0f52058e18c8a2682b70bfc04f810f038611ec20e80d905a5003e15d800e828b087410f881681eb04a40ad40ed81da2d9407a410b88f6107207ac0ed013e12bc17f40ed81ea043c0a280ed1146042c4558162821703b420e847906c2184433186210b5e042c32c40ed896a03d40878145044e00c406c84d700e2107423c847b038a092412c83610006015c1b9841b053604a41978ab308ae03b42318b1482ab17840b4862081eb070c23d814502aa1be407a88a3115610740b1cc0302c505560e1847b01ea10743d94145844e00c402f81c508fa051461f88a301f206d20a2c03100be071423d80f5883a036204dcad715d605ec4f24031804a00c2032c1ed06b100c65d480308067109c3544031806612c407a80570062026c2c181f30b2500c610d822701ea00c403282d9028a043c1848c0b02a9051611380f500620194019833904ae0b6402b80cb028a09341b3c29f05750d5612c829083db0fbc1f486c6813b10b4213883a8123024451e808f12ed0246048809d120d0516259803381fa2ea413d8025006200cc02b80fd06e607b40468145043a185430b41ed8b0616342c2857b0216162a018c057006204640f6857a81a303443554351823207fc451408d86a20264046890686a328b4047892a84bf12bc1a8424d844e097c126811882ab06b40aa42ff85fe10ac21484270f110bfe17f87ab0862229217fc42d085e1e32148c70d01d5093617f829082c721dc4688162801f093400740c791c604cc0634265966e0d54570400195fa29f45708b15144a00044f5425f86ce097c132827716090d9e580896f04d62bfa1b1c27704d62bb212fc97104be25d21acc6cb07ca1b22148c92f05220234487890a86af111c20d400f801e032a07bc62f0c46184c2e8859f01ee189a09ec13d025e04cc4b4413d929604f455841d186ae07540e88a3c86af2eec55c41638dc622ec441816311910d5620a8b44864304f409d81331545021e4b0825f12c5003e043800e85ff023c17f8a4285230a4452142ff84ee0994523424384860ada17dc2fb111e2224189889285f70bec5e8831511790bee45688b285a72aec3d9425389360cfc03c8252851b) (ReplayFast.packedGroup 6 0x12c401a8abb0352159c13d8b7f1752000c28081c700be306c1a180f705c20e7c000803903fa0c7c2de4039800618842f0821d01350076011801d002e002c0258035001a2dfc55d81a9093209ec07c82570076008c0058027157606a42b3800d16fe03e45d481b70a02071c02f8c1b01720ae407b82d70071012e00e800d00462dfc07c800b002e064425781af057e009c12b804b0ace0652025c249007218aa00ec02304f600345bf81b70016005c09281e3092a002c01a8abb0352049413d80f9004e007401dc88d06921aaa00ec00b006a2aec5d4805f003a031c0fe85ae806b170c0fe866a80470034011803501c601dc0f68569009500d6071807700f200d40908bff00d100d612c80790ad204fc2818b988047008c2598023096201dc00b80c3022e00340118035096201dc0958083039600ec2b480748077000c075815b018a148c01d84a10ab6158429485170ec2014414e829f055a08e45a3808a80eb19dc2fd86710c9a18cc3108645062a04da01ac4b1002e030c60d80170186159c0664023804600d4033c4af00ed00d600b84af018628640b28034807f055433a4035895e00d400b80c30ace1004224888d0ace000c1a4806704ca29f44f580f90b5603245504035802e12bc0618c1b002e12bc0618a1900e1008e0068017004601d42b3807704ae06542b68017001a008c03a8567004e00fc01a40778146038203ac5f303ea170a011c0230932070a011c07504ba008c2b380cb00060afc03b80c50a4600ec04f82390476043a065c567080600bc15f8bcd115615a438582450d1208a407c8be1074206b407b811b028e00e2011c017004501d600b80750932048406b80c3071e0fe460e40c38be607e4335407580ea159c60d80cc80ef19d420f867680eb140400b86470cb6194433280770c55008e3348bcd1395003607280c302d22aec00581a90226032c13d81b70932003403a838f177e2ea409f814101a203545af83030046159c0338445139a0e7c1c380b10b7207f431940c382d2039408981b70932003403a80c281a303ec06840cb827212c40654113836e002c092827b03c103960b4856703ba12bc2588bcd019b272c07284230ce500d615f8443024a044c01a81ab019a17142e485c10b72251c21d82b315b900d60d58113006905a600b858f03ee07ec2f9800b0b85018e005806282cf2eac5b7857480ef0c6c03b41378586094421c83db0916133410e856f0ae213f428d85310416147417984dd026d059624c83f502ca19ea024c4d90091059609082f0827708042b9816480ef2dac2998076822f0fe435f410b86d601f61be8bb317bd01de2b9851b0a7e042a031c2ef0856107c378401780c601dc00b855f03b5005e03e801700c601dc092827b023610740ed407d80ee005c03180e080ef12bc03b8017072e00fc03e40e389620d04281856901c501de1cb8017022e12bc0c48076827312c428081b7092a04e419d82c906e6129423f822d0f5d04e624a800c823f14ac11888d2823b0c4c192872c80ef01dc0fa81a080ef109c21786f2806b00d41908293126d00d609c812d0276250200bc00b002e07742578397054e12bc01a4021884e1fba00bc063002e12c401082b5085a18f2010c0170962018c010404b867e01e412c813f095900862138676802f018c010801700960d042818a88809715a400580630042005c25784270bf21984337864b0c62187c1c581b30096195c2808643047e047200bc06300160e5c2138677002e10bc2f04021824200842578c1507fa095c2b283c88043048401081670c9a0fec3318121093218cc12b8c1d06360dd408f847902da01da010c3970041047618a811c82930acc0b7411d8586123c238411586d613ca085c36b180a15aa06bc3451825018e031839701ae04545af80a281af002c031842f01ad01f6005817c80df07f40a483170a0d018e0318b5f0016061c13d842100de07f42e3406f8abe107444d811a80c71b94031855f03a5018e0c584b303162f1c0c5806f04a6000c031811d021605a403e8b8282d30cac0b9410b85560cac4f6807d884e156c294817a80df062c259815b031601f4001810b10ce1d9418f84a10ab614a40b4825103021e6c11f806e83030d0c0c2416983f207f4383410b82b6062c041807d02ee000c1cb812b02d20a544de829f053a0d0c11c82ad0a46047418f89eb0942042c1434173884e312208ec42704c5043e14d8050801b06dc13d800c80fb01f40b981bb021e0e5c08e842d137a060208ec49d036e0e5c2048b1904f60eec08d407d82e6043c0dd81b7175201f4114811d03ca0efc0924173837606dc0b9827b145505ce0dd8b7b00be013c0d38003030e1164210841b0c8205cc32441bb821e028a0d3c10f093a0e5c206410f837612cc1cb849d080e043c00581a703db04840b341bb8016062e1cb801717e505ee0fc818a82cf06ec034410f821e127400581dc821f0e5c0b3810f119e26f20b3c00b02f60fec0b3417b872e1274203800b002d043e0878397137a05ea0e9c421056105ee005817b021f043c24c83fb038704842b485650452095c08d83ce821f12741cb84070966002c0ad8003021e07e4250855b0a6e15a428085ed0b3217c42f28a050bdd04fe114813e834f109c10741698016059e0fc81688057000c0f9816703862ea4113800b0fe2)) (q (ReplayFast.packedGroup 6 0x20d2047c001068205e40098b23073e0722045c1f50002022421487b6802304ac0088035000e0112008c44b011200440fa80c1024a0314045808e81830304092c1fb0002109c35140c58002031406c83330b05040e192869c81b300040fd86a0818b0314060c1f50181031600080c5064a109c42140c5800202e2045c341089604ac000808b00262dcc1258427017e06940d78ae68183000403781288173109c42f408f81160004213884d108604ec08f82bd1039022e00081288113112c5e64087957610ac3b94063896201ca01ecaa90382288a00ec36906da212a00bc1fd00c612bc0f78001002e215c213885a802f07bc00081f50f7a07f403184af10b600042158abb0ee100260f580c6800f002406283e90012031424e8007011202e41938427007a27b42ad85290182023c06e4009800e002c04380090656022a004c0010056127402188490206001c005808701160fa411f89ed0ab615142948b9b0731001e000802b0afe0004015849d00862db406c840f01721c24003831d06d605d4092800911560372004c31d13da158c2a0836b02c615642978b4f02ea06742418207002e2dac5b3824f0011001e24e83d5003a001a029c1f100a504b625880c680a707dc02980010dee020c0198043080a100c04b8129884e1f02029c12b0002020c029407580ea1f6a092c07517b5048636a80ef0e99046e214842d10d9036e12d80da822f07540948ac082270c6c0a44111922226641758988821f000441f41098da603bc3a541078b9207ec0f786a8820b24c40998a8081ff12bc43240ed863603b207bc1eb006503c6199832d01a103b6159810a81d712bc2e440a9800202a2057c4b1015d03960008894802f121c00b40878002021a071c00104f103860008c1681bb000406e40df843a05aa067c4af0005031e05c84af100a031c2138803083e17dc10c8072818f031c4038c2908561d7a063c49d017300040af407380e6000438c81eb0e0901ce00081ef03ea1efa008c073002102d601e800b00c61d4a050c001016a028439340b580161f2c0f5881a814307bc40d409f886e01fa04cc0010325018e0f7804480a707ec44a404580021842019c045000200cc0298c170f7e07ec005871880a700cc029809900c6002c0fd80c68133010c019800103ee07ec2578427012f1c8400587c6810b00040fd871280a700040298033008a03b40fb85e280d71eec005871480a7010c019800100a607dc03587b7085201e625787c680d700cc0fd80530002002c15282f680a7011407e80330002306c07881f700f21ee403586d700a60ca450a87b504be1f1c15982bf142501e601981fb0002002c2da4063800207dc3e040338086000401986a3095e1aa4000842b083e1a2c35382a504320132019c001008612bc01940578172002c349404d8002018a022c4b10087027c0ee404180f21aa201ec001030500e60008842803f08ac0918ab9003e0394020812d061a2a9a00fc0a3002608ac50f8123013625dc04b805703a202d433f4013813608ac00984c3007a010c38680910072007a021c09b0026130c115803d12ee048c5468099003e016c33f807b03a100f6009822b024602840e880230cfe016c00fc22b0246026c00984c3003e25dc0f480a103a22f2c366401f8456048c04d801309862ae400f8ae700861aaa00fc09b0026130c027822b0246067c00f80e90e1a074451e8a6f0d9a26b411a8b590a0a1304273803d019d007e115809b0026130c00f8045093a2f2c138401f93c606c40bb8bcb003d011604d84af01c5010e021818f0e1a28f40428a6e8073016c082803880832ae40978ae6802708ac09180e1004e08ac09180e5046203ac38680130082252c0a184651591010609a813308ca266a009c013026a04cc492899b020e0104477401383de07ec563894b14be28d402280130286037c4d68ac909b6041c07f8aca8083037c0f781fb033604cc4ce8911132a0a8c0268041111503ae54181331265039655c813312ed038e115827111462f2a070c13d03d21aaa06ac70703d61c72031cc3d00c50346000884103d607bc3f4800b0e7103363d287a2819700045f5800b010d03260f586fe818f1a1400081f10e3502e6000869f03de1a0a02ac73300020152051c00b004d027e0058038813706e401840938016022e00082e4811300045f5407f86d6024c0ef407983d61a52038c7ef07b61f42032c35306e1000e032800300e200040f585fe80eb0004154407180e2109c3eb407180021ed40f987db03de1bec215875704320422001c001000601940388427105501c655d800105fa000e0f780650006002c2158abb0dd1000e0f7800b000501be02f8b89187d01b62488c2680cb0004032882e80d30964460406580ca07ac3ec406580161cc400081ef105d018e34881ef0cf9012e0888076807f1c040f58714807708743944039800222c2011c083005100762af800101b1001e0008006802f0c745a5400d91560d7c1c2829c80071cbc21387308003003401180890046002c5d4801d096209ec00b80350ace2aec01d803f036e000c000803900de09cc5df806d05820b3c5268064807f07f42de403b8352172c31085e1007e087403f40398046002c00b801d096200d455d856700720ad403840398016049401381a908160f0c03140018046002c00b800d003a) (ReplayFast.packedGroup 6 0x2600b8008801f12bc00240098102017c002800b0022008c2be806f007600cc0078a33001203a400980a30166013c01b848d039a016a009c00901d2002c008802300d615f2004c0050066002c00880230afa01bc01d80430012022c03040098086002c01d8023002215f40078a3300262dcc0e2847d03ae0024392804901b22ed41b2809a8093002c03c40098076002402140138086003c01d8a2d00160044011857d006602b40098375147e0014037800b06d6047439b4043800a003c01d8a2d00160044011857d00de00cc39f80d1008602b40438012808700cc01d81c508fa0dd40218a3e801f003c002800b0022008c2be806f007600cc0df80e9009207640e7805b00d70c4405180b680b70014074803300160044011857d00de00ec5d480a30166013c02d806b0e7e028406882c305aa149c5a684fb09720bd410480df08260422035c00b00d614ac0f3406b81de1b3a024c0110e2a1c64081871309f20124295400f8066002c008803b012201ac048800b0022008c2be803b0066074400780ad038a0e0c23e843d0087010c04d4091800a002c0198011004615f4037808b06ea10f41738737025e1cfa045c7150e320c4c389407986220b7a035c71900c32edc38a40238016008c01d80330106024400d808d01fa01841a5405f8016048a021c00b06da0da439f403b975200040058078806f0044000800b037e01ac38c811f0e2500d62518004806712c40024009891604c40b04005800a00244678042801300d4004856d018500260028069006a1c240008205020e002401980bd015100d60028069000222440218011001614e402f80e301a600ec01a80bb02821d64188811302c203aa01ac00500d2032c05e80fe8013001405d800880670b1c07b80c501e20db401b4029826205ba003c0db073e00aa002c0a7000a004400380b5006600d42168098800f004406e8431013100164de800700520012003c0e50ace022c212800681cb0014082800b01c902c61b283690161030e07b8001018503b61b6801e80d301a4076833d008503b65ad8069008601a402f800101d901b61188b0680d301a4610824709622d92034c06d028e124c19d8001059201a2036c33b00d9051e19d8c2100de0b242498197073611fc0008c390379033e201802e8133033c04c414383d620220a0c0bb05b9039600884af01c901161428044827f09a4022413d84ce011209dc27d008904e61368044826f09d4022413584c20112099c251008904c618d8044825f0c94022412986a60dca004c3610011049e16680088027002c009407780a601da020c0010081040e0088102824b002c2e4404180a60102090c2b3008902a60f580a8819f002c06740db81b60112076c699020903661b48298818707ac06c408b800203b400881eb0186002c2fb4007800e022a089c007024102d600380b48077001c01d4005800e0012083c0071145029e00380a6820b001c2fd4103800e080a07fc0070da903de00387cc81e3001c3e440ed800e21da075c0070e99039600385ca81bb001c2f040d9800e2082069c0070e51033e00387348197001c3a140c5800e1b62061c0070ea103061eb804481770b2c00440b1975a0022003c001000d026e1ad800881270d74004408f8fd6002c39d408b80021df2043c315008901461578044806b00d400580c2805b07ac351402b81620112006c0110afa07c438c4007817600b400681b5000d003624e8043010e0114016802b009e0fa424e80cb065601440bf800d001100ae00382e9005501462168050810f00b4003802b093a034c021402d893a00b4005803480f30044261407781ee160203ac3db00890026004807709620372004c087095e01dc045800900f2022c0f5807480f3022c0438077011e1ffc10f80790b02011408987f30512109c3fe408f83d6022e000808b10b2107c42d408b90b6109c2b38856810f01dc06e407580ee01d203cc05300ef021c0058077001601e4044c011084e03aa03cc089001601e2044cabb0112002c00886ed08561722044c087001612bc03b40878002002c0088c4680f300443a2407780221d1a03ac0110e05019e137804480af09fc022405584d60112026c23f008b033c02240038006031a022c001009a055c049804c805300a41528044809b01d40058054809700440724015802a08bc1188a8480672aec0194045943201da019ca1900cd00a61ff84010096062200fc0290016007c3fc402980221d0200fc00103d6213a001c003186a0cd200bc09b044d00460f78017019e005c25880170022000407f8017005200cc0378011025600040228341095e211c192801316e6207c10e801e808b005c0088001008a12bc4294045802e00a4019806f002200042578847023e04ec0278b73103d00ce00b812b0022000425781068053005c0fa8011000201e2008c011002f07f40224011800207d400b801100de178a008c1fb01b20acc008803307ee005c0fa844b0256000402686a50afe03f433c80ed01de015c0988029056e049c082401783ea00440008087006603641fb82b3011207ec352807d01da0d941b48057175a005a044c0f10205021e0088001011602240478325010d023e00086028113022c0008089011e10a4419408f8896022415b80110256000421488370566023c11c818d0231023e000808f1452))) (q (q (ReplayFast.packedGroup 6 0x48405c402d80020014022800f001200b401982bf001a01340f5842710e1013606381211019010e0008019000a003c0048043001a0084019803b82620132010c083025600bc0348033009a04840978021007501360638031983207ac05c402f8056109c42681eb0fed00ae0318852803b09240154019806603ea00ac033057d001e0078033057e001c0248045004a036a003c049006601140078007057e036a003c01d000e00cc0178477164211d405582dd0062014c017804900660014022800f057e003412e8015017e006404a80c1166500c60038033005e007423b8b21009201140078819057e003412d8014800f00bc00e84770061001600f801d08ee084400f801d08e60e840248033000a01140078227000e096c00a800d0486007c0248033000a089c003800f008a007412d8375088e11d420b809b009a019458a8b1716260eb4076406585f604e4141404d960e2c0c5868ad3082a0bea00ac015027604f45854015962a04fc5834007803e007423983a1047212040248005008a0134003814510320c4c04a8114800f001400f8227003a11cc1d083a308ea01240198045001e0b740308243000e02545ae830d0029017e008805e80af019c0328057027a25c2033c975160a019c588406592ee0154583406383d61fea029c08702620342020c0530082160409080e080bf1724090807280bb07ac425405b805601a41244005819e0012027c28f0009013605780048093065c002404781ae0012017c02f0009011660980048087132c002403997c60012014c3410009009e249800480471244002401f8806001200ec4a50009004e1a280048017002c36e400d8012004c00e81eb003e087c006802700bd0036002801f00260034011801d03d60044004800f05121fbc213808e804f1f9c5be816e803f001400e81eb00460034004806901ae087c013801f096200a40634027800a00740f58009025a001400e821f001207ac0068023095e035c1a28069004e05bc3fd844708722cfa013c06902621fec02d8042803b00140008013003a008c01384af108d009e002841f084e10ac422884304321db200ec29d000a12c4002800d068a000401180270806011406b806100d2019400e8038808b02ec5b8403996762cb409a82471649009e0028001095e12c40138bcd0071009e002800d068a12942398001004612bc60d82170231008e002800900c600140048013004601a401f8001001a009c1a28379026205bc11880f9153d00fe0088001007d009e002834500d2017401380e6802700140098009008a087c24680470962013c0394047800a004c008800903d6011410f8701010e05bc0314045802607ac0068009001e087c0238049009a202c40680c100d61fec043804480d70014006800f0012004c0f5848d043e011c24984b10682031c097888703320d94093825906090136002801303d60024246821f009a12c4063804f825e02c4443404d8092004c0f58009009a021c027404d800a0034004801303d6003c10f80470092109c3fb816f018e0d1c0374049800a003400981eb05a2003c004821f008e0a242588403018e2df40b787fb003e10e403a84471681011e0028009182630542588311018e05bc3fd84270fee011c215875c8027004c026801100020124009804d0022000420f85670e3d004e0028013009a01ac25880870896000403d80b9000201fc03c821280f7021c00080470856107c3b9877900fe01e62198b8e80d700140098001001a0134043800900d60d1c03c840300f6218404f886f085608643bb407b85c604cc03a828a80f3021c0008427005a005c42f406b800a01ac2018013009a01be04382e3001209745958133084e00b2035c0050026021c026800109622cf403a8861089a01fa009c04d001a00040358013000a107c215842710a21dbc10c884c80270014026800d001212c460a82890002109c42f802d025e02c4009406b800a004400080090e2a12c40bc8073025e00140088001084e1c6c1fb80b100fa1c72026c001001e183a022c80b101a1fec026813316c614540224049884e1c6a011c0110002008a016c001028621a2006c005095e0024006858100820124213802c809300140048049009500b6000802c80c301a412d405f8066031a02dc0691836013e21387f680871f7c21487fa8073046c04e88388017002c000803301a200e41b58131034600243dc403983d6003c4238427083e210c2b3884480470324389400b8022010c087804300160004389400b8086008c01c800500160a24024c40300ed010e002802303d607c4004808f0dfe1f9c1448580807700142578005117222bc2e482890d7100de00284af024a1fba011c009001e00860008021084e211a010c1eb0041006e004804a802f04840854013824201f2006c0530013000400280330016004425785c9001200343a4842b15761bba006c00500160222004c0050022002c004800d0afa12bc2e4817900d2004c00b842b157605c200bc005002604bc008800b001201a425785c9084e1cea009c0050022002c004800d0afa0d0425785c91752089c019803b02420afc588400d801600cc041800d001201a400983291752089c01d80a3002e013c080808d01d2059c093809b06ca0dfc5da853d08d6270a00bc0a301062ea4113803b00f6006a009c1f10109) (ReplayFast.packedGroup 4 0x460198009018e003c018400b8016003c0118005003600a40088257024627ba008c0350009002e019800506220024008804b00e6002c014803f001e005c2e4400b80220352002c033001e001c019800f000a002402f40058066003c0028007857e0032002c005001e00040198019000e002c10f80b88017087c4324007801604840078001003208540248069000e001410f886d108e10bc097877b0d56053c0c44019939e011412c800b0092003c1718001055a001c002800900ae054c01280210d55002e0008005008a003c00480330016019400ac04d03d621840908870801700240078005000e00cc02280010016096c54c89cf00d9002e01d802e8007000c0f5883a800f00cc003804500160184034804300020064002800f00120afc1ba800d002a2cc4049836d02960564090805c802b0054030806900aa0194017804d022202ac0a8814106da00f200ac0690101002e00c8005008a003c0058033057e096400a80a500b50056013830b060e04a4093400b801e00540168009001e011400280010086020412e80651492045c004800f008a00140038001005a0034032801900860974095805301e6007400580ab02a6018c02c4065826600ba031c45115e5016642980970dbe04cc02c8a2080a70dd4029885310ca04cc1b58b3080a7)) (q (ReplayFast.packedGroup 3 0x12a42b7852916c60344090884703d600da009c00f06d6159c0664007802200740078033000e001401080190016000c00d8b51029a00cc0098011003e003c1888009002a04cc247828100ea04dc621836b09e6211c0f580708033002c001801b021a007c00780188043002c001801b021a007c007802500310076171825a8037002c001801f009e03d4012800b0006007c1d4800f006600140098bcd048900660d6815c802f2f3415b40118016000c00f80050012004401480768023003c004802b0022003c0198121000d0046019800900ba031a001c0110066003c0048017056e003402881210005005e00780331799) (ReplayFast.packedGroup 1 0x1001e00cc00b801105c6095c00680030016007c003838f074208e400d8011021a00cc007812b000a0c44004803908660104023848b0026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16187 : (runProg 6 (evenMask 217) (s16187,get4 s16187 0) p16187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h69 h94 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s16187 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5395,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1414 28),(R Z7063 u77 77),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2705,(R u69 Z4328 69)⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z5573,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1837,Z7418,Z1837,Z1837⟩,Z3018,Z4757⟩,⟨⟨(R u1 Z823 1),(R Z6748 u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2228,Z7771,Z2228,Z2228⟩,Z3596,Z5079⟩,⟨⟨Z1088,Z6860,Z1088,Z1088⟩,Z2485,(R u69 Z3988 69),(R Z5249 u100 100)⟩⟩,⟨⟨⟨Z164,Z5429,Z164,Z164⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7154,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u62 (R u54 Z2777 54) 62),(R u69 Z4416 69)⟩,⟨⟨Z574,Z5735,Z574,Z574⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),Z7484,(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,(R (R Z3092 u58 58) u64 64),Z4806⟩,⟨⟨Z952,(R Z6772 u77 77),Z952,Z952⟩,⟨Z2251,Z7801,Z2251,Z2251⟩,Z3666,Z5099⟩,⟨⟨(R u32 Z1193 32),(R Z6887 u70 70),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2607 u118 118) u122 122),(R u69 Z4084 69),Z5292⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5466,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1729,Z7264,Z1729,Z1729⟩,(R (R Z2872 u103 103) u127 127),(R u69 Z4576 69)⟩,⟨⟨(R Z621 u5 5),Z5800,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z2083,Z7614,Z2083,Z2083⟩,Z3355,Z4874⟩,⟨⟨Z989,Z6807,Z989,Z989⟩,⟨Z2278,Z7848,Z2278,Z2278⟩,Z3762,Z5160⟩,⟨⟨(R u28 Z1302 28),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2652,(R u69 Z4164 69),Z5321⟩⟩,⟨⟨⟨Z485,Z5489,Z485,Z485⟩,⟨Z1820,(R (R Z7332 u77 77) u85 85),Z1820,Z1820⟩,(R u128 Z2921 128),(R u69 Z4664 69)⟩,⟨⟨(R u7 Z720 7),(R (R Z6715 u70 70) u77 77),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7683 u85 85),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3443,Z4964⟩,⟨⟨Z1025,Z6831,Z1025,Z1025⟩,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),Z3862,Z5204⟩,⟨⟨(R Z1388 u92 92),(R Z6991 u70 70),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2675,(R u69 Z4248 69),Z5369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7070 u85 85),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2716 u100 100),(R u69 Z4348 69)⟩,⟨⟨(R u28 Z549 28),(R Z5668 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1874,Z7441,Z1874,Z1874⟩,(R u63 (R u57 Z3029 57) 63),Z4766⟩,⟨⟨Z885,Z6756,Z885,Z885⟩,⟨Z2238,Z7779,Z2238,Z2238⟩,Z3642,Z5084⟩,⟨⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z6865,(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,Z2507,(R u69 Z4012 69),Z5262⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5447 u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z7179 u77 77),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u62 (R u54 Z2786 54) 62),(R (R u69 Z4488 69) u100 100)⟩,⟨⟨Z581,Z5748,Z581,Z581⟩,⟨(R u7 Z1993 7),Z7561,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4810⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6778 u77 77),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2255,(R Z7822 u101 101),Z2255,Z2255⟩,Z3708,Z5113⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z6892 u70 70),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R (R Z2612 u118 118) u122 122),(R u69 Z4104 69),Z5299⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5471,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z7274,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R u69 Z4608 69)⟩,⟨⟨Z654,Z5833,Z654,Z654⟩,⟨(R u121 Z2112 121),Z7628,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375,Z4892⟩,⟨⟨Z1000,(R Z6812 u101 101),Z1000,Z1000⟩,(R Z2289 u100 100),Z3789,Z5172⟩,⟨⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z6934 u70 70) u85 85),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2662,(R u69 Z4180 69),Z5325⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5494,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1824,(R Z7352 u77 77),Z1824,Z1824⟩,(R u57 Z2939 57),(R u69 Z4684 69)⟩,⟨⟨Z758,(R Z6720 u70 70),Z758,Z758⟩,⟨Z2198,Z7702,Z2198,Z2198⟩,Z3495,(R Z5061 u100 100)⟩,⟨⟨Z1032,Z6835,Z1032,Z1032⟩,(R u63 Z2404 63),Z3875,(R Z5210 u100 100)⟩,⟨⟨(R Z1392 u92 92),(R Z7031 u70 70),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2680,(R u69 Z4272 69),Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R Z7076 u101 101),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,(R u54 Z2729 54),(R u69 Z4364 69)⟩,⟨⟨(R u28 Z556 28),(R Z5678 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1895 u5 5),Z7460,(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u121 Z3046 121),Z4784⟩,⟨⟨Z908,Z6760,Z908,Z908⟩,⟨Z2242,Z7787,Z2242,Z2242⟩,Z3649,Z5091⟩,⟨⟨(R u7 Z1137 7),(R Z6869 u101 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2538 121),(R u69 Z4040 69),Z5268⟩⟩,⟨⟨⟨Z267,(R Z5452 u100 100),Z267,Z267⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7199,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u62 (R u54 Z2792 54) 62),(R (R u69 Z4504 69) u100 100)⟩,⟨⟨Z590,Z5759,Z590,Z590⟩,⟨Z2044,Z7584,Z2044,Z2044⟩,(R u128 (R u126 Z3302 126) 128),(R Z4842 u100 100)⟩,⟨⟨Z977,Z6788,Z977,Z977⟩,⟨Z2259,Z7827,Z2259,Z2259⟩,Z3719,(R Z5135 u100 100)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R Z6897 u70 70),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,Z2623,(R u69 Z4124 69),Z5308⟩⟩,⟨⟨⟨Z452,Z5477,Z452,Z452⟩,⟨Z1773,(R Z7298 u77 77),Z1773,Z1773⟩,(R u54 Z2894 54),(R u69 Z4628 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5848,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z2136,(R Z7642 u85 85),Z2136,Z2136⟩,Z3384,Z4912⟩,⟨⟨Z1012,Z6817,Z1012,Z1012⟩,(R Z2294 u100 100),Z3830,Z5188⟩,⟨⟨(R u28 Z1346 28),(R Z6942 u70 70),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2666,(R (R u69 Z4208 69) u100 100),(R Z5353 u100 100)⟩⟩,⟨⟨⟨Z499,Z5500,Z499,Z499⟩,⟨Z1828,(R Z7367 u77 77),Z1828,Z1828⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4704 69)⟩,⟨⟨(R u32 Z777 32),(R Z6728 u70 70),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2212,Z7713,Z2212,Z2212⟩,Z3506,Z5069⟩,⟨⟨(R Z1046 u5 5),Z6849,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R Z2450 u79 79) u127 127),Z3883,Z5214⟩,⟨⟨(R u32 (R u28 Z1400 28) 32),Z7044,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2684,(R u69 Z4288 69),Z5380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z1555 32),Z7081,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R u69 Z4400 69)⟩,⟨⟨(R u28 Z563 28),(R Z5696 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1931,Z7470,Z1931,Z1931⟩,(R u121 Z3059 121),Z4799⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6766 u77 77),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2246,Z7795,Z2246,Z2246⟩,Z3658,Z5095⟩,⟨⟨(R u7 Z1145 7),Z6878,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2584 u58 58),(R u69 Z4060 69),Z5274⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5458,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1712,Z7239,Z1712,Z1712⟩,(R u63 Z2830 63),(R u69 Z4540 69)⟩,⟨⟨(R Z598 u92 92),Z5776,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7601,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3325,Z4865⟩,⟨⟨(R u28 Z981 28),(R Z6794 u85 85),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2269,(R Z7841 u101 101),Z2269,Z2269⟩,Z3739,Z5150⟩,⟨⟨(R u121 Z1268 121),(R (R Z6919 u70 70) u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2642,(R (R u69 Z4144 69) u100 100),Z5317⟩⟩,⟨⟨⟨Z459,Z5484,Z459,Z459⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z7304 u77 77),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,Z2911,(R u69 Z4644 69)⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z5866,(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨Z2177,(R Z7659 u85 85),Z2177,Z2177⟩,Z3422,Z4950⟩,⟨⟨Z1019,(R (R Z6823 u85 85) u101 101),Z1019,Z1019⟩,(R (R Z2318 u46 46) u61 61),Z3858,Z5197⟩,⟨⟨(R u28 Z1351 28),(R (R Z6973 u70 70) u85 85),(R u28 Z1351 28),(R u28 Z1351 28)⟩,Z2671,(R u69 Z4232 69),(R Z5360 u100 100)⟩⟩,⟨⟨⟨Z529,Z5506,Z529,Z529⟩,⟨Z1833,(R (R Z7387 u77 77) u101 101),Z1833,Z1833⟩,(R u121 Z2961 121),Z4736⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z6733,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2220,(R Z7722 u101 101),Z2220,Z2220⟩,Z3581,Z5074⟩,⟨⟨Z1077,Z6855,Z1077,Z1077⟩,Z2454,(R u69 Z3966 69),Z5218⟩,⟨⟨(R u32 (R u28 Z1407 28) 32),(R (R Z7056 u77 77) u85 85),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2696,(R u69 Z4304 69),Z5385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5397,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1418 28),(R Z7064 u77 77),(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2707,(R u69 Z4332 69)⟩,⟨⟨Z546,Z5582,Z546,Z546⟩,⟨Z1838,Z7419,Z1838,Z1838⟩,(R u63 (R u57 Z3019 57) 63),Z4759⟩,⟨⟨Z864,Z6749,Z864,Z864⟩,⟨Z2230,(R Z7776 u101 101),Z2230,Z2230⟩,Z3613,Z5080⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z6861,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,Z2487,(R u69 Z3992 69),(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z5444 u100 100),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u63 Z1566 63),Z7167,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 (R u54 Z2780 54) 62),(R (R u69 Z4472 69) u100 100)⟩,⟨⟨Z576,Z5739,Z576,Z576⟩,⟨(R u7 Z1987 7),Z7490,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 Z3114 128),Z4807⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R (R Z6773 u77 77) u101 101),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z2252,Z7808,Z2252,Z2252⟩,Z3668,Z5100⟩,⟨⟨(R u32 Z1197 32),(R Z6888 u70 70),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2608 u118 118) u122 122),(R u69 Z4092 69),Z5294⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5467,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1755,Z7265,Z1755,Z1755⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4580 69)⟩,⟨⟨(R Z625 u5 5),Z5802,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u57 Z2086 57),Z7617,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357,Z4876⟩,⟨⟨(R u28 Z990 28),Z6809,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2281,Z7849,Z2281,Z2281⟩,Z3763,Z5163⟩,⟨⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z6928 u70 70) u77 77),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2658,(R u69 Z4168 69),Z5322⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5490,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1821,(R (R Z7334 u77 77) u85 85),Z1821,Z1821⟩,(R u128 Z2922 128),(R u69 Z4668 69)⟩,⟨⟨(R u7 Z722 7),(R Z6716 u70 70),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2189,Z7698,Z2189,Z2189⟩,Z3446,Z5052⟩,⟨⟨Z1027,Z6832,Z1027,Z1027⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3863,Z5205⟩,⟨⟨(R Z1389 u92 92),(R Z7005 u70 70),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2677,(R u69 Z4256 69),Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7071,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2717 u100 100),(R u69 Z4352 69)⟩,⟨⟨Z551,(R Z5670 u100 100),Z551,Z551⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,(R u63 (R u57 Z3030 57) 63),Z4769⟩,⟨⟨Z901,Z6757,Z901,Z901⟩,⟨Z2239,Z7780,Z2239,Z2239⟩,Z3644,Z5086⟩,⟨⟨(R (R (R Z1128 u70 70) u94 94) u118 118),Z6866,(R (R (R Z1128 u70 70) u94 94) u118 118),(R (R (R Z1128 u70 70) u94 94) u118 118)⟩,(R u57 Z2509 57),(R u69 Z4020 69),Z5264⟩⟩,⟨⟨⟨Z262,(R Z5448 u100 100),Z262,Z262⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z7185 u77 77),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u62 (R u54 Z2787 54) 62),(R (R u69 Z4492 69) u100 100)⟩,⟨⟨Z583,Z5754,Z583,Z583⟩,⟨(R u7 Z1995 7),(R Z7571 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4811⟩,⟨⟨Z970,Z6784,Z970,Z970⟩,⟨Z2256,Z7823,Z2256,Z2256⟩,Z3710,(R Z5128 u100 100)⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R Z6894 u70 70),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,Z2613,(R u69 Z4108 69),Z5300⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7287,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2878,(R u69 Z4612 69)⟩,⟨⟨Z657,Z5839,Z657,Z657⟩,⟨(R u121 Z2115 121),Z7629,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376,Z4901⟩,⟨⟨Z1002,Z6814,Z1002,Z1002⟩,(R Z2290 u100 100),Z3823,Z5174⟩,⟨⟨Z1341,(R Z6937 u70 70),Z1341,Z1341⟩,Z2663,(R u69 Z4184 69),Z5333⟩⟩,⟨⟨⟨(R Z492 u66 66),Z5495,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1825,(R Z7363 u77 77),Z1825,Z1825⟩,(R u57 Z2940 57),(R u69 Z4688 69)⟩,⟨⟨(R u32 Z770 32),(R Z6722 u70 70),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z2207,Z7703,Z2207,Z2207⟩,Z3501,Z5063⟩,⟨⟨Z1038,Z6836,Z1038,Z1038⟩,(R u63 Z2407 63),Z3880,Z5211⟩,⟨⟨(R u32 (R u28 Z1395 28) 32),(R Z7032 u70 70),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2681,(R u69 Z4276 69),Z5376⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z7077,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,Z2732,(R (R u69 Z4376 69) u100 100)⟩,⟨⟨Z557,(R Z5689 u100 100),Z557,Z557⟩,⟨(R Z1897 u5 5),Z7461,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u121 Z3047 121),Z4790⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z6761,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z2243,Z7791,Z2243,Z2243⟩,Z3651,Z5092⟩,⟨⟨(R u7 Z1139 7),(R Z6871 u101 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2544 121),(R u69 Z4044 69),Z5271⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5454,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7218,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2825,(R (R u69 Z4508 69) u100 100)⟩,⟨⟨(R Z593 u92 92),Z5770,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z2047,Z7585,Z2047,Z2047⟩,(R u128 (R u126 Z3304 126) 128),(R Z4847 u100 100)⟩,⟨⟨(R u28 Z978 28),Z6789,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2260,Z7828,Z2260,Z2260⟩,Z3722,(R Z5136 u100 100)⟩,⟨⟨(R u57 Z1242 57),(R Z6900 u70 70),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2632,(R u69 Z4128 69),Z5310⟩⟩,⟨⟨⟨Z453,Z5478,Z453,Z453⟩,⟨Z1788,(R Z7300 u77 77),Z1788,Z1788⟩,Z2897,(R u69 Z4632 69)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5857,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7653 u85 85),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385,Z4917⟩,⟨⟨Z1015,(R Z6818 u85 85),Z1015,Z1015⟩,Z2295,Z3833,Z5190⟩,⟨⟨(R u28 Z1347 28),(R Z6943 u70 70),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2667,(R u69 Z4212 69),(R Z5354 u100 100)⟩⟩,⟨⟨⟨Z514,Z5501,Z514,Z514⟩,⟨Z1829,(R Z7369 u77 77),Z1829,Z1829⟩,(R u121 Z2955 121),(R u69 Z4712 69)⟩,⟨⟨Z797,(R Z6730 u70 70),Z797,Z797⟩,⟨Z2213,Z7714,Z2213,Z2213⟩,Z3517,Z5070⟩,⟨⟨(R Z1047 u5 5),(R Z6850 u101 101),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3885,Z5215⟩,⟨⟨(R u32 (R u28 Z1401 28) 32),Z7048,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2686,(R u69 Z4292 69),Z5382⟩⟩⟩,⟨⟨⟨⟨Z141,Z5424,Z141,Z141⟩,⟨(R u32 Z1556 32),Z7084,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R u69 Z4404 69)⟩,⟨⟨(R u28 Z565 28),(R Z5699 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),Z7472,(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,(R u121 Z3060 121),(R Z4801 u100 100)⟩,⟨⟨Z938,(R (R Z6767 u77 77) u85 85),Z938,Z938⟩,⟨Z2247,Z7796,Z2247,Z2247⟩,Z3661,Z5096⟩,⟨⟨(R u7 Z1146 7),Z6879,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2589,(R u69 Z4064 69),Z5275⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5461,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1723,Z7247,Z1723,Z1723⟩,(R u63 Z2836 63),(R u69 Z4544 69)⟩,⟨⟨Z609,Z5784,Z609,Z609⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7602,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3326,Z4866⟩,⟨⟨(R u28 Z984 28),Z6795,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2271,Z7843,Z2271,Z2271⟩,Z3756,Z5151⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2643,(R u69 Z4148 69),Z5318⟩⟩,⟨⟨⟨Z478,Z5485,Z478,Z478⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7323 u77 77),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u128 Z2912 128),(R u69 Z4652 69)⟩,⟨⟨(R u7 Z710 7),Z5869,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7672 u85 85),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3425,(R Z4954 u100 100)⟩,⟨⟨(R Z1020 u92 92),(R Z6826 u85 85),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),Z3859,Z5198⟩,⟨⟨Z1358,(R (R (R Z6976 u70 70) u85 85) u101 101),Z1358,Z1358⟩,Z2672,(R u69 Z4236 69),(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z5526 u100 100),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1834,(R Z7392 u77 77),Z1834,Z1834⟩,(R u121 Z2962 121),Z4751⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z6737,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z2222,Z7727,Z2222,Z2222⟩,Z3589,(R Z5076 u100 100)⟩,⟨⟨Z1079,Z6856,Z1079,Z1079⟩,Z2461,(R u69 Z3976 69),Z5219⟩,⟨⟨(R u32 (R u28 Z1411 28) 32),(R Z7059 u77 77),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2699,(R u69 Z4308 69),Z5387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5400,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1447,(R Z7067 u77 77),Z1447,Z1447⟩,Z2710,(R u69 Z4340 69)⟩,⟨⟨Z547,(R Z5663 u100 100),Z547,Z547⟩,⟨Z1839,Z7437,Z1839,Z1839⟩,(R u57 Z3020 57),Z4762⟩,⟨⟨Z879,(R Z6752 u85 85),Z879,Z879⟩,⟨Z2236,Z7777,Z2236,Z2236⟩,Z3615,Z5081⟩,⟨⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z6863 u101 101),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,(R u128 Z2488 128),(R u69 Z3996 69),(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z5445 u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z7168,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u62 (R u54 Z2781 54) 62),(R (R u69 Z4476 69) u100 100)⟩,⟨⟨Z577,Z5740,Z577,Z577⟩,⟨(R u7 Z1990 7),(R Z7503 u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3121 u92 92) u122 122),Z4808⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R Z6775 u77 77),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z2253,Z7809,Z2253,Z2253⟩,Z3670,Z5106⟩,⟨⟨(R u32 Z1200 32),(R (R Z6889 u70 70) u85 85),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2610 u122 122),(R u69 Z4096 69),Z5295⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5469,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z7267,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R u69 Z4584 69)⟩,⟨⟨Z652,Z5803,Z652,Z652⟩,⟨(R u57 Z2089 57),(R Z7622 u101 101),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,Z4887⟩,⟨⟨Z997,Z6810,Z997,Z997⟩,⟨Z2284,Z7851,Z2284,Z2284⟩,Z3776,Z5166⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z6931 u70 70) u77 77),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2660,(R u69 Z4172 69),Z5323⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5491,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1822,(R (R Z7342 u77 77) u85 85),Z1822,Z1822⟩,Z2923,(R u69 Z4676 69)⟩,⟨⟨(R u7 Z723 7),(R Z6717 u70 70),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2194,(R Z7699 u101 101),Z2194,Z2194⟩,Z3447,Z5057⟩,⟨⟨Z1028,(R Z6833 u101 101),Z1028,Z1028⟩,Z2401,Z3866,Z5206⟩,⟨⟨(R Z1390 u92 92),(R Z7007 u70 70),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2678,(R u69 Z4260 69),Z5371⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5409,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z7073,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,(R Z2718 u100 100),(R u69 Z4356 69)⟩,⟨⟨(R u28 Z552 28),(R Z5673 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1893 u5 5),Z7457,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4772 u100 100)⟩,⟨⟨Z903,(R Z6758 u101 101),Z903,Z903⟩,⟨Z2240,Z7781,Z2240,Z2240⟩,Z3645,Z5088⟩,⟨⟨(R u7 Z1132 7),Z6867,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2518 57),(R u69 Z4024 69),Z5265⟩⟩,⟨⟨⟨Z263,(R Z5450 u100 100),Z263,Z263⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z7193,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u62 (R u54 Z2789 54) 62),(R (R u69 Z4496 69) u100 100)⟩,⟨⟨Z585,Z5757,Z585,Z585⟩,⟨Z2030,(R Z7577 u85 85),Z2030,Z2030⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4839 u100 100)⟩,⟨⟨(R u28 Z972 28),Z6785,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2257,Z7824,Z2257,Z2257⟩,Z3713,(R Z5129 u100 100)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z6895 u70 70) u101 101),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,Z2619,(R u69 Z4112 69),Z5301⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5475,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7294 u77 77),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u54 Z2879 54),(R u69 Z4616 69)⟩,⟨⟨Z663,Z5840,Z663,Z663⟩,⟨(R u121 Z2121 121),(R Z7634 u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3378,Z4906⟩,⟨⟨Z1008,Z6815,Z1008,Z1008⟩,(R Z2292 u100 100),Z3824,Z5176⟩,⟨⟨(R u28 Z1343 28),(R Z6939 u70 70),(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2664,(R u69 Z4192 69),Z5338⟩⟩,⟨⟨⟨Z493,Z5496,Z493,Z493⟩,⟨Z1826,(R (R Z7364 u77 77) u101 101),Z1826,Z1826⟩,(R u57 Z2945 57),(R u69 Z4696 69)⟩,⟨⟨Z771,(R (R Z6725 u70 70) u101 101),Z771,Z771⟩,⟨Z2209,Z7705,Z2209,Z2209⟩,Z3503,Z5065⟩,⟨⟨Z1041,Z6837,Z1041,Z1041⟩,(R u63 Z2413 63),Z3881,Z5212⟩,⟨⟨(R u28 Z1398 28),(R Z7037 u77 77),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2682,(R u69 Z4280 69),Z5377⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5419 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,Z7078,Z1553,Z1553⟩,Z2735,(R u69 Z4392 69)⟩,⟨⟨(R u28 Z558 28),(R Z5691 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1924,Z7463,Z1924,Z1924⟩,(R u121 Z3048 121),Z4796⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z6764 u77 77),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z2244,Z7792,Z2244,Z2244⟩,Z3653,Z5093⟩,⟨⟨(R u7 Z1141 7),Z6874,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2556 u81 81) u97 97),(R u69 Z4052 69),Z5272⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5455,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7223,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2826,(R u69 Z4532 69)⟩,⟨⟨(R Z596 u92 92),Z5772,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z2070,Z7586,Z2070,Z2070⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z4859⟩,⟨⟨(R u28 Z979 28),Z6790,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2261,(R Z7833 u101 101),Z2261,Z2261⟩,Z3733,Z5146⟩,⟨⟨(R u57 Z1248 57),(R (R Z6901 u70 70) u77 77),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2634,(R u69 Z4132 69),(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z456,Z5479,Z456,Z456⟩,⟨Z1791,(R (R Z7301 u77 77) u101 101),Z1791,Z1791⟩,(R Z2903 u64 64),(R u69 Z4636 69)⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z5858,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7654 u85 85) u101 101),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386,Z4919⟩,⟨⟨(R Z1017 u92 92),(R Z6820 u85 85),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2310,Z3840,Z5193⟩,⟨⟨(R u28 Z1349 28),(R Z6964 u70 70),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2668,(R u69 Z4224 69),(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z515,Z5503,Z515,Z515⟩,⟨Z1830,(R Z7382 u77 77),Z1830,Z1830⟩,(R u121 Z2956 121),(R u69 Z4716 69)⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z6731,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z2217,Z7716,Z2217,Z2217⟩,Z3519,Z5071⟩,⟨⟨(R Z1049 u5 5),Z6851,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3886,Z5216⟩,⟨⟨(R u32 (R u28 Z1405 28) 32),(R Z7053 u77 77),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2693,(R u69 Z4296 69),Z5383⟩⟩⟩,⟨⟨⟨⟨Z161,Z5425,Z161,Z161⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7098,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R u69 Z4408 69)⟩,⟨⟨(R u28 Z566 28),(R Z5705 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R Z7474 u101 101),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩,Z3071,Z4803⟩,⟨⟨Z942,(R Z6770 u77 77),Z942,Z942⟩,⟨Z2248,Z7798,Z2248,Z2248⟩,Z3663,Z5097⟩,⟨⟨(R u7 Z1149 7),Z6880,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2596,(R u69 Z4068 69),Z5279⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5462,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1724,Z7261,Z1724,Z1724⟩,Z2848,(R u69 Z4548 69)⟩,⟨⟨Z615,Z5798,Z615,Z615⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7612 u101 101),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3351,Z4868⟩,⟨⟨(R u28 Z987 28),Z6797,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2272,Z7844,Z2272,Z2272⟩,Z3759,Z5155⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R (R Z6923 u70 70) u77 77),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2645,(R u69 Z4156 69),Z5319⟩⟩,⟨⟨⟨Z479,Z5486,Z479,Z479⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z7325 u77 77),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u128 Z2913 128),(R u69 Z4656 69)⟩,⟨⟨(R u7 Z716 7),(R Z6713 u70 70),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7681 u85 85),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3427,Z4956⟩,⟨⟨(R Z1021 u92 92),(R Z6828 u85 85),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R (R Z2344 u77 77) u110 110) u125 125),Z3860,Z5199⟩,⟨⟨Z1378,(R (R Z6978 u70 70) u85 85),Z1378,Z1378⟩,Z2673,(R u69 Z4240 69),Z5363⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z5553,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1835,(R Z7393 u77 77),Z1835,Z1835⟩,(R u121 Z2963 121),Z4752⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z6739,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2224,Z7728,Z2224,Z2224⟩,Z3591,Z5077⟩,⟨⟨Z1082,Z6858,Z1082,Z1082⟩,(R (R Z2475 u46 46) u64 64),(R u69 Z3980 69),Z5220⟩,⟨⟨(R u32 (R u28 Z1412 28) 32),(R Z7061 u77 77),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2701,(R u69 Z4316 69),Z5391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5401,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1461,Z7069,Z1461,Z1461⟩,(R Z2713 u100 100),(R u69 Z4344 69)⟩,⟨⟨Z548,(R Z5665 u100 100),Z548,Z548⟩,⟨Z1844,Z7440,Z1844,Z1844⟩,(R u57 Z3021 57),Z4764⟩,⟨⟨Z882,Z6755,Z882,Z882⟩,⟨Z2237,Z7778,Z2237,Z2237⟩,Z3620,Z5083⟩,⟨⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z6864,(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,(R u128 Z2500 128),(R (R u69 Z4004 69) u100 100),(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z5446 u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7173 u77 77),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u62 (R u54 Z2783 54) 62),(R (R u69 Z4484 69) u100 100)⟩,⟨⟨Z579,Z5741,Z579,Z579⟩,⟨(R u7 Z1992 7),Z7535,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3231 63),Z4809⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z6776 u77 77),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2254,Z7810,Z2254,Z2254⟩,Z3707,Z5108⟩,⟨⟨Z1221,(R Z6890 u70 70),Z1221,Z1221⟩,(R (R Z2611 u118 118) u122 122),(R u69 Z4100 69),Z5296⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5470,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z7273,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R u69 Z4600 69)⟩,⟨⟨Z653,Z5807,Z653,Z653⟩,⟨(R u57 Z2095 57),Z7623,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373,Z4891⟩,⟨⟨Z999,Z6811,Z999,Z999⟩,Z2287,Z3787,Z5170⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R Z6933 u70 70),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2661,(R u69 Z4176 69),Z5324⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),Z5492,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1823,(R Z7344 u77 77),Z1823,Z1823⟩,(R u128 Z2924 128),(R u69 Z4680 69)⟩,⟨⟨(R u7 Z725 7),(R (R Z6719 u70 70) u85 85),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2196,Z7701,Z2196,Z2196⟩,Z3452,Z5058⟩,⟨⟨Z1030,Z6834,Z1030,Z1030⟩,Z2402,Z3868,Z5208⟩,⟨⟨(R Z1391 u92 92),(R (R Z7022 u70 70) u101 101),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2679,(R (R u69 Z4268 69) u100 100),Z5373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5410,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z7075,(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,Z2719,(R u69 Z4360 69)⟩,⟨⟨(R u28 Z554 28),(R Z5676 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1894 u5 5),Z7458,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u57 Z3032 57),Z4774⟩,⟨⟨Z905,Z6759,Z905,Z905⟩,⟨Z2241,(R Z7785 u101 101),Z2241,Z2241⟩,Z3647,(R Z5090 u100 100)⟩,⟨⟨(R u7 Z1135 7),Z6868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2535 121),(R u69 Z4028 69),Z5266⟩⟩,⟨⟨⟨Z265,(R Z5451 u100 100),Z265,Z265⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7198,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u62 (R u54 Z2790 54) 62),(R (R u69 Z4500 69) u100 100)⟩,⟨⟨Z587,Z5758,Z587,Z587⟩,⟨Z2041,Z7581,Z2041,Z2041⟩,(R u128 (R u126 Z3301 126) 128),(R Z4840 u100 100)⟩,⟨⟨(R u28 Z975 28),Z6786,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2258,Z7825,Z2258,Z2258⟩,Z3716,(R Z5132 u100 100)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z6896 u70 70),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,Z2620,(R u69 Z4116 69),Z5307⟩⟩,⟨⟨⟨Z440,Z5476,Z440,Z440⟩,⟨Z1767,(R (R Z7295 u77 77) u85 85),Z1767,Z1767⟩,Z2885,(R u69 Z4624 69)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5847,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7637 u85 85) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3382,Z4911⟩,⟨⟨Z1009,Z6816,Z1009,Z1009⟩,(R Z2293 u100 100),Z3826,Z5187⟩,⟨⟨(R u28 Z1344 28),(R (R Z6940 u70 70) u101 101),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2665,(R u69 Z4196 69),(R Z5352 u100 100)⟩⟩,⟨⟨⟨Z496,Z5499,Z496,Z496⟩,⟨Z1827,(R Z7366 u77 77),Z1827,Z1827⟩,(R u57 Z2947 57),(R u69 Z4700 69)⟩,⟨⟨(R u32 Z774 32),(R Z6727 u70 70),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z2210,Z7707,Z2210,Z2210⟩,Z3505,Z5066⟩,⟨⟨(R Z1044 u5 5),Z6848,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2428,Z3882,Z5213⟩,⟨⟨(R u32 (R u28 Z1399 28) 32),Z7038,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2683,(R u69 Z4284 69),Z5379⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5421,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1554 32),Z7079,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2766 u101 101) u118 118) u125 125),(R u69 Z4396 69)⟩,⟨⟨(R u28 Z560 28),(R Z5694 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1928,Z7469,Z1928,Z1928⟩,(R u121 Z3058 121),Z4797⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z6765 u77 77),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z2245,Z7793,Z2245,Z2245⟩,Z3656,Z5094⟩,⟨⟨(R u7 Z1143 7),Z6876,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2560,(R u69 Z4056 69),Z5273⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5457,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u1 Z1672 1),(R Z7227 u85 85),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2827 63),(R u69 Z4536 69)⟩,⟨⟨(R Z597 u92 92),Z5775,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z7587,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3319,Z4861⟩,⟨⟨Z980,Z6793,Z980,Z980⟩,⟨Z2262,(R Z7838 u101 101),Z2262,Z2262⟩,Z3735,Z5148⟩,⟨⟨(R u121 Z1265 121),(R (R Z6917 u70 70) u77 77),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2638,(R u69 Z4136 69),Z5316⟩⟩,⟨⟨⟨Z458,Z5482,Z458,Z458⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z7303 u77 77),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,Z2910,(R u69 Z4640 69)⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z5864,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨Z2164,(R Z7658 u85 85),Z2164,Z2164⟩,Z3390,Z4937⟩,⟨⟨(R Z1018 u92 92),(R Z6822 u85 85),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R Z2316 u46 46) u61 61),Z3854,(R Z5196 u100 100)⟩,⟨⟨(R u28 Z1350 28),(R (R Z6971 u70 70) u85 85),(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2669,(R u69 Z4228 69),(R Z5357 u100 100)⟩⟩,⟨⟨⟨Z519,Z5504,Z519,Z519⟩,⟨Z1831,(R (R Z7383 u77 77) u101 101),Z1831,Z1831⟩,(R u121 Z2957 121),(R u69 Z4724 69)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z6732 u77 77),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2219,Z7717,Z2219,Z2219⟩,Z3524,Z5073⟩,⟨⟨Z1076,Z6852,Z1076,Z1076⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),(R u69 Z3914 69),Z5217⟩,⟨⟨(R u32 (R u28 Z1406 28) 32),(R Z7055 u77 77),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2694,(R u69 Z4300 69),Z5384⟩⟩⟩,⟨⟨⟨⟨Z162,Z5428,Z162,Z162⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7141,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u62 (R u54 Z2774 54) 62),(R u69 Z4412 69)⟩,⟨⟨Z573,Z5732,Z573,Z573⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),Z7479,(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩,(R u28 Z3091 28),Z4804⟩,⟨⟨Z943,(R Z6771 u77 77),Z943,Z943⟩,⟨Z2250,Z7799,Z2250,Z2250⟩,Z3665,Z5098⟩,⟨⟨Z1182,Z6882,Z1182,Z1182⟩,Z2602,(R (R u69 Z4076 69) u100 100),Z5281⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1726,Z7262,Z1726,Z1726⟩,Z2852,(R u69 Z4568 69)⟩,⟨⟨(R Z620 u5 5),Z5799,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7613,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3353,Z4869⟩,⟨⟨(R u28 Z988 28),(R Z6806 u85 85),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2275,Z7845,Z2275,Z2275⟩,Z3760,Z5158⟩,⟨⟨Z1288,(R (R Z6925 u70 70) u77 77),Z1288,Z1288⟩,Z2648,(R u69 Z4160 69),Z5320⟩⟩,⟨⟨⟨Z482,Z5488,Z482,Z482⟩,⟨Z1819,(R Z7328 u77 77),Z1819,Z1819⟩,Z2914,(R u69 Z4660 69)⟩,⟨⟨(R u7 Z719 7),(R Z6714 u70 70),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7682 u85 85),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3428,Z4963⟩,⟨⟨(R Z1022 u92 92),Z6830,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),Z3861,Z5201⟩,⟨⟨Z1384,(R Z6983 u70 70),Z1384,Z1384⟩,Z2674,(R u69 Z4244 69),Z5364⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),Z5572,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1836,Z7414,Z1836,Z1836⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4753⟩,⟨⟨(R u1 Z817 1),Z6743,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2225,Z7769,Z2225,Z2225⟩,Z3595,Z5078⟩,⟨⟨(R u54 Z1086 54),Z6859,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R (R Z2477 u46 46) u64 64),(R u69 Z3984 69),(R Z5248 u100 100)⟩,⟨⟨(R u32 (R u28 Z1413 28) 32),(R (R Z7062 u77 77) u101 101),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2703,(R (R u69 Z4324 69) u100 100),Z5394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16187 ok16187)

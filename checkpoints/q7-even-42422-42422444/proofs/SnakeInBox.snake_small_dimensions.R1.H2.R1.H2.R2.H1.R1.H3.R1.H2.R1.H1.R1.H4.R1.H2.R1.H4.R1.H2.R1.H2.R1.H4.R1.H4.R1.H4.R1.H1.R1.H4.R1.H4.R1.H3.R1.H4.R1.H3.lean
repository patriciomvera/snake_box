import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571944226840) (lf 90117) (lf 90117)) (node (lf 1253521) (lf 963856087936204828) (lf 1253521) (lf 1253521)) (node (lf 98531217821735768226848774) (lf 6124949611188743929864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 7453232287984164061210) (lf 2023651) (lf 2023651))) (node (node (lf 9740205143287027277830) (lf 1116991672695062580) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 7896026217641687826484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 7010591485112017682440) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326221) (lf 8191291208715307974694) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918100) (lf 963870382929657910) (lf 101167217918100) (lf 101167217918100)) (node (lf 123159665344664) (lf 8560027917512914272268) (lf 123159665344664) (lf 123159665344664)) (node (lf 3522871) (lf 7453376422963449479230) (lf 3522871) (lf 3522871))) (node (node (lf 10268876937) (lf 8264961083723387158552) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148527) (lf 123152013983816) (lf 34638576148527) (lf 34638576148527)) (node (lf 56631493189671) (lf 7453313349478921994260) (lf 56631493189671) (lf 56631493189671)) (lf 3375461))) (node (node (node (lf 1138823) (lf 963856091493089308) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 1008892085149630492) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 7453151213295266594824) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130775) (lf 7305793443383040573466) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 100064887128118) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1035926877187407924) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 8560172030501967134728) (lf 14430150867) (lf 14430150867)) (node (lf 3326231) (lf 7453367404769078444074) (lf 3326231) (lf 3326231))) (node (node (lf 83418980840614172431630340) (lf 119853479051275) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 963872580610621498) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 828739301008605196) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 87421711769747) (lf 963853888912982040) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 1035951066443415628) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 6272586621870053474326) (lf 127008828350631) (lf 127008828350631)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 4832198667) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1008908577555300396) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 6125012661583527231496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16510730430) (lf 909817289648767012) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 1302673) (lf 1302673)) (node (lf 1071961176664260774) (lf 9150566944242804670516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 666609713886167052) (lf 14295802005) (lf 14295802005)) (node (lf 3227941) (lf 909831583300042800) (lf 3227941) (lf 3227941))) (node (node (lf 47832447000599) (lf 136347495727111) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279119897) (lf 8486511182484352008250) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101321423) (lf 7674737324360576057356) (lf 15101321423) (lf 15101321423)) (lf 3293515)) (node (node (lf 156132597465100) (lf 1008889886529028120) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 16712016103) (lf 7231889371298733047830) (lf 16712016103) (lf 16712016103)) (lf 3449251))) (node (node (node (lf 1105927) (lf 98965106786356) (lf 1105927) (lf 1105927)) (node (lf 15637733513) (lf 1117009263874179116) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 3416479) (lf 7010591501604692099110) (lf 3416479) (lf 3416479))) (node (node (lf 5435957261) (lf 136348502523976) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 954863182198407222) (lf 12550856883) (lf 12550856883)) (node (lf 16577650887) (lf 7674521151578461880332) (lf 16577650887) (lf 16577650887)) (node (lf 3522861) (lf 7674728341350577111096) (lf 3522861) (lf 3522861))) (node (node (lf 7896026205551489900678) (lf 9150287705672744402968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 981901273039798344) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 6272631656766815633428) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 1564831) (lf 810733701544968220) (lf 1564831) (lf 1564831)) (node (lf 116561454579844) (lf 1035947768177016922) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958095) (lf 7305766419586253045782) (lf 1958095) (lf 1958095)) (lf 83572212203544)))) (node (node (node (node (lf 155659) (lf 1116976279800709144) (lf 155659) (lf 155659)) (node (lf 1008893188419813520) (lf 85769021095964) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 963883583311200390) (lf 7305541231908302716936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859763) (lf 7010528444612839030810) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 819754095341912116) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553310987325458780586000) (lf 7674674271766769500168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260687) (lf 891806189405732906) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 116557561544788) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1008906378800791606) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354475966616) (lf 7453232280287582666764) (lf 136354475966616) (lf 136354475966616)) (node (lf 3359035) (lf 7453376426261984362564) (lf 3359035) (lf 3359035))) (node (node (lf 12416393365) (lf 837753098406936600) (lf 12416393365) (lf 12416393365)) (node (lf 1432179319744348190) (lf 126450683117640) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 108203214782563847118798886) (lf 8781478922788425629716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533))) (node (node (node (lf 1204363) (lf 1035913683047514123) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1035913683048103964) (lf 1351717) (lf 1351717)) (node (lf 12101532526851584983048) (lf 8781316786604770230280) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2023607) (lf 8781587012478017601562) (lf 2023607) (lf 2023607))) (node (node (lf 139275) (lf 102263641669690) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 1008905279020564532) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 8191246156226359771144) (lf 14698602707) (lf 14698602707)) (node (lf 3162395) (lf 8560181056392919564330) (lf 3162395) (lf 3162395))) (node (node (lf 117110136316053) (lf 1117012563684425818) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322647) (lf 1035930175722291258) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 1044912086343614476) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 120409073885339) (lf 83569997873176) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 1117019159478976588) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 7453178242589612261398) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 116553870049291) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 116553870278700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 7305604282303086018568) (lf 44535388872717) (lf 44535388872717)) (node (lf 991329) (lf 7674728330355460833316) (lf 991329) (lf 991329))) (node (node (lf 1433739) (lf 116553870278667) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 9150593965840568942644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 7305577262904345001996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 909835981346619440) (lf 3260711) (lf 3260711))) (node (node (lf 84023517438318590189256710) (lf 126450951569419) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 1116994970223149114) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967070879) (lf 8781559983183671934988) (lf 14967070879) (lf 14967070879)) (lf 3440973)) (node (node (lf 10537312397) (lf 1116976278525476888) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128323) (lf 8486511197877514797142) (lf 46734412128323) (lf 46734412128323)) (node (lf 61030076604459) (lf 8191120063133374562326) (lf 61030076604459) (lf 61030076604459)) (lf 3187075))) (node (node (node (lf 581639) (lf 954862086377865268) (lf 581639) (lf 581639)) (node (lf 15637880969) (lf 1117012562409111596) (lf 15637880969) (lf 15637880969)) (node (lf 14027448523) (lf 765686706665242632) (lf 14027448523) (lf 14027448523)) (node (lf 3383707) (lf 7674674288259443916838) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 117657073008716) (lf 9731940489) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 100062269603894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 693631311650439180) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260721) (lf 7453376419664914595896) (lf 3260721) (lf 3260721))) (node (node (lf 31337759301653) (lf 1008889885857513496) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414164371814563866) (lf 116555346772040) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731139264581) (lf 7453232284685629177876) (lf 57731139264581) (lf 57731139264581)) (lf 3424599)) (node (node (lf 14966579355) (lf 6863008536317934354460) (lf 14966579355) (lf 14966579355)) (node (lf 14228693124) (lf 123152416669792) (lf 14228693124) (lf 14228693124)) (node (lf 1958121) (lf 7674728322658879438870) (lf 1958121) (lf 1958121)) (lf 819738704393715736)))) (node (node (node (node (lf 548883) (lf 819740903148535836) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1116978477548535836) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 6051198663690790535176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147495) (lf 7674611231267590848538) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 954863185621057590) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 837768493851426868) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 7231979435594699227144) (lf 15101206735) (lf 15101206735)) (node (lf 3195157) (lf 7231952432688632627242) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 981902375839809622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1035927976699265078) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 7010528436916257636364) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 8781541999571487998020) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 83567984574488) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1117019159478976584) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643239) (lf 7453367392674450538516) (lf 128108608643239) (lf 128108608643239)) (lf 3309929))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 98960878764076) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979639883) (lf 6789077433839769534472) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 765702099828031524) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 954865384912748602) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8560226073697495678984) (lf 1744981) (lf 1744981)) (node (lf 3293467) (lf 8560199070791429079082) (lf 3293467) (lf 3293467))) (node (node (lf 7822122132367603810436) (lf 1035951068658057312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 1116994970222952506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 7674674273965792755724) (lf 52232909938767) (lf 52232909938767)) (lf 3342663)) (node (node (lf 8043618172539944263818) (lf 954846691000483864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570617411) (lf 8265123246295321624660) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 6789149499130388987926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 123154362794028) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 6711476268) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920055308) (lf 7305649318299359805448) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3195139) (lf 7231889380094826070054) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 119856096297032) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1035926877456089140) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 8559955859918876213260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195179) (lf 936859778536783920) (lf 3195179) (lf 3195179))) (node (node (lf 100615582834835) (lf 136348770959466) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515701) (lf 117653516157000) (lf 1515701) (lf 1515701)) (node (lf 1843297) (lf 7010438369321756573716) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 4228112411) (lf 85766739165212) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1117010363385938006) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 909809593067372566) (lf 1957999) (lf 1957999)) (lf 3342721))) (node (node (node (lf 1630343) (lf 1008905279020367883) (lf 1630343) (lf 1630343)) (node (lf 127555698213000) (lf 1117015860944044076) (lf 127555698213000) (lf 127555698213000)) (node (lf 13893198023) (lf 7674611221371986198536) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 6711509003) (lf 14026940553) (lf 14026940553)) (node (lf 31339638464533) (lf 1008906378532192310) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150809) (lf 7453178237092054122508) (lf 14430150809) (lf 14430150809)) (node (lf 3391797) (lf 7674755362948341383224) (lf 3391797) (lf 3391797))) (node (node (lf 1261038683667218440) (lf 8264952076524132401176) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105015911211163) (lf 117654455763016) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603336999258325028) (lf 6789167512429386874900) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987)) (node (node (lf 1302685) (lf 8264961085922410414108) (lf 1302685) (lf 1302685)) (node (lf 47834058006599) (lf 1117015860944126048) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973810384) (lf 8560181045397803286550) (lf 15973810384) (lf 15973810384)) (lf 83571944030232)))) (node (node (node (node (lf 1138821) (lf 85771235688476) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 954848890023739420) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 6789068426640514777096) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798647) (lf 7305739400187512029210) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217805837) (lf 1008906381418037302) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458380) (lf 963869282075738164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 7305793433487435923464) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 8191183124523274141738) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 1117010364392734806) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 9150620988537844842550) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 7674611223571009454092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 8191291226307494019142) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 83569595187224) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564847) (lf 1117010363385823308) (lf 1564847) (lf 1564847)) (node (lf 135805324288167) (lf 8191246162823429537812) (lf 135805324288167) (lf 135805324288167)) (lf 3441003))) (node (node (node (lf 872488965) (lf 100064886702124) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 1008906378532012076) (lf 12148056227) (lf 12148056227)) (node (lf 981897982089117834) (lf 7453160220494521352200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905708339384) (lf 7453250307880231714852) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 647215) (lf 102261292744715) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 5682263784414951669772) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 909828284765110320) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9150548933142830039098) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 7305793435686459179020) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 7674593214670058078230) (lf 66527500755017) (lf 66527500755017)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 136348502523948) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 123151745384492) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 6789149491433807593480) (lf 6376005711) (lf 6376005711)) (node (lf 3293443) (lf 891803990382477350) (lf 3293443) (lf 3293443))) (node (node (lf 7600842271574581133446) (lf 126450682888203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 837769591349788726) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 6789077436038792790028) (lf 14430134423) (lf 14430134423)) (node (lf 3375405) (lf 7453340390867895566392) (lf 3375405) (lf 3375405))) (node (node (lf 118209782210711) (lf 702645109854011416) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614280857) (lf 126450682921032) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843423) (lf 6125012668180596998164) (lf 1843423) (lf 1843423)) (lf 3375445)) (node (node (lf 6375858207) (lf 810733699665920028) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 1008926170412744794) (lf 55531042021381) (lf 55531042021381)) (node (lf 1648378493358686254) (lf 7305739397988488773654) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 126452897726475))) (node (node (node (lf 9739988966106397196292) (lf 98965107064884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 1117019159478976556) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714439) (lf 891787497708060680) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 8191237165519779430438) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 136347495530503) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112755220) (lf 8265096208204882935862) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15101239449) (lf 6272631652368769122316) (lf 15101239449) (lf 15101239449)) (node (lf 3522869) (lf 8781587028970692018232) (lf 3522869) (lf 3522869))) (node (node (lf 12416393367) (lf 9150395792063801491480) (lf 12416393367) (lf 12416393367)) (node (lf 104466155389082) (lf 119853479051336) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029942616135) (lf 855765297221992468) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)) (node (node (lf 1286297) (lf 8264979100320919928860) (lf 1286297) (lf 1286297)) (node (lf 56630687948871) (lf 1117019159479009382) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 738675004505620506) (lf 811091) (lf 811091)) (lf 963853892201398296))))) (node (node (node (node (node (lf 155653) (lf 1035911486239457304) (lf 155653) (lf 155653)) (node (lf 15100747921) (lf 981870486714122268) (lf 15100747921) (lf 15100747921)) (node (lf 98531217821735768159698950) (lf 6272523563778688778248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 7674593216869081333786) (lf 2023635) (lf 2023635))) (node (node (lf 684626317392527492) (lf 1116991671687872523) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 8264961099116549947444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412361) (lf 7231952413996934955016) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162383) (lf 828755793683021866) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 9150548930943806783542) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867253227672) (lf 6272640659568023879692) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3178809) (lf 7674737351848366751806) (lf 3178809) (lf 3178809))) (node (node (lf 12416393365) (lf 819738701776470040) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148511) (lf 1035951066443415624) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029808136231) (lf 7674674278363839266836) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 1204359) (lf 981870490002604060) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 7674512142180183867400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130743) (lf 7674728324857902694426) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 1116992772206690358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 98963160629300) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8781532959386884407304) (lf 14698586323) (lf 14698586323)) (node (lf 3408153) (lf 7674728333653995716650) (lf 3408153) (lf 3408153))) (node (node (lf 117110136283283) (lf 1035947767908483083) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 981886979388538938) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 855760899175481356) (lf 122060489179290) (lf 122060489179290)) (lf 3195205)) (node (node (lf 102815008792731) (lf 981868287690899480) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 123152416637004) (lf 1564857) (lf 1564857)) (node (lf 135805726941383) (lf 6789095455934860443670) (lf 135805726941383) (lf 135805726941383)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 9328721964) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1035930175722176556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 6272586614173472079880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16510599358) (lf 1044925280483147812) (lf 16510599358) (lf 16510599358))) (node (node (lf 1433745) (lf 9060319304) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 1008905279289163828) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112082825364) (lf 6789068428839538032652) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162407) (lf 891820483057057840) (lf 3162407) (lf 3162407))) (node (node (lf 47832446984211) (lf 136348502524004) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405154423445291032) (lf 1008908578226700346) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101321375) (lf 7674755338759085572108) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 10537361557) (lf 9150593950447406153752) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 8265123247394833252438) (lf 14161633475) (lf 14161633475)) (node (lf 1908967) (lf 7305676347593705472022) (lf 1908967) (lf 1908967)) (lf 3473785))) (node (node (node (lf 73735) (lf 98960878764043) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 1008923970718318636) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 8191102041038283653128) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 136348770959432) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 963870381587365942) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 6051225687487578062860) (lf 14430036119) (lf 14430036119)) (node (lf 3178801) (lf 8191237175415384080440) (lf 3178801) (lf 3178801))) (node (node (lf 7896026205551422750854) (lf 819738698689380376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 1008922871206674504) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 738671705970737172) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 1826975) (lf 8486313007608072929308) (lf 1826975) (lf 1826975)) (node (lf 13222035588) (lf 9150621008329054142554) (lf 13222035588) (lf 13222035588)) (node (lf 1958063) (lf 7453340372176197894166) (lf 1958063) (lf 1958063)) (lf 810731504870522904)))) (node (node (node (node (lf 286731) (lf 85771235459100) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1116978477548503068) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 7453115184498247565320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 7231889373497756303386) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 100060390408203) (lf 352267) (lf 352267)) (node (lf 102266259726474) (lf 9150404814656219037748) (lf 102266259726474) (lf 102266259726474)) (node (lf 12396576851988690042896) (lf 8191183105831576469512) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 909820588183650346) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 8486511180285328752694) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 7674593209172499939340) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 7674737355146901635140) (lf 3391803) (lf 3391803))) (node (node (lf 12416393353) (lf 837753098675372056) (lf 12416393353) (lf 12416393353)) (node (lf 11732412989545260630046) (lf 7114358856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214755541699262988326) (lf 7453340371076686266388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301))) (node (node (node (lf 1335435) (lf 85771235967004) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 1116978477548732444) (lf 29140078338083) (lf 29140078338083)) (node (lf 12101532530700077006856) (lf 5682272789415183171592) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781975) (lf 6272640672762163413028) (lf 16577781975) (lf 16577781975))) (node (node (lf 253969) (lf 102259413696523) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1035926877187440692) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8560181037701221892104) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 8781541985277836836906) (lf 3195163) (lf 3195163))) (node (node (lf 117110136348821) (lf 123152013983751) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 102261695512634) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 7231952416195958210572) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 120409073868947) (lf 1116976278525280280) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 136347495776332) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 6272631657866327261206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 116557561364524) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 117653516124204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104516) (lf 7453178234893030866952) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 25770786912) (lf 7674737337554715590692) (lf 25770786912) (lf 25770786912))) (node (node (lf 1695883) (lf 116557561364552) (lf 1695883) (lf 1695883)) (node (lf 167129056133136) (lf 1035926877187637300) (lf 167129056133136) (lf 167129056133136)) (node (lf 65427317907479) (lf 7453151215494289850380) (lf 65427317907479) (lf 65427317907479)) (node (lf 3309863) (lf 936857579513495600) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546404981246148614) (lf 1117019160485757030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515703) (lf 9150620990736868098106) (lf 1515703) (lf 1515703)) (node (lf 14967038159) (lf 5682272796012252938260) (lf 14967038159) (lf 14967038159)) (lf 3457357)) (node (node (lf 86321998758028) (lf 1035911484293300248) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150531) (lf 1008923971389489238) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545429098570) (lf 828744798566744086) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847))) (node (node (node (lf 1122439) (lf 981883684142137396) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 123152013983788) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027448519) (lf 7231889363602151653384) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 8191183122324250886182) (lf 3178761) (lf 3178761))) (node (node (lf 1187981) (lf 119856096297036) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 1035927976699035702) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 6789095450437302304780) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309873) (lf 7674737348549831868472) (lf 3309873) (lf 3309873))) (node (node (lf 31337759301641) (lf 1116976278525018136) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414162721943142426) (lf 1117009263874179144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 7674593213570546450452) (lf 57731139018789) (lf 57731139018789)) (lf 3490135)) (node (node (lf 12819095703) (lf 819740898920677404) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1117015860944076896) (lf 1630279) (lf 1630279)) (node (lf 1958097) (lf 8191237156723686408214) (lf 1958097) (lf 1958097)) (lf 837753102634795032)))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 8265096193911231774748) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 6124985639985762959368) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 8560054946807259938842) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 963870384875814966) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 9150422829054728552500) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 7305766411889671651336) (lf 15101206673) (lf 15101206673)) (node (lf 3227925) (lf 7305739408983605051434) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 100062672486454) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 7231889365801174908940) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 8191291225207982391364) (lf 3522875) (lf 3522875))) (node (node (lf 32437673631771) (lf 954846689523990552) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564859) (lf 136347495776328) (lf 1564859) (lf 1564859)) (node (lf 131407277777095) (lf 7674728321559367811092) (lf 131407277777095) (lf 131407277777095)) (lf 3342697))) (node (node (node (lf 1597603) (lf 98959536521227) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1008905279020367916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 7010438362724686807048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032761) (lf 6789167521225479897124) (lf 8121032761) (lf 8121032761))) (node (node (lf 647179) (lf 963872584167505978) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 954862083760619572) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 8781587002582412951560) (lf 46734814781461) (lf 46734814781461)) (node (lf 3391773) (lf 8781559999676346351658) (lf 3391773) (lf 3391773))) (node (node (lf 7822230220957885309074) (lf 1035951066443415563) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 8265096210403906191418) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105784551419033653416149022) (lf 8191183108030599725068) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424585)) (node (node (lf 8043618171440365453450) (lf 9150539907251877609496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 9150566961834990714964) (lf 6644359235) (lf 6644359235)) (node (lf 1908841) (lf 7231871356900223533078) (lf 1908841) (lf 1908841)) (lf 3473779))) (node (node (node (lf 13221568645) (lf 123154631229484) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 126450682888236) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 7453223270889304653832) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 7453250308979743342630) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 123154362794056) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 8781316788803793485836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244331) (lf 999910174259494960) (lf 3244331) (lf 3244331))) (node (node (lf 118207768879251) (lf 6641530511643681980440) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 119852807848008) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 7305586274501646270484) (lf 6510338129) (lf 6510338129)) (lf 3211601)) (node (node (lf 6375596059) (lf 1008892084880769052) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 9150621006130030886998) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833839) (lf 936831191234248726) (lf 61030076833839) (lf 61030076833839)) (lf 83571943604235))) (node (node (node (lf 1122313) (lf 1008905281906409524) (lf 1122313) (lf 1122313)) (node (lf 127555698196616) (lf 126450683117612) (lf 127555698196616) (lf 127555698196616)) (node (lf 14966972619) (lf 8781415865796572561416) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 7453340380972290916390) (lf 3293449) (lf 3293449))) (node (node (lf 1712273) (lf 126450682920971) (lf 1712273) (lf 1712273)) (node (lf 1387139475112869924) (lf 1035927976699068470) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711950551) (lf 8191048000041778364428) (lf 16711950551) (lf 16711950551)) (node (lf 3424565) (lf 8191264197013148352568) (lf 3424565) (lf 3424565))) (node (node (lf 1261038683667202056) (lf 810731502521712664) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 102816351084699) (lf 117654858416200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 7010528441314304147476) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473755)) (node (node (lf 15100797085) (lf 819740901202378780) (lf 15100797085) (lf 15100797085)) (node (lf 56630151028807) (lf 126450951569508) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 7674755344256643710998) (lf 974947) (lf 974947)) (lf 83572212465688)))) (node (node (node (node (lf 1204357) (lf 85771235721244) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 7010429355525432049672) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 7453313352777456877594) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 100064618643510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 981883680853655604) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 7453367386077380771848) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 8560118005998136262698) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 1117010364661170262) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1116992771199942710) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8191120057635816423436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 8560226107782356140102) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 83569997840408) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564831) (lf 1035947767908483148) (lf 1564831) (lf 1564831)) (node (lf 128108608413863) (lf 8560181044298291658772) (lf 128108608413863) (lf 128108608413863)) (lf 3457387))) (node (node (node (lf 1409359877) (lf 102258474057739) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 100062672109612) (lf 12148056197) (lf 12148056197)) (node (lf 113263322349706) (lf 7674521149379438624776) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577716415) (lf 8560054952304818077732) (lf 16577716415) (lf 16577716415))) (node (node (lf 81605370723245044590002182) (lf 102263910334522) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8265105214304626065460) (lf 12819226791) (lf 12819226791)) (node (lf 186922681532436) (lf 6051198665889813790732) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522845) (lf 936849882931986480) (lf 3522845) (lf 3522845))) (node (node (lf 30238247673875) (lf 1117015862219309152) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813337) (lf 8265123232001670463546) (lf 31339772813337) (lf 31339772813337)) (node (lf 123710025195727) (lf 7453367388276404027404) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 156132597514260) (lf 981868288764755992) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235326147) (lf 1035944469373681748) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 8781397859094644441110) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 136348770959404) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 7114162220) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 909818389160394790) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 9060565064) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 8264979114614571089974) (lf 12550840499) (lf 12550840499)) (node (lf 14967038151) (lf 7231799293808627335180) (lf 14967038151) (lf 14967038151)) (node (lf 3440941) (lf 7674701319752812838968) (lf 3440941) (lf 3440941))) (node (node (lf 6715326495144419672198) (lf 702645111464624152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515673) (lf 7114162248) (lf 1515673) (lf 1515673)) (node (lf 15101321425) (lf 693635709696950292) (lf 15101321425) (lf 15101321425)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 7822230220953321111580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926090784102505085681668) (lf 9150593986731289870426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958119) (lf 7453313350578433622038) (lf 1958119) (lf 1958119)) (lf 702645113813434392))) (node (node (node (lf 79791760533807327459983364) (lf 98963160465419) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 136347495776300) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 909801896485978120) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 7674737338654227218470) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 136348502523980) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 9150539923744552026166) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711852185) (lf 7010501415318493364236) (lf 16711852185) (lf 16711852185)) (node (lf 3359031) (lf 8781650079365475319864) (lf 3359031) (lf 3359031))) (node (node (lf 1253527) (lf 6863008534118911098904) (lf 1253527) (lf 1253527)) (node (lf 102816283967642) (lf 1035947767908483144) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029942616103) (lf 909808493555744788) (lf 61029942616103) (lf 61029942616103)) (lf 3342687)) (node (node (lf 1286289) (lf 9150422815860589019164) (lf 1286289) (lf 1286289)) (node (lf 98530627489893313900199942) (lf 5460866824533992112136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059)) (lf 981868290979348504))))) (node (node (node (node (node (lf 286725) (lf 83572212711448) (lf 286725) (lf 286725)) (node (lf 1843353) (lf 1008892084880998428) (lf 1843353) (lf 1843353)) (node (lf 127008023044291) (lf 6789032397843495747592) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023603) (lf 765696602269892634) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 1116991672963498036) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 819754094939258932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 7305739390291907379208) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211535) (lf 855777391849898026) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 116554944118795) (lf 12013707411) (lf 12013707411)) (node (lf 101167217803412) (lf 981884781439172662) (lf 101167217803412) (lf 101167217803412)) (node (lf 136353804877976) (lf 6789149493632830849036) (lf 136353804877976) (lf 136353804877976)) (node (lf 3277113) (lf 8560181067388035842110) (lf 3277113) (lf 3277113))) (node (node (lf 1253525) (lf 819738702179123224) (lf 1253525) (lf 1253525)) (node (lf 11732412989545260630046) (lf 123152416637000) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65427854647335) (lf 8191183112428646236180) (lf 65427854647335) (lf 65427854647335)) (lf 3424613))) (node (node (node (lf 1335431) (lf 1008892087498440732) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1008892085552283676) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 8191020976244990836744) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023655) (lf 7453376403172240179226) (lf 2023655) (lf 2023655))) (node (node (lf 79174300680324) (lf 1116992772475125814) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228259887) (lf 1116991671688036404) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 7453376393276635529224) (lf 14295916739) (lf 14295916739)) (node (lf 3424537) (lf 7453376411968333201450) (lf 3424537) (lf 3424537))) (node (node (lf 99516339658901) (lf 119856096428122) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 1008908577555415098) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 909804095509233676) (lf 120410617757850) (lf 120410617757850)) (lf 3227973)) (node (node (lf 102814874558611) (lf 1008889885857775640) (lf 102814874558611) (lf 102814874558611)) (node (lf 1556664) (lf 126450683117644) (lf 1556664) (lf 1556664)) (node (lf 135805726941351) (lf 7231817313704694988822) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 5100634123) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1116994970222805036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 6789095448238279049224) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973728446) (lf 8560118002699601379364) (lf 15973728446) (lf 15973728446))) (node (node (lf 1695889) (lf 9328754760) (lf 1695889) (lf 1695889)) (node (lf 167129056133164) (lf 8486511179185817124916) (lf 167129056133164) (lf 167129056133164)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 909834881834975280) (lf 3211559) (lf 3211559))) (node (node (lf 47832447049751) (lf 136347495727115) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058262892568) (lf 9150593969139103825978) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 14967070935) (lf 8191264172823892541452) (lf 14967070935) (lf 14967070935)) (lf 3375437)) (node (node (lf 10537361549) (lf 1035911484024848408) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 7453250300183650320406) (lf 16712016103) (lf 16712016103)) (lf 3506553))) (node (node (node (lf 188423) (lf 98961147199499) (lf 188423) (lf 188423)) (node (lf 15637880997) (lf 1117010363385823276) (lf 15637880997) (lf 15637880997)) (node (lf 7449731143) (lf 8560036922513145774088) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 7305739406784581795878) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 116557561364556) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 981884780365283382) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 6125012663782550487052) (lf 16577650839) (lf 16577650839)) (node (lf 3211569) (lf 8560172056890246201400) (lf 3211569) (lf 3211569))) (node (node (lf 1253401) (lf 83567715909656) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629418) (lf 116554944118856) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 6272640663966070390804) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 10671579287) (lf 810733701947621404) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 1117012562409242714) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911055) (lf 7305793441184017317910) (lf 16040911055) (lf 16040911055)) (lf 810731505138958360)))) (node (node (node (node (lf 548875) (lf 810733703893778460) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 954848888547278876) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 7674476113383164837896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135255098540210) (lf 7305676349792728727578) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 614411) (lf 100064618446902) (lf 614411) (lf 614411)) (node (lf 102266058326154) (lf 837768491569725492) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396644407632502292496) (lf 8560117987306438590472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326223) (lf 1044928579018031146) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 1008906379203444790) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 765688905688498188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 8191246189211708604484) (lf 3440955) (lf 3440955))) (node (node (lf 1253513) (lf 8264979098121896673304) (lf 1253513) (lf 1253513)) (node (lf 12819325111) (lf 136347495727176) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777123) (lf 7674701299961603538964) (lf 131407277777123) (lf 131407277777123)) (lf 3359079))) (node (node (node (lf 1597579) (lf 1116978477548142599) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 9150620974244193681436) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 6272568599774962565128) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943))) (node (node (lf 647185) (lf 102263910105146) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 98963160662068) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7674755355251759988778) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283269) (lf 123154362826848) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1116994970222919738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 7305739392490930634764) (lf 53332690034719) (lf 53332690034719)) (lf 3260743)) (node (node (lf 6862900449933387776138) (lf 954846690597830680) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644342851) (lf 8265105231896812109908) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 7305649325995941199894) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 117657073008684) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 119852807815212) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 7674539163777948139528) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3162371) (lf 765703199339659302) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 98963160858676) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 7674512144379207122956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326247) (lf 1044943972181000240) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279848181766) (lf 1117019160754192486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 1116994970223198266) (lf 12416639129) (lf 12416639129)) (node (lf 14967038111) (lf 6272568606372032331796) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 1302559) (lf 9150620972045170425880) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 9150593984532266614870) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098538) (lf 882787994900496406) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479))) (node (node (node (lf 1237127) (lf 1008905279020367879) (lf 1237127) (lf 1237127)) (node (lf 127555698213028) (lf 1035951066443415596) (lf 127555698213028) (lf 127555698213028)) (node (lf 14966989007) (lf 7305676339897124077576) (lf 14966989007) (lf 14966989007)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 123154362794060) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579221) (lf 100062672257078) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 7231817308207136849932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326257) (lf 8560181064089500958776) (lf 3326257) (lf 3326257))) (node (node (lf 31337759285257) (lf 810731500642664472) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 981902372551442504) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339076) (lf 8781397857995132813332) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067)) (node (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 1035951066711900256) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040927441) (lf 7674737329858134196246) (lf 16040927441) (lf 16040927441)) (lf 837753102903230488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 954848889621086236) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 6272559592575707807752) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 909811792090628122) (lf 8121147447) (lf 8121147447))) (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 98961147363380) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751184) (lf 7453340364479616499720) (lf 123159329751184) (lf 123159329751184)) (node (lf 3277077) (lf 7453313361573549899818) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 1035945568885194763) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1116992771199893558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 7305676342096147333132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162431) (lf 8560226106682844512324) (lf 3162431) (lf 3162431))) (node (node (lf 32437539397651) (lf 981868287690866712) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292335) (lf 1035944469373550668) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 7453376399873705295892) (lf 131407277777063) (lf 131407277777063)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 98965375057964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1116991671687872556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 7231799291609604079624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1693419988264484920) (lf 7010528450110397169700) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 385055) (lf 981886982677020730) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8486457135990288580660) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 8560289124092278980616) (lf 186922681647172) (lf 186922681647172)) (node (lf 3440925) (lf 882806686598234160) (lf 3440925) (lf 3440925))) (node (node (lf 7822230218758660702340) (lf 123154362876000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 9150539925943575281722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 8560117989505461846028) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457353)) (node (node (lf 8043618172539877081226) (lf 8043744270026546003992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 1008922871475208276) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7305658333195195957270) (lf 66527500755045) (lf 66527500755045)) (lf 3506547))) (node (node (node (lf 10000375941) (lf 126450682658827) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7114129452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 6272640657369000624136) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 7674611237864660615206) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 6711476235) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 1116991671688314932) (lf 3691405347) (lf 3691405347)) (node (lf 14967038163) (lf 5682272791614206427148) (lf 14967038163) (lf 14967038163)) (node (lf 3260715) (lf 1071967769371164720) (lf 3260715) (lf 3260715))) (node (node (lf 118209782161559) (lf 6715317487938654404632) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 123151745384520) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818512) (lf 7453160227091591118868) (lf 193520556818512) (lf 193520556818512)) (lf 3244369)) (node (node (lf 4228112407) (lf 1116978477548273692) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1117010363385987158) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503516619794991923246) (lf 1071939182068629526) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 117656804573195))) (node (node (node (lf 40133852209157) (lf 98962757812235) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 136347495727148) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 828737101985349640) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 7114162187) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869908) (lf 100062672289846) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101255833) (lf 8559982881516640485388) (lf 15101255833) (lf 15101255833)) (node (lf 3473717) (lf 8781560007372927746104) (lf 3473717) (lf 3473717))) (node (node (lf 10268893333) (lf 8486313005409049673752) (lf 10268893333) (lf 10268893333)) (node (lf 104466155454634) (lf 1117010363385823304) (lf 104466155454634) (lf 104466155454634)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 1302681) (lf 9150404801462079504412) (lf 1302681) (lf 1302681)) (node (lf 56630687899719) (lf 1117019159478976612) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 8781587010278994346006) (lf 974931) (lf 974931)) (lf 954846692946640920)))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 9150548916650155622428) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 7231790284410349322248) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040055) (lf 7674674281662374150170) (lf 2040055) (lf 2040055))) (node (node (lf 81000833945388945089052676) (lf 1035927978913873974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 1008905279020531764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 7453340383171314171946) (lf 3277079) (lf 3277079))) (node (node (lf 83417800140907063963435012) (lf 1008926172358901850) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 102259682246714) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 8560054939110678544396) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 8781587036667273412678) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 1116976278525247512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 1117012562409111628) (lf 12819325111) (lf 12819325111)) (node (lf 131407143526599) (lf 7674755343157132083220) (lf 131407143526599) (lf 131407143526599)) (lf 3506539))) (node (node (node (lf 2483101701) (lf 102263909990444) (lf 2483101701) (lf 2483101701)) (node (lf 98967120789636) (lf 1116992771199516716) (lf 98967120789636) (lf 98967120789636)) (node (lf 119860593516682) (lf 8191029983444245594120) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040845503) (lf 8781415881189735350308) (lf 16040845503) (lf 16040845503))) (node (node (lf 1187979) (lf 1035930175722176523) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 963869283418030132) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 6124985642184786214924) (lf 14295916741) (lf 14295916741)) (node (lf 3522847) (lf 1044936275599491120) (lf 3522847) (lf 3522847))) (node (node (lf 30238650343447) (lf 126450683117579) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136309) (lf 9150566947541339553850) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321435) (lf 7674728317161321299980) (lf 15101321435) (lf 15101321435)) (lf 3244363)) (node (node (lf 156132597514252) (lf 9150566928849641881624) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624729795) (lf 1117009263874310228) (lf 13624729795) (lf 13624729795)) (node (lf 1621353597059760200) (lf 765694403246637078) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 819754097556504628) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 136347495530540) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 3326211) (lf 936839987327270950) (lf 3326211) (lf 3326211))) (node (node (lf 1140957193) (lf 7114129419) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 9150422830154240180278) (lf 12148170915) (lf 12148170915)) (node (lf 16577716439) (lf 7305586270103599759372) (lf 16577716439) (lf 16577716439)) (node (lf 3457325) (lf 7305793459875714990136) (lf 3457325) (lf 3457325))) (node (node (lf 7895918115861830975622) (lf 8486204919017992585240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2039993) (lf 136347495530568) (lf 2039993) (lf 2039993)) (node (lf 1843409) (lf 6789095454835348815892) (lf 1843409) (lf 1843409)) (lf 3424597)) (node (node (lf 1302683) (lf 7896017197248293535772) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1035947767908565082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 7674674279463350894614) (lf 16040911055) (lf 16040911055)) (lf 702645114081869848))) (node (node (node (lf 9740205138888510980100) (lf 98965375500340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 819754093060210740) (lf 58827831861283) (lf 58827831861283)) (node (lf 8781650092566125297862) (lf 936823494652854280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260685) (lf 8560181054193896308774) (lf 3260685) (lf 3260685))) (node (node (lf 3422740499) (lf 136348770959436) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 8265105215404137693238) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 7231862344203410636812) (lf 16711950489) (lf 16711950489)) (node (lf 3408183) (lf 7305793463174249873470) (lf 3408183) (lf 3408183))) (node (node (lf 10268893321) (lf 819738699897421848) (lf 10268893321) (lf 10268893321)) (node (lf 855786745484361882) (lf 119853881704520) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 65427989127207) (lf 7231952420594004721684) (lf 65427989127207) (lf 65427989127207)) (lf 3440993)) (node (node (lf 15100780689) (lf 85767007830044) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 5534653800828964536328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 6272640667264605274138) (lf 679987) (lf 679987)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 548869) (lf 548869)) (node (lf 1843345) (lf 85768618442780) (lf 1843345) (lf 1843345)) (node (lf 127008023109831) (lf 7231754255613330292744) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859795) (lf 6789167515727921758234) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 837769595577647158) (lf 106507) (lf 106507)) (node (lf 837765199679471754) (lf 8486322028001467220020) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750363153) (lf 7453313342881852227592) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244303) (lf 882798990016774186) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 136354475983000) (lf 7231871351402665394188) (lf 136354475983000) (lf 136354475983000)) (node (lf 3309881) (lf 8191264200311683235902) (lf 3309881) (lf 3309881))) (node (node (lf 10268876937) (lf 9150404799263056248856) (lf 10268876937) (lf 10268876937)) (node (lf 1432179320012783646) (lf 1117015860944044104) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798918) (lf 8560117993903508357140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 1597575) (lf 1008892087766876188) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 8559955857719852957704) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023639) (lf 8781559990880253329434) (lf 2023639) (lf 2023639))) (node (node (lf 85771571798154) (lf 102259413696519) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449485359) (lf 954862082686812212) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7674737322161552801800) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 7674737340853250474026) (lf 3490073) (lf 3490073))) (node (node (lf 117108525703317) (lf 1117012563415990362) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 102261292859450) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 936825693676109836) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 120407060603027) (lf 83569595219992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 136347495727180) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7305604289999667413014) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 9328754732) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 5100863532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 7231817306008113594376) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255903944894) (lf 7453340379872779288612) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1302667) (lf 116553870278663) (lf 1302667) (lf 1302667)) (node (lf 1369121227842879504) (lf 1008905279691817012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641470487) (lf 7231790286609372577804) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227943) (lf 936856480001851440) (lf 3227943) (lf 3227943))) (node (node (lf 84022336846697872777953286) (lf 136348770959460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 1035930175722520634) (lf 12416639157) (lf 12416639157)) (node (lf 14967070927) (lf 8560199054298754662412) (lf 14967070927) (lf 14967070927)) (lf 3391821)) (node (node (lf 86322065875085) (lf 83569998069784) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1008923970986836054) (lf 1613893) (lf 1613893)) (node (lf 2040041) (lf 7674611229068567592982) (lf 2040041) (lf 2040041)) (lf 3539321))) (node (node (node (lf 319495) (lf 954862086109429812) (lf 319495) (lf 319495)) (node (lf 15637717129) (lf 1008926169741606956) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 3547567) (lf 7453313359374526644262) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 117656804573260) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1008906378532159542) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 6272586616372495335436) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244337) (lf 8781532985775163473976) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 83567984345112) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 1035944469373550664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 126459072495778) (lf 6789149498030877360148) (lf 126459072495778) (lf 126459072495778)) (lf 3408215)) (node (node (lf 12819095707) (lf 9150395794262824747036) (lf 12819095707) (lf 12819095707)) (node (lf 116561454579844) (lf 1035951066443448416) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911023) (lf 7453367393773962166294) (lf 16040911023) (lf 16040911023)) (lf 819738704125280280)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1008892084881031196) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 5534689829625983565832) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 100064886882358) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8264979113515059462196) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 8781478916191355863048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3178773) (lf 1071950177184907306) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9150593966940080570422) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 6789167508031340363788) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 8560181070686570725444) (lf 3473723) (lf 3473723))) (node (node (lf 1515673) (lf 837753100688637976) (lf 1515673) (lf 1515673)) (node (lf 12819325103) (lf 126450951569480) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 7305793440084505690132) (lf 128108608643271) (lf 128108608643271)) (lf 3424615))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1116978477548781596) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 675614714117668872) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577650871) (lf 7453232293481722200100) (lf 16577650871) (lf 16577650871))) (node (node (lf 253963) (lf 102263910137914) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1116991671688069172) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 8191291192222633558024) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 8191264189316566958122) (lf 3277083) (lf 3277083))) (node (node (lf 6641530511650192507012) (lf 123154631262304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 1008908577555447866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 7453313345080875483148) (lf 53332690001951) (lf 53332690001951)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 8486457120597125791768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 9150548947436481200212) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 747680004737122326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 119856096297004) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 123151745351724) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 6272631650169745866760) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3187075) (lf 6789167522324991524902) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 117657073008712) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1116991671688265780) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 8191020978444014092300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162411) (lf 1071965570347876400) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279781031942) (lf 136348502524010) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 116553870311496) (lf 16711622839) (lf 16711622839)) (node (lf 8265145767599913156766) (lf 6789077440436839301140) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539277)) (node (node (lf 2080595991) (lf 1116976278525526040) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1035945568885309526) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 891795194289455126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 1368199) (lf 1368199)) (node (lf 127554490237064) (lf 123152416636972) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040730831) (lf 7453250292487068925960) (lf 16040730831) (lf 16040730831)) (node (lf 3227913) (lf 8781478932684030279718) (lf 3227913) (lf 3227913))) (node (node (lf 1187977) (lf 123154631229516) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 1116992771199664182) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255893) (lf 7305604284502109274124) (lf 15101255893) (lf 15101255893)) (node (lf 3375413) (lf 8781541992974418231352) (lf 3375413) (lf 3375413))) (node (node (lf 1261038683667218452) (lf 810731500911099928) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105015911276699) (lf 1008923970718318664) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727339044) (lf 765693303735009300) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 9150621011627589025888) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908945) (lf 8191246163922941165590) (lf 1908945) (lf 1908945)) (lf 83571943997464)))) (node (node (node (node (lf 1106053) (lf 85770967253020) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 666607514862911496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 7231952423892539605018) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 954862082686779444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 8191210127429340741640) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 7674674290458467172394) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 117657073172566) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1035927976967716918) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 7453250294686092181516) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211583) (lf 7674755370644922777670) (lf 3211583) (lf 3211583))) (node (node (lf 50031738724379) (lf 1008889885857742872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564855) (lf 1117009263874179148) (lf 1564855) (lf 1564855)) (node (lf 135805324288199) (lf 7674737328758622568468) (lf 135805324288199) (lf 135805324288199)) (lf 3391851))) (node (node (node (lf 1089541) (lf 100064618266668) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 100060390408236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 7305586267904576503816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016057) (lf 7305676355290286866468) (lf 16712016057) (lf 16712016057))) (node (node (lf 647199) (lf 1008908580441292858) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 954862084163272756) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647124) (lf 5534689831825006821388) (lf 186922681647124) (lf 186922681647124)) (node (lf 3473693) (lf 891813885987192880) (lf 3473693) (lf 3473693))) (node (node (lf 7822230220957885309060) (lf 123154631311456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 8265105217603160948794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913148743045081579550) (lf 7453340366678639755276) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490121)) (node (node (lf 1286173) (lf 963853890255241240) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1008922871877861460) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 7453232285785140805654) (lf 57731273498697) (lf 57731273498697)) (lf 3539315))) (node (node (node (lf 11074117765) (lf 7113900043) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 136347495497772) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 747672308155727880) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 828753594659766310) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 126452897726536) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 837769591081353270) (lf 3691405331) (lf 3691405331)) (node (lf 14430134471) (lf 6272568601973985820684) (lf 14430134471) (lf 14430134471)) (node (lf 3309867) (lf 7305766438277950718008) (lf 3309867) (lf 3309867))) (node (node (lf 118209782145171) (lf 702645109585575960) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 6711509064) (lf 16711622837) (lf 16711622837)) (node (lf 15101321425) (lf 7674521155976508391444) (lf 15101321425) (lf 15101321425)) (lf 3342673)) (node (node (lf 6375596055) (lf 6715425576528734748700) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150469) (lf 1008926170010091610) (lf 55530505150469) (lf 55530505150469)) (node (lf 1648378493627121710) (lf 7231952421693516349462) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 123154362793995))) (node (node (node (lf 40133852274697) (lf 1035926877187244043) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827026571307) (lf 126450951569452) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 882780298319101960) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 9329000524) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1116992771199696950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950549) (lf 8781343810401557757964) (lf 16711950549) (lf 16711950549)) (node (lf 3506485) (lf 8560226100085774745656) (lf 3506485) (lf 3506485))) (node (node (lf 10268893321) (lf 810731502924365848) (lf 10268893321) (lf 10268893321)) (node (lf 104466155454618) (lf 1008926169741606984) (lf 104466155454618) (lf 104466155454618)) (node (lf 65428391796839) (lf 828743699055116308) (lf 65428391796839) (lf 65428391796839)) (lf 3277151)) (node (node (lf 1843359) (lf 837755297430192156) (lf 1843359) (lf 1843359)) (node (lf 56630151012419) (lf 136347495776356) (lf 56630151012419) (lf 56630151012419)) (node (lf 974899) (lf 6272631660065350516762) (lf 974899) (lf 974899)) (lf 954846693215076376)))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 9150566931048665137180) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 7305577260705321746440) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130791) (lf 7453340374375221149722) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 100064618692662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 98962757976116) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 8191237149027105013768) (lf 6107586579) (lf 6107586579)) (node (lf 3293463) (lf 7305793452179133595690) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 1008926172627337306) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 954865381221662778) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 8781415867995595816972) (lf 122060489244874) (lf 122060489244874)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 954846689524023320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 123152013983820) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 8191291198819703324692) (lf 131407143526567) (lf 131407143526567)) (lf 3539307))) (node (node (node (lf 4630585349) (lf 9060286508) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 102259413696556) (lf 1368103) (lf 1368103)) (node (lf 119860392116362) (lf 8781325793804024987656) (lf 119860392116362) (lf 119860392116362)) (node (lf 16510730462) (lf 855774093315014692) (lf 16510730462) (lf 16510730462))) (node (node (lf 1187975) (lf 1116994971229945914) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 9150548929844295155764) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 6272559594774731063308) (lf 14295916693) (lf 14295916693)) (node (lf 3195173) (lf 891817184522125360) (lf 3195173) (lf 3195173))) (node (node (lf 47830836387863) (lf 7114358795) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136281) (lf 1008908577824047162) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101321431) (lf 7453376395475658784780) (lf 15101321431) (lf 15101321431)) (lf 3260747)) (node (node (lf 1279038238836817932) (lf 1008889886126374936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 1621361843598311496) (lf 6789167513528898502678) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 837768496066019380) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 1008922871206674476) (lf 15637880999) (lf 15637880999)) (node (lf 6375989323) (lf 7453232278088559411208) (lf 6375989323) (lf 6375989323)) (node (lf 3350935) (lf 1071947978161651750) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 9329000520) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 100060658991158) (lf 12148170899) (lf 12148170899)) (node (lf 14967038103) (lf 7453160222693544607756) (lf 14967038103) (lf 14967038103)) (node (lf 3506477) (lf 7453367412465659838520) (lf 3506477) (lf 3506477))) (node (node (lf 7896026202252887867526) (lf 702645111867277336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 963886874261880904) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 7453178241490100633620) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 1302679) (lf 8264952078723155656732) (lf 1302679) (lf 1302679)) (node (lf 14228693186) (lf 1117012562409193562) (lf 14228693186) (lf 14228693186)) (node (lf 16040911023) (lf 8191183113528157863958) (lf 16040911023) (lf 16040911023)) (lf 83571943768088))) (node (node (node (lf 9740205143286557491204) (lf 1116991671687872519) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 819754093328646196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1071931485487235080) (lf 1712209) (lf 1712209)) (node (lf 3293453) (lf 7674755353052736733222) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 981901276328181844) (lf 5570224147) (lf 5570224147)) (node (lf 101167217918116) (lf 963870382527004726) (lf 101167217918116) (lf 101167217918116)) (node (lf 136354475983060) (lf 7453223273088327909388) (lf 136354475983060) (lf 136354475983060)) (node (lf 3506487) (lf 7453367415764194721854) (lf 3506487) (lf 3506487))) (node (node (lf 12416393367) (lf 819738700165857304) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1117012562409111624) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 7305739396888977145876) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 1843357) (lf 954848888547246108) (lf 1843357) (lf 1843357)) (node (lf 98531217821732469624815622) (lf 6051162634893771505672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1666396739890462770) (lf 6789149501329412243482) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008889888743620632))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25421e4ff780c602ec34187c90cd601f40028fc28aa7154c29a472b81763fdc0a4468781761a0c34387c90f7219ac39590b907f5110604a8440a17b108424450b383a2022485950bb80c642e6003807ca16f131481f50b586223f4a859c0fb21630c4481f50af8b0642aa856c039013d42ae05d868b21531de43d385d8a14f410436950a581c6117484950a188aa018c1d790a0a147018c850c41b07f9427e07184630afe424a84ec7c90ea2122a801d0030dd71de437582caa13703ac06c468d8d1a02ea84cc0bb0d061f24335807ca12f172421b5095a0821d52849c41d2033018c80c5091851e0b0a847c68301754236150908b8cde1ee4844c6e70595421e1b183869f873f0c12247af8f9a1ebc2ff507f80c641fa842c3630709420e1da8408a103018c040507f807a01e283ec063007e108c03d507b81c60b2a7e9c06320061de43658243001e00147e9500380c619cc34f90029feb3fd4124471b8f4a1c6a83ccff90d593f6600a80bb1fb2194283bc7790dad41d6080907380da07b426f815ca0e3074404490708e4b1ee439247318e3e1cc2838c385033641be38e906d8ef21ac27d9cfb320a541ae34280baa0d3410433d506781f6051a13fc36304fd419624e852b0a21418e045827e8e171f3438550618f4a1b5250cc7570e3e1a024f2c281013626c636b87790cfd257e4af8977156e045c4f2495f92be045408c8a1892bf26c408d895e8ccb19943b0476f8f9a1dba3dfc7c10f7d417e34580ba8eb71f343ad505d85a20bd282dc211205340a47df50598f721b1c7df505784220a1436890558f961b94165505385a20bca828cfbf209f193c361504d86960e92825c04d01d201ac805504981d63ee2348c6910f9619b2823c46f01b14076074901ca07b0b4481e50458f921b3a821c7b90d8d41063dc866ea06b019c81a503f80ca02ec7fb814ea07b0bcc7d683668e131f3c38446558d8e19543d185d4a0770a9c8185039850240de3688fff058d3d9e0278f66a06b00ec03c46798f9619e2806c06d08d64032819c6830d9e02ec0cc82849f3317fc7cc8780a06302ec341864f8c9e40be37182caa05b015c0504fc980da01347e4502b8116019c108901120530a0436290278f961b427facff50d8d40960339010a04702ec04e86830f9219da810c55d09293f260748fc8a03f0a54163501d811e01340504fed809a013c0e5465f8e6202ec32f868c8cb71b0c365864f0cb619ac3978feca0371a1c05d501981761a0c343864f0caa19ac3958fed9fda01f280bc7b90e5540563619010a0271b2c3bc872ea0230844122500f80da3f22806c4e3081d402e0b28082a0130ebc2648402a00f01447a3500580ca038c0b580bb0d061a1c32786550cd61a6c801c0790006051a800c09b058619e47ffc7cb0dc93ff604a8ffb88d203627f9cff301753fe63dc869a9fef1a6c7fac7b90d0d3fce3448f63028d3fc61648fef8cb61baa7f6c00707f93ee604781c91f713fae3e486969fd301e47ddc0bb1f7619aa7f3c2a705953f963d286ae9f9f3f3c3614fe3839e051a7f0c2c31eda090a7efc7c90d853f763e586aa8e4f1f243934fdb81761aac7ecc7cb0d093f1e05d8fc70d1506c604881b09faf04040ad4fd58d3a1e943644fd3828e01e47e8c6971f9f1f243354fcd8f961a427e5c04d1e8d3e663e787ac9e533ca47cc87989f83024c7e04fc982ee020a7e3c2431f8b196c36547978f9a1e5a7e1c6cb0176196c3454fc1856e0a2a7dfc21104853ef616180bb0dc63eee3e486829f73015405041b5812206d2380c5db0c81199e33387009f5b3eb43844fb78442088c30646658cca1f127dac19703753ece3de86f18f9a1bc2266c61707ea13327d8c2d906013ebe7ad80348df71f3c37d4fad8f9e1bba7d5c2db02520c027d4c49b096d0c560a083148f631ec42ff4fa783f603623aec7c10eb91d9e28886618ede19843b384ce9f4b0d747d1c61d0edb171c31c46a78cca1a9a334c6690eda143a3bac51106ce1c463ba877f0e213e8625a850f0eb23e7e3e7876c8cc7133421787690a1e198c3b84f9d8a223e6e2ff87711f331f043d84f978eb21d963e787649f2b0ddc1bc82e505113e4e17a86f70cca1d8425b4f919f1218327c7c2f51f1b1ad4379c7c10de53e2e10380d89f1300bc01885669f0f089c15c82889f0b186c0a084ce9f070adc1434f81856a0a227bfc49909693df600d803107c13dee1bb837b1ef3024c10c82b705113dde1c983769eeb13ac27381109ee70bec082812e9ee3025423883bd08813dbe1a882fe9edb1b0c3e486e29ed71f2438a4f69818a03541044f6780d603bc0c080829ecb1cb47b1c7a50d393d862c785970c193d7e16d82fe9ebb032c06880349eb7086c10e860c9eb301c423884089eaf060c17e812e9eab18dc0c785089e8f01ac0798f469ea711ec06c4f5188da3d3e0f1854e9e9b11542464f4b81de077c0bb82089e9303bc0358f47831a020a7a2c1850a113d0e0ba8f41820204c279fc4890e4e1f243a84439812a0edc21c4f3d88d63cee03883b508153ce603580f1010510e623484389e6f11ac2044f3585720a2a799c21f050d3cc63de87838f9a1e0a797c5e50b553cb621785149e57169c7914f298ac617fa793c10f035d3c9625284a700693c8e10f82b504a93c86295849d0a1d3c7e24283f5084d) (ReplayFast.packedGroup 6 0x302a354c08b1a1235a414880f903720a0c830819a814b077c03681751fad028604080a51c2a396c745808906c60abc10882850da61ee436386c31d7201b40ef817902b6006c07a80a0814b020c04086a918de394c07182a5014a05940ba8ed91ae93d461328eb08dbb1eac36e4eff89c63a9276cd08b20691aa604582a5010602043548211014a05940bc81750cde1ee4369828506c6312c6af8e1b1b523f3c361466f854a19bc36386c3190e36a46c046c380ce1b0a6d4c0e3206902960ef80eb011e01b40ad801b01491b3e07586ab811e0292050c0eb01411aa6075808b054a020c0408c5f1c02018c07181d106c61aac0b281751ad200ec07c80790cd61f2435486cf033606dc58246ab83be01b40ad80f500360d8c0e880e301160a9438b81b703364154355471781d6028e04780a28143023c34e81b701411c5603681df02ee056a365c08901ea04040cd81b91af5020e04180808d870c247df46af85220a3c67f469d811607441b1871503351a5e04586968a633ffc368408380da077c0bb815b003601b40bb80ef0105020604085311ce63b0470f8e9d1bc6104607d81cf082234dc151808904220a4414086d10f961b9438b441181de01ac02684110d5e3b62208c2a300ce0c347df86c90f4a1a740a38169082114c62988e151cb63a2c6e8808903a20d8c1578211062242141424531854a091436186cb1c1e371468b83110ea238e4028806b01de402c298475181be1c76033820d052a3f82365c2a5011608443658da919be0d8c14286d10f961b94148871781be0b1a365c3110422022c03382a50d9633c414890288d970c44108808b00ce0a941b1871c8d870a947298e011a12022c1b180df05221a5e81b8282848b01ac074804d048a1a6c7078dc520160134298c5310d2e1f2437182a50596039c7a38eac8d370a9434d8da903aa0c4436582110116019c0748fbf0d8e1ee43698281051e37ec1318e1b02d21b0a365c06701d23efc36587790d3e051c07b86c39f72357a34dc21101160a941b182850da61ee4363804d01d201ac34d86af8316020a34dc067054a438c7df453183a2019c1889066848b091470042c98ab63d42122cdb701f60744729836301160a9480e81b703361abc3d286d5050a083c717826321c641c2040c2c90a6239cc7608e1f1d3a32546f190e90102059c208408181020914208d0491b15091607d81cf01c6084404482a300ce00ec81a866b0f92193434b86c3206600540a4824508a60e9c1fb84c51e0201c4033869b082219ac2ba87c920291a6e03c803f21063bfa345c75109190206075808102ce3ee46c5408181f6073c071821101120a8c033868b20560a042ba86d30da21b5c3dc87cb0ef219bc34d86850d6240d483f80790102052405d819d1b16391c01b83f108a606dc7ab8f01004600c4205468b81d6038c044808f051e41247238d8b00ae40d4050866b036e1f24354819c8a630b242988e5b1ca6317c7008db701160d8c0e880fb0d16066c0db82a501d62c1436887cb0e2e416a582c08b011e0a14107902d1c5d1a2e071836301160a9435686af0f721e9433786d5050a00140319049218e35a2298c2c9055e14c41888da91ba230e46e2808901c60d8c82b4531855e14c46258e151b52038c0ea8fd302ce41246af4531855e019c044905903a20abc7458dc518de038c7e980eb02ca059c6ba81c90c9e14c4582464f83c6156410442c9a1e2193c3458e5b1ca6317c7008d09054a022c1b180e305220a0c36887cb0dca0a94164505b854a0e1a345c31121de36a2327d0f120b643c4327808903a21a2c72d8e531a120a941b182910506421636887cb0e2e4212345c1d10112019c157868b18f63a2c6e88d2506c6084407d80dd00720a1436986d10f721f2c329869b0d8e1a1400a814f049602ec1d383f7098a15d42298ec921e701c4208468b855e019c044868b20b30d8c108871d850a4164369468b9b8a31bc071853181f60abc03381d10112142c2988eaf03c6156487a854f098a0e240a78ff90e3114c607d82af00ce074404483890e321c743dc87790d361a2c0a78531017543c67398ec11c3e3a7464a8d3705460224837c21101c60a4481c464fa1e6193c82dce011c2a33c47078067055e021c148905a8c9f43cc04481d121e2074404482af0c9e3a2c6e88363042203ec0cf8715a0c20a12327c2af03a241bc07183890c9e1c5287ac06708a611dc23d8ff51d4a160c7594b058a462c12837c1d1011231bc61c8363210a03ec837819ea1e743cc70083111b5143ce04481d121de43c672d8e531b6e3424152836301f60a440cf828320c3418435750ef81120abc1888dd11872371466f80e306c608441489037050943b63bc871ca1d7038c0b58fd2a0db41b436550e99ce63b0464a8de31db20a8c071816b21cf073c872c30d1fa5438e8718db70616399a871c3110612376a3a1c71f0e85438633b90df8f921aa286ec08701be0a54021809aa1b701ac04150d983be036286bc0e705953cd60498f34a1ab014c79c50d3851e3ef2868c06704891a2634480baa19f01347a450cd88da036234ac7a50d29432e0318fe8a193022c81f50c782ce01e2862c7270cd5427605d909d0d05430e7ee8728a0a3018c82850c1854a40c284bc3af212d3fd67fa80baa17f0aa47df50b98e521cee3e5873a887b)) (q (ReplayFast.packedGroup 6 0x74404482a300ce40c41f9c03901be0a8c84583f300f90b060db81b9058235d238ec0ef02ee0fb61f68e390d37014486d43ed81be0a8c38e43359d3a0cb46e283070112074407d833518de00e406f82a31fa6059c0b28d7507da09243e586c91f8a387c7b18673029e01f426285010a0e130431b8ea108463ac21f6c30701be0a8c0e8808901f60cd4637803907da083471c857504ca3ac42bd857f1d663a9423c90891ff2053c262840e87db019c12186c91f8a3d8c339905f029e114c262807d0cb20fc41d384091d490cd615182630ea238e2160c1011b290a1634b8211054609140408307050a33c414882810da6410c783428584220a8c19a828505020d8c1488d36848b1a5c04083070822091434b80810d36383c63782a301c6378c0ef806d1d3a07440448307209235d407c83ed042a084c1068e3900ae1c5c0db82c102da0d2c74a4e1f8ab2157475784591d590fce229857507e63a94271840e858300ec07c80eb01c63a740e880890546023c04b80671b5219ac336867321be3f7c3bf8fcd1fde06741248453023e036424d82c11c3e1b6414d82c29c3f3e7c32e850f0afa116475885ed1d590fb68248d750076038c151806704861b147e2867320be114c03e8651074e0fb436a8ea49bc73a740e883071b8a3f4c0b390491ae91a6e34b824501020844151830701d61a6c78386c5204e0a041478e47160b015c35546d589c6102234dc30704220a8c78386c51fbe409c371828506c641ec62542458d2e0204183824508233b0470a8e8b05560d8c1088285066b1b4c8218242865b0cb43028334848b013407484111d3a403c1224411809a03a480786970d36378c2088e1e8d2f38047398e531cb60d8c15586d51a120a4406f86968dab39cc7298081060e38040e883630daa2c140e48d68960b38041b181d11e561b5607582ab160a1b5438d83849e57380407c82ab06c606dc83847d1854240e23e7c08720011f360338fc28f97019c7fa47c9809e436a3e0c08d21491ee6151909e8f6f0a8c828465b80d2196a13fc08b04fd1ed607290bc8f67023484b47b1855e42ca3d5c45f20111ea622b90a28f4f021c85647a1855240aa03ec06300f901e6031807880ff018c03f407b80c601ea0cdc0890335090e0338242813f021c04f428181160a020cec0890339067e044819e87ff01a41ff43fd80d20ff204dc087013510d6046843487f701a41fd440380d2100a200c0690801091e03382468497019c125424980ce09220a7c065029d05260328148829701940a5414d80ca05320a3c065028d10ce0468432813b021c04e428581160a1221bc08d086d0a0e04582828f371f043d8478f8f821e3a3b4c7c10ed11cce3e087328d4b1f0435247858f821e123a3c7cd0e8d1ace3e686b28ca71ee432946c18f721b02349c7b90d251dfe3e4908e8c9b1f2432647398f921e82390c7c90e71076e39081da8e271c8438946f98e421be2370c7210dc11aee39086ba8ed71dfc3b547618efe1d823a6c77f0e991cde3bf87368d731dfc35c47958f561e6a3a5c7ab0e951cd63d587348f0f1eac3c3465d8f9e19723c6c7cf0f291c7e3e7878c8c971c7c32547a58e3e1ea23c9c71f0f251dee38f877a8eaf1c7c3ab47798ef21e9a3c8c7790f211c1e3bc87068eef1e943bb47058f4a1c12328c7cb0ca11c8e3e587228d7f1f2c35f464b8fa2192a2ffc7b70bfd1eb63da85fe8d7b1ecc2ff465d8f5a17fa0edc6bd03b5005632e80148cb3196400a46578cae0052329c6530029194632880148c9b193400a4f2786c6074415583849e470adc1c982869e0f019c85f4f0181f601947f14d9585fa016c0c1812e9b17024c7c34c9581263e024f2c0931f051b5e02d8f728da301c479b46cb80de3caa21dc095087510fe04a843e84ab01bc12a428781260a1a144c09305110a2e049828a8d8f024c799428d81260a32205c0710815056e036815a82c301b40b0416380da058a053c08f014d057e036815e82bb01b40ae46c381223c9a0d7c091035d06b604881ac836702440d9440d80e21032207c071081d102603884088d530ef47ac469d80a63d22342c06f1e451a0e02681c90e2d0fde02680e921b502ee15f904681430a84041c08b2071020604080831ce63a741088e1f01123b0415180a51b16028469b80df052201040dc89e4814305ec0528d8b1c3e3f2464a8ec103be3a740368161014200ec07180f904220224151806709c6137c78080bb1e0d02860e984df1e0d020e040808301420fdc70a8e5b1d16349404481d1055e0d8c10882850da61b5c3dc87790d8e1ac436186cb1d7219be03681df02f2056a1fbc2a5014a0fdc6ba8e0f1ca631bc071866f02ca3b62337ce5318de074404480a51aea077c152806d02c219bc1068e390d0605b474a84e309be3a94757909f1ea11a0e7298c6f01c60a9476c466f81c6019c0e88089007603e415284e309be3a9475780bb88c602ec7e186830d0a1f243e5866b0ca201f41f7801487ef0a9404583f71c02312c8378cf087ef022c05281df054a01b40e883630d52084414286d30f720fdc0ad816502f219ba1fbc2a501160d8c10882850da21f2c34286d30f721b1c329806703a200c407a869d1eae038c05d901108a615d46ca81b9007600541fb840b1a7d36562ba8453199600e400a83f7081636527abcc210372) (ReplayFast.packedGroup 6 0x574018810121e635d475281b908ae118c0ce8ead1d5e142c1644c4b98963abc2318efe989713ac752845708ca15fc7568eb30bda3ac2341cc6f007201e43368fcd1d2a0c1c0ad80a501ea35d40dc811d05e21a0c71c423780e6020c7078697030208da2eac2a30af6175211bce9518de08dc3674b05857e3d4a3a8c4771ee51a0e17583071ea108de0448067006e015402b805900f235d471c8ea10cda03e410682f11f9a1afc3288121079a08da0c0c69700e63a5470780ef0d06345c3a88b0503011d4601b804f00a235d471c80f903720a5417882ed81360474349867a830301cc3418d1701061a5c74a8e0f01020dfc1fc8177030237141768d748afb0c347808fd504910fe607790da85db01040dc80f905460c3478087510d321a7c71c8fcd1fba3f14133811d023e06740cd824304923ac4176849b06ca08542be83f88d0703bc04080830d2e01cc70782a3009a0b043418b05839e0282341c1e10d0635d407c804d011e03bc044806706fe2c141218249000a0854109820d1c72312c8358fcd1fba1c5c13381b71d6206740cd811f0afa0d9424d83f8989701ac22980d9057e099c759857b1d612c1607786c91ec6051c05042c1809a03bc74a830d0143403c6e2407381060844050869700e633c470d82c102ca03ac8248d5f02da3b0462547a185463b62160c07319e21a5c1608c4b0f4236546fd42c181d6386c3418d5f05822c146fd4f7389d6103a7acc3b509b611dc2044f379f863c1a69bc2931a6d36a616883649b03112404e40839c02020c7294d6988d612526a2c4251ead314e01983e28fa313240a7465781b20afc76a43f98e2617fa0c1c4df02c105d634a865682730ed4879407380e60fe4071808304220a8404081390fa205940ba81831f760a4401c8d688fa30784071821100ce0a840458f2b0fa20e8c697816b19be0294080830702ba41cc78384e31a8a3f1479b8d3e8fa3084479580e30f4233fc02d83a31f7602941948321060e3c1c7e2867300f200fc69d86d387720c6e26083e4827301cc1fc8083063605940c781390da60a440bd8fba8da7059410882a105021b4c8208c528637020403983f9010608447958ccb0fa20c1c7838fc50ce636a46c081670636337a3e8c08304220fe40408f2b00e61f441d18d809e57038c7df4d81999605b469747d18102020c1d181e101c6084404587d11ee60a447dd815b00363caa09cc211054204e474e8fbb1b020a446d490a705013d5e845807c9ea3056c73fc02f047901ce1fc8073010136de7ad823c994b410403e4c539b5205ec6aa40739b2a0e8c039826a8f43038c150828f1b6d1abe32e86ee87f3020c04083f90f421aba050c29101be0282357c16518a6036c07380df1816350c86a8d3b0d5e1a6c6978cff05823d9c66546af84220a8413186af19fe0a0402586d30d8208d42b582691a8d314e1088c531f7e302a629cc531f02099c1508e7f0522351c697904f0422090c7c3830d19bd314e1318f808f430fe404080eb2096314a345c77f0d150fe6041808107f2036c06f87a1181632941318051201e3eea652c0df04220a843578cff05021b4c8218243060e0e8c6978fbb0582029466547a187f2036c04087a118a72c1462990491841314e62982c10746321a3d0c0db031a3b0232cc6270c7d0fe604180811ea2084403382a101163ee460582910f420a042ba86d320ee3fe4821867f04860c1c7ab80a51872073c07d814920be13141fc8453194a43cc1d383b50cb2011464d4f5798163d5c7ac8c209f871b2438283429f733ee47c04f8781de01ac0f082111f0d3efe14880a09f7734bc74e8cde9f73098c077806b03c20844150808b04ce1f441488d2f1a8e3a7466f82cb0dce410c7c3c243204a0c1c2bd857f0e2a352469f80291f070afc23c80d89f0308447b9c08b066a1f441488cfe9eb3010404d4f518106433c73f828f1b2a314a79bc1d31e67118c82f4f2b805e0424180823c9d83013486d4e9d861a3c1c7ea8f009cff08440504e738ed61eb2723cfeb1e0138be84580789c3f410403c4de3876a0f926dbc20f007a35a614090a700f11f3e14882a101161f3c00287d09a6f010c107809b13620a02041c0811a6e342406f82910542020c6b481b900821f3a041cd0901be0a4415083a31cce3d9c62f80390106059403c82839fe219ca041c0831c5e016c0f0803900c6037c14882a101160b0c3e786e70dca1b8c0db90410cf2409c03c807d013e0a0c0b581931b6e1dfc0808f4302ba12042778e7f01e608221ddcfd100f1020e06f82910542020a1dcc3bb077218326cac0eb160934de8678c5f0d2e34dc8248d689a6f399c01d816d01c6423403c471d85420b2a34bc3a301011046313853f0c7d0cd6150828f0107083c04142c185420a3c0238245841e0bc414082330d821b4a040c081060e1a5c1228410850b0a8c06f8043052a1f3a122c0810d2e0a1470782451a2e0cd406f82a3060e1c7482782c087e703cc24a42c19d3a345c19a8c6f05823a540ef82a3060e090c124820b041a38e41f98d7502ea040402d815d0c5e0cbc17d823c87e7037c0e880890546019c0b683f31f7636a2160c03901be074404482a300ce34dc3628fc50cf219cc82f807d08a6365471c82c1013a120475680f31c3e12526cac0df1fbe1b8c151901e9a6f0a8c183824901be))) (q (q (ReplayFast.packedGroup 6 0x12a41b450358ac615c2819c4450886331a816c5610aca2c4a815c0f301d633326b6c2a3054e35b2814c039088a02724d8c291013626c4831501f8b4e095280ad095091540462e485d6a01b024c15b80d8a017038c03c500981ee03ec65c4c3f987e172461c472b80ca1caa800c0f70372073c0cd907902913ffe02f80349feb0a84161853120c50a06150820f051e0a027f1c4650af20ff27f0c1e5020e058a7ebc4db1fa711dc207492388e2248a7dfc37113c93e2e1c682e106e93e062b0856e99e7126425b471f8e3e1e024a4c125060124f60948353060124ce2548520826f040c0d64133826e006c0994923877a102a28bc56d0f0a1e621f4c517089d0f7e1ef801f07d1245607686aa920f1be417948d985b60dea45ec75b0f0615b42fc84b490ef128c261482986a60c123ecc62f09d91d4e3ca85ce8a3b1e3436c45178f1a1d121b4c1a90a41080e391875283fb128c28f41f383e63efc3b941f3811202340fe849703e6145449141f391b224cc28b81fd0c0618fc2f085e30c861f640428089011a021c04584ad095212bc879891503e607847a880d919e633bc10184c902ba33520f9c4af0c0618fc2f085e30c8614740f381f3035a0dc47a88d1683fb236449985170fb20214044808d03fa241c43b88291f02248c1b481f30c890da61bf88771052236449985170112022c29081a9117a3f4c1b441f38bc617840f948f38bc6036242ac5e30bc23e2a0fec8f311b224cc28b88550c7e17842f187d9010a07ce0fe81f301b12156302885511e720a443bc089010e23cc4a44855810e022c4a4893d10aa1e7c370829b045208bc43b812b06053f4e7df870e8a2f022404685290a7a14fc4918915093a145a7e8c74b0ee53f26168836a91e71e7c35d81bc91b3023404389490f3a23cc3a6844d090a23627e3c21905113f0e046808b1f713efe3ca89489f7711b424980d892930234045893d12923ee62b185ce9f0f0d7431c4f81893614527b9c0670e5e405c7e2901b001643427a9c08d08c21dfa7a8c08f21353cce1da84089dff01640514ef58cf21ca2693c0e501ba038c6934ee9875e107476ac3fd218a01f264bc47703ba139c752851903fa153a619cc971866076461e4c9783aa075c64b4ed383c603cc8664ed1807e038c211807c9d93417c87683849d8b35242c18d3e9d83041c38a4eb98952147a757c1e5020e06b2752c5190d853a762a78e418c4e19020a3c30b028d389e0ea8311028d14e625485390a3d389626f81629c2b040c0ee81c30359365607080450892027a6bdc1ad0362043c28f4d758112019c15781d11f8d16762ce85a30c19357e0b2907287830f041df860c9a6f1cc41fd4c6f9f9e4342625c46b08152c163cd87710a1d1b4e2a086978bc218fa341c20d20fe195e7e782428cab389c2c18e248c9b116c22b8ef51dd2164c205457d8c4e14fc32143f980721084224807b07db41a404e43c98cea1d5c247439180da4362194c0dd007201e2160c0d7092909161b181d1033502861c880d8810707bc582408187520fea039c0810d2e01cc72d8e151d163ae403382a90112020c0b280a118f605ac0b68dd11af6078482480a502023494183907302ba03747838ed309c63f140e98f331d91028675c8e5b0142036c0b28e8b0552412c12240a19d16412c6928e5b055202840b283f8810701cc70a8e5b0d2e3ae4040808318f63a2c74e8dd105520b0406d80ad01ca03747688d25011e02ec76a83291d92160c1904329811e02ec76a8e8b055240342ba83218caa4092160c21101120aa403382c11a4a00e403c866b0cda3f7c82286791f9a3c1c1408307052602947208d7b01f206e4326811f013a0e9c25883c91d8a017c1f042c183d601b41548067011e03ac160857506423b4c58287511daa160c764432181d6023c04481d30642114c233865686431dfc3358079007641246bd42c1855240947e290490ce635ec01d8078817707ac03680ba8303138c0ae80310811020e07780731d16396c15486971d72385474e8dd102ee060404182459a4a038476890d51d8a01147b390db1af601447208293048906060398e8b0d2e3ae472d8e151d3a37440bb80ef0552020c69290db0143013c0288d7b1c8206e469b408380e63a2c34b8eb91cb6385474e8fc91ba101ce34b80810106019c15180731c1e3a5404480a102ca060463780e302d605b46e28d7503c2412405281011a2e0c1c194832102ba41cc01c84e31d5e3a940e9846320be1dfc7e2866b048601f410684171c723a8402d86d28303412c68b80ef02ca3a540c08dc507da03bc0b283070e2a08de00d90da830305a47b38d748143020c34b80731d2a383c151808103c2060406d80df01c6345c637808f009a0b04050806b1e0215f434f8fc50486083471c82671d6215ec2bf8eb31f063a920c0c08103c2020c34b80731d2a383c151818118de439c6e282371a2e312c0e98eaf02f63a5463782a321ce3714341801b20e51a0e74a8c6f007201e43368fcd0cd63f7c15190e71b8a1a0c121820b001e083471c8d5f20ea35d26afcc6f007206e408e82eb0479312e74a8c6f007201e43358fdf0546439c6e281e10112019c3bf817b1abe006c0ae815b18960c1c1244d5f80ce0a8c0448e9518de00e403c866b0efe114c7ef90df21ce37140f086830486092400785751896) (ReplayFast.packedGroup 6 0xdfc380c6250e0121ae1bf8640908f031c281884710b5217e3c2870c90bb176c2f8484791fa243449d80cb017a023c01680190126238c1f08495090a0f3c7518d3d05223b1a411c6210ed9206e66d8d2b061a341a409c81319c2110c66d4813888a111c6f44539819200ac12a85390fef187c31c4539819200ac2e282548a07133c7d143e7818e133c7d188a4818f133c06386490a060f9c40988990a7242cc44a4539832e023c0498091114209ec4358ce687cf421426780c70c920f9c281881b0a0621a4411827b0a721fdc45848238192023c0158091213623dc04c884719d514e648f819710b90f9e84284cf018e192428188230a72217c49b827b011e00b400c8093125e0f9c47783d50132344a42fc4cf210a42cc458885f213609ec3fb48b18126024447588b111ee09ec70348b1867e08143f9485f8192023c015809110bd14e6064808f0056024448190b311ca23fc04c81970a71211e447863304aa170c67a4823899e421440dc8272166206c411882b01920254049802b04f610bc74a8dc50c660c3475888471ca51fde064808f012600ac04c87f71a1d223e6758cd5061a339242fc0990a7314e466a8633061a33d44238ce490bb0324049802b012209ec7038da10c660c347098dfd108f170c12a47f799ae0c3468182550c66170c68e450383fe22643fb81f90a0520e63d688358ec212d2281c1ff11320b4c30a8631011e02440e58113125e24dc48185630a06423c48f849b096e1ffe3b087ac8fef07fc0478091039607e409587ff067e21cc00c8093005624bc11e822f1c6609ec49b40c7a12e20e426780c70fee0cfc10287e08fef2174405864910a6211c29c81972166213a29cc095011e00b400c809119d6386c22383e11c2d031e41c84cf210a14e4434884f01221f8419f885d1016065c6d18141109a13bc06380bd041114e627c9096899f42141ae891b099e1fdc41c8351106a0d6c3f082d3067214e4425885f218d14e642e8869109e0d4441a835b0fc202444058539022a065c6a58141109a1924277885290bf0254048849709361494427485d83fe425a40fc7870de91fde267883c8fdb0b3c08a82f48fd30b3c17a4539805200641ad8351025d133e1ae891b210a1fa4443861506720254014801901260d6c1a887ed10be0b3c3fb812f102a045417a86ef0dee1d943b08649116e14e44588869116a13bc4598141093a133c6a68d550a1a356a29cc095096e33cc24d88b30a7222d23fbc1ff20f11fa61ae891b210a023c049809106a21fa41d181ff0fee41ec6e4835107461fdc0648095011e0214049802b103e223c42e8ce3052a335c1888d0299c736f41888e4c90bb097c12a825d10b9223e04780931d0a0a54688485d8aea07441c0888f1a2e335c6868d1d180601943e080e31a2a169c42e8d1e911f15d414a80431b7a31a47468e8b00ca03747748e890b4e3a3c42ec4612155207e1a883a30fee032404a808f012600ac85c8e351c5636ac67c8e391c6207441c0825f04aa097403280df1c7615d462787c11c6e169c71e880f9ea640ba3fbc08f003200ac3fb83631a4608f467d47f7803200ac40f47e986a20d6c19c9085003200ac1d1880f0fd21fdc40fcce9047a338a3fbc029003204bc047819706c61fdc66282911af11fa61d18029003204bc0478093103e21743f48115197e21ae04c888e903f00a400c812f011e024c0488dc9032e38fc3fb8cbf052a207a3fbc7f710d21fec08a886a903f207c6b98d610622095c6b24dc999ce36847028e0906220a546fe82571bed203e04780930122204c40782d31b9243c41b58ce71c0a1c3414a86f320a537263ee80c7017a08242be882102823724878c27b1055372605e8095012602446e2864f0a46372428688229ab7023c0488cb90522356a71fc08f012634340dc8d6e9a470a4c1478d2291d7206c0cb88ea99d3023c0488293051e33a267dccfb052238fa877c5630add42ce04a80910a7a148a84dd09b105538ae71a8dab062238aa6fcc56304f617326a8c42f0a1d21a604a80912159207e6fc83a31aa11fde40f88690fca046c3fb4869822e0454434481f8fba203c08c881e9bf335341b18d4a862b186c18a491b918237e48598831032e24a445282d306720254048908f0a46149448d8529092e128c4868f9710120d4c442811b05ea1bdc3b08cf29f2f186c0a08117099e3e5c25b50b3914a0b4c42d8339012a023c014801901220d6c1a888850396044c09a82f50dea1e5485990e9928e23f44a890e78ac609ec871c42f0b9d436624d90c782323e4a85fc2f5217b1be43b14df986a2221485e885b19c608bc4a34ce3811e024c0488ce31bee0a446fc50bd86a242e600c802b047942ce49490ad89461492853c27b085e383a2c6c58d0c19429613d836b0b9a428e3ca870ea13f1e1c2b64ee988ba3ba284dc1971249425e32488528dfb1c2c37e47078e0e19ca333c6670f8d423e04a8091211b12a42925089807201ec83487a6a10b00a4063908382f6056a83dc649113141e632488b6a0eb016435550718e120d92112c225044e1832837c08b0542417a833c45d075e100c85c8436a0c311841d785830805416e046845f0efd416615781d9203508ce1068232a0af079c1b881aca0ab078c06c50519b0610846be504b88f2103a81cc219050d3afe1d18ebea06f)) (q (ReplayFast.packedGroup 6 0x120c7d285550efa1a940b981851b7d03fe037806b18b2324462d40fd85460184835905f122219447e285850b0203f407f82430cba04ec3dd8635100d16be2418e131c3616bc71b8e39082e3e9464885ef1a7b062406680bf00de39dc10481c91d8e06dc1428d3c9c733e940c4850700e217bc78c84dd074617a43204e379c2616bc2418e37082e099403885ef1c9538de70d8fa51c2632442d784831c6e384c13285ae9c6f17bc7244e31855e42d2715ce311f4a324471584171c6b335478a4e318846107471845af9c36384c24185af1c56108c718cfa500e2324466a8f0a9c5701c4710ccd51e3516be24180d1017e105c20e85af092a3c522d7ce1b1c263e9464845ad8b5e18042d64e1b8906034405f80711c3612546cb4e1b8906009c00b841719aa0f8c6c94e138906034405f8e13092a360a709c483030a38267d280710a12130466a8dde9c0f381c21184171dd9381e76e841d1dc9377e7758dc9882e3b82243c00d0805120e7d2807100d619f42418c851a22121c6bf84c11e89121e24180710cfa01ac642806d1bb201bc7328485090e059c07b8dc90cd619b47f586791c4e3b5c6ef8d2d1bfb02fc00b86aa9bbf01ac0388c850076009404e87a7037238647df8e9305223ada6e4c06b00e2321401d806d1bb2059c03c4483831e120c624cfa50a0d120e62484210cfa120c24384c51b9205946ef80cd017e01c4037806d004e005c10481c307460f8c6f28e751dfa1ec47104ddf9b92059462484210cfa3e94038806d1bfa059c6f28509097a377a6fec67d1b9205947d280711b3213542848ddf804e005c1f184c29b93063c7d28dbf8c92201a624c18f189136ae1518c78989301c433e806b00de31740368c370906121c7d280cd017e141c26282090746324c0ea8311055e1ec462481c50386302460f808701ee40fa6c7c20d122119f633e806b0832106c2098d65194132460c484c10a1119f6209841b0906121424380d1019a01ac0118d651906327c7aa8d8f0a9e131426e8c91188e17a433e8640992301ac0368c3500de316c0308089039e1ec4648863d19460ac48574d8f80d6327c7d284a30986062428384c51b1e14946d1c0d1004e10ea6c7c50b00d601bc62d851b19360ebc219873d202e41842f48ca29af30ebc2194d73845e15ca6b2c027002e0f8a6adc72b0faa13c43e94d559a2232126a6c07100d6309c20c8c1e9a97004c0028ed49a4715842b64d118836108476e4d0d80da01ac641816918691fce21081670fe530760388c1d083610846c74c1d80e201ac60f8413183904ee09e813b1fb133ee335872707f533d6311834f869e18e2675c61d0c711abe35782f28a07140c7c04ce984963f540a74ce382da059c6ee4cd5817e034424a4ca58c422ace1ae876c942b01bc035827093c3322c6ef81671b09203631186388d231a4403c47e3901a1f8a4d8d0bd20b926b640187ef07ea1fe24adc35f1f45133630b8e7309992496037806d123f0e5c196491b823233ca48bc6710e5a106c1fd800700f5244615187cc921305ac872465b8cb64342483c1e509c605f40ae48c181c2074c0dc850d1b02438446048ff841a23f615890d091ef1224475cca50ea923a623c840a918303e40dc819c8d6318a432045198a3206d233ec3930a8a06d20cdc363052219f40cd8003001e230233ec6b11fca41dc33e827f000a026a472c50d033d230615089b09177073c07d814e916f01940eb905e916b0f1430648b383aa053a190c5830b920c82458c475078a10ea457c7950ee5219e3c686ee8ad31bbc37c865d0f8e15a431a481d903a219c4ad81191429219e08a811b135920764b989e1022e2aca3f1c7db0fea046c3f1480d90ce203408c881c90cf045c08a8866913301b40ae802901b1223e2ed88878c4a18fa434c4a10c5e183242ec3d310b7158c2b645f58bea17dc7c9484f86923ec2425c629072e190a423c4a90a3e248c276483d87a216ec2b6483183c24032259c5f9096615c2415c5b70ac215b422588218e9a1e2228bc5630a2e172a40dc5630f021e342e5481580b21c5a405cee7191e105c777480598b2398c20b8e648fbb393c73385c91cdd14e62b1856f0a07241c3c540cb98de01f2063c7dd00560324063825510ba032c05e8804818f133c06385031182221c41e90850a7120162ed86250c7e1fee2ad84948fc33a6c69a82911d791f7626780c70a062304443883d210a032401585c304aa14e683c88ad1176023c016801903fe205445783e301320f4440d43e78b92397a063d08507ce211c0ff80c709e614e4426880b012a00a400c809109ee13f4098884b0fc2126408b81411f2e352c6aa85290a1a148c4274539899e13cc0ff90850a722084415827b017a00a400c809309ee13f409887dd21b605046a68dbf02da30b23f9c16d1bad14e6267853909e642143fd81970122023c4478099012613f447b88e90fe609ec0a08da08ff720c43fd827b09e602540488925122e21a42918525121214a424b8f9709fa2012418c37f0c3a156432147fb89e60b4c1b2870d0eba42cc48884f709fa23fc3fd811719e5031e42381ff018e216c41888fd0132226413d89509133023c049809119ce065c8598928908f0f9c16980c7099e421404a80930a06216c4238869125223f44a8827b085e371474a830b06ca1c3c3ca90e8912b) (ReplayFast.packedGroup 6 0x30dc0c485591952075c26584c708b2084c27b822c8427201c3e9807100d6084c6b28c98842701ac0388ca701fa01b461b80f700de31740308049083e18d43dd8c7904260a8c073901b1fe6194c18783ad0cb90c8602488c0848315740b9422d8fea01c40358027002e1fc41f083cf193105ce0358071190a05cc0c4c07100d60d6c6424173898a0d7428340fd81a202fc116849501f903fe25084c281fb03f46b2807100d603fc6428c830826322207fcd6501fa03fc038806b02763264653841f195504ee2af8ca1082632c207fc13b0a5201b407e806b1aca09040c480cd045a02fc1d18c33041207240e181b700e201bc31b8f550a0e12fc276860506ee099419084630faa1f5c0b980ff082631823ebcc0d0826301a3eacc77082631f20b9c08700c20a8c06f81731f790c86038806f00d6317463c8c09050a3142116c0fd1aca04ec038806d00d601842a8822d0642326461b8c1f0aba075c653904908b2302404380e1089231e4151868a864301ac3ea855d0abe0c8464e47d58aba10541d4841308c601ac03082410efa32c40eb84c92092303463e87d50e62100c2c185e919651f5604382a301be1a323bec06d00d630d42c0c4131875157e20c8580848301ac60e8c22845b03f46b2807100de01ac62e8c5b0826105463085ef18c903f6038806f01fa0904210822d05fa39ea116c2410846108407e80710abe08b4108820d0efa17bc1328e4a8efb033c038802505123aa22afc2410842157a1f7c66b00f108b61208423084203f4038822d05fa3c6a116c241084203f403882fd1d96090421080fd0459027e14a809e845b033c05f8071002e00942f785e91b460a243558f171e3a3a9c1168d40848303f46b2807105fa3c2c2128f0f00e201bc73a80cf017e005c01285e91b463b0c14486ab1e223c2474f8d39042208b62e48f2a81fb090411683ef01fa170c4d640fd9aca105c20d824100da03f42f78de881fb01dc11683ef04821df431b85070836105c09d84631aca01bc0eb84c90faa09942ae8e771c923b1c10680fc8efb106c2afcd6501a202fc03890211bbd0fbe6b2841708360fbc0b28189045a105c6b2813b00de01b46eb8e630abe3ad2116c41b082e359406880bf00e20fbc116818909ea12546ef43ef9b260bf62ae8cd4845b090420d84171aca17bc77082fd1a7a08b217ec41b082e35940378e771dc21314011801709de04c409a82fd1c92083409d841b082e35940368de903ae3b8431b806f1cee118c0e181c91c46349c763808901fb03f41f789108483107420d84171aca034405f90211e2903f615180e3083a018426e901b02ca01d480b80fd0806003c120903e8d4b08341214665838a028a2d7cc191afe106c6c1458d8cca12d22afc46300c2075c26487d509bb038c151877f0e5619ac001807889ab08443e643b3903e15ca18dc2a9204908560ea90b4802300442014173819e01ac012828702e62ffc1478c0282e70a4414a8c4e827705cc09d807100d6009c00b82150766155c65485ef196a105418d43b3842a04ec0358027002e0ecc26a8caf08260c6e18d8c9e89ab15640b943219942115c03584d518d60aa42f48da319460c8464d44d5819e00941444483995a111c60643b3842a01ac03881730ab232a210ac17300e2085421084170aba156478c421582e604ec2ac8027002e085420d831b04571574789421580e2009c00b831b1e1905ce09d84831f4a24e410a822b12620fd42dc8611122618d43de875b02e6106c20b84d51c1213c41d944d5927216e464884d504ca17bc69e8e4889ab324471a41738906085411589311f4a24e42dc813b00d605cc26a84dc82e7120c7d28939045624c42dc86110c6a1f14353813b0abe06240b987fc8abf120c7d28939045624c42dc86110c6a1ef43ad8215027601bc0358c590b06323c2f68c890826320c26083b389762402115c13b090608542e183b31f4a24e403584d504561376650841319aa32c226ac93900d632441158c8c876701c401380170836170c715831b1c0d08b61328e48842b085409d8071045a0ecc2d984251c56381a1d9c22d042a120c496807107663c3c2108e2087673e9449c85c3126218442b086350f7a1e0c41e88ec845b0854241807100d6326449683d111d908567d2813b1e8a130409dc071004e005c09d82151b2e0f8c60e421580e204ec6cc855719a904ee09d8483042a335411643b18b8624c2116c41b00de01b46ab8d831ad60e8c1a58d8d0622225a10ac13b083615642ae8d9e82773e941d9806b184a120c09d84f512720854613822b8b7624b210ac48300d630941d9813b09ea30642788f548277131426a84dd0ab201ac0368c0f183201843eb87fd127233546118d4d08ae106410a855f0b1a417c7f783b107de305c1328c110fae01841a583510586225c437822b045a04ea1d8c7d7076224c22c6c06b01ce305a2afc06d00d6303c0ea83a318350ec6035821500de304c0368c0f00c216bc1d88c29059a16321d9c06b184a157c2ac8c48842b01ac0378c130546305a109c215042619721d8d01b202e100c00883b3076240fc18985848b5f160c158901b202e100c00883b3076240fc189830f0b0b18d432e87ba8abf01ac0c78c188aab0f1c2af856d1259120e0358551090616bc2aa8cd5184515562a885548b03105464e45558b5e)))) (q (q (q (ReplayFast.packedGroup 6 0xedc1e185210dbe1c5c0e384c30f421c5c11e87d68ff341d405386ab003a007c02b87f9087e10ec06b82890fad0dee0d485210c160dea3ebc51d0112022c3eb87f5038a37da3fac7f511aa0f3c48247f5845e1fd23ebc089011a021c045844f1c161d143a781a90e121b8441987d689d314740468087011613a2419c08901163f223fcc01f00aa21dc21f46df8186031432ac289006610ea274c857127e08bc14d86df0e9a113c1e888dc878b0f14274808b011a021c68b80eb010e022c0468d170112383c0e280a689d30f141ac84e901860a2400e803301d30864062808d010e03a425f80ef04de170c2f481f308163b12074c0c5011202340748717038a380413785c30bd207cc205865489d30d641e2800b0162023404387f9097e3494419821909d208f41448d4700a2017c15c8c0b1a763524768857b18dd20ce043808d011233c40f484bf010a13a4137806b100e17c4405c46d0ff5201e23d82b901b113a60448087011a33c40f485c30bd207cc76280711fa611dc274900d0c811fe605386ab003a0a3414482b7057207141bb86050c810f16054800101620224043808b08e610ec21e8033003e0edc1e283bd0a361fe46738e0b1c1a1aac48a80e91c22381462184131ead1fe6044808706b20a3414480c3056e0ae4355837719ee33bc67286050b63160c2d881f28feb0f5442447e38c0a0dd23ebc087011622e441d87d5845e0a6a28ec8f1010e022c422822f11ea0a6c28e8fc28fa70b8419747a190f621d47e1879d0e9a02340438865089e20cc045879f0dc21e842b5829a8f4321d443d8fc30f321e142b188650ada0f44431477d872e1ac23bdc37f0d611cd6071865a8d0709247e7807881db03b4053465b9a96196a33ec545126519965df863787aa2ea228cc10f0a31163610682af0485157e25185208a670ed436844c78756110c21944818b2623a21acc21f19290c4e15783090f950bf60b680788097012c20f856b07b90a161ac8638845b00ec805422b842e095207ec05321b501de2c188fc80c301dc0308027002e0bf41f180fc81ff19ec360823481fb01b43be8417083637a203bc0611aca03fc20b841b00ee156411581d7045901de03b806101fe105c20d841d1aca0bf478a863701fa059c18984c6845b154407e80ff02ce018420e8417062603dc23184c904261fe424086a109e61fd43bd88070a660a142af413b882632ba07fc0fd00c201dc1898d6501fe044c09d84ef03fe08b209dc13b00d6141426184a30aba15642c68413193e1324487841301a202fc0358027002e239c2208c9b088a14343eb8665188d16362ac80d1019a01ac0138023195e3274264890f11ce1104656850d088e31343eb81c5035d03fe09d80ff0a0d04ee035863705fa04ea07fc0ff1f4a142207fc11301fd157e31a86150afa0e5c3f345558a7e223a265c49b0969131e6df87fc897f021c0468d0886270d6c03b42858936163203bc0fd00ee01ac030806d050a30c420d82fd19c50a1607e807702ce359403580fd00ee0184686841305fa322203bc06101fa01b40358077186203dc17e8c890826115c641828503ae13241898c74890313bc27c87f8862701ac0368c3100de316401380170546039c6ad83e0850b01dc035806105fa32242098c83083201bc62c807100da322c2ac867d050a225c196863d0c76323c19985830c1216c449842859f4a24e40358c8b00da30c40378c5900e20c441898c810c6a1ef431e863b0f06323c2c189310aaa16c2119c5ef04e101de03080d1017e106c20e823300ee038c030841b0bde3aea03bc0fd007601e4030841d0836034405f80770467408477b40779aca01da10acefb1de6172474c421383ae05ce264814880ef018420b806f1cc6106c770866b1fbe033c038806b004a17b44058eb50b060a9c81282891d21018607e807100de01b40b980611cca37640b38d651a22381c77585ed1dde3adc15380e31db1018607e817300e201b417e821504ca084c0b380771bda373c6d683a31bc201846fe8cdc80c301b4038806f02ce36d40c7803b017e01840438295050a06dc08a864f046637bc360845920b10c3e1b08286842705cc07e8071007601b410980e500f219ac7f58481061e373c07b8e271d7d1206038803b00de3964036807100de36d4072818f0fa6018403c866b074639c415281d50efe12043f8430f81ca1e82109c0fd02e601c410982fd042a18dc0c788070b660f1c0378e7b1d96109c15180e30e6a1f0c13286351c9618543414215861e059c1d1830f00e201bc25f8e7d1e363b3478282a301ca085225fc07100de109473d8ecb1e060a8c0718214861f01c40368ded084a37c2109c17300e20c3c17e8212861f03f40898637031e0c3c7aa83ad81fe141a187c0fd0ab218dc0c7811307460c3c2be8504861f130c120c6030c8508b61a887e28427084c21084231e35084e78584251e1d05ce038806b01fa32140b9807100d601b461b80f700d601c40368c370746324c0ea806f18ba31e41518311029e1a7c0c4d0ed071105ce03580710482329c0b9806d186e06240a0813f0ab232a422c806f00e201ac62e82131b560c3c037807100d631740678061004a406c8218f0704590c3e067807100d60094045822d851231b2109c0bf00e201ac00b80e10d5630220c4c06b00e20904653817300da) (ReplayFast.packedGroup 6 0x1dc46494cb58f7a18d2649cc931e5932c62948c6c995f126c28846cf8d9e072a655c49b1e59329e2a2903699472f6c24d8bb8994301843f7486180c2218264ac2e506e9324e287819119252a0630a86131501049e09384c286ef0ddc1bc809305c9324e294886498ef02440498378834b239c0d288e718ee068c0ae42e7818a153a172c2e505ce00d2648c091011e072a642c37906ee024c3028c84896b3dc421e84b509d921964328c6c991b26dc21789a0990b0e4c7ca837919030ae43204c798c26185457e4c7785c20e743148c27066d31be1ba8d8b0c1931b61c9864298d70edc21d4c65867a0d044c04c519de63b8c2238d32989f11e42044905871a3e2c317834b120931362e287f68ed31dc43b48f8498930edc21f4127824e141a619c3930c89309e1ac837493070cf41a089828f3f1bcc3c282f7184e15c23cec3d1172106fe167811506763e3c0df46bb8f3e1e7435d874d1865311e79886349867026422781bf184f0f1c08984c2984b016c2614c1f8f7618d260ec2e106f920d642d88350f11306e24d8c1189322f12601c25504d52ffe1d18cc2917b0f5445e4a87805e0a224d6c4c9199d255e3c8872e927f046c2fe9034917322e43c44921859e186432e49178c222a1a487c2cf05e5241e08c8956920b0d643e94623a17e246a1a7c6230b8e0d3a47ec61d0c7d23de22788210ae123d602b8716916b0b3c19e82f287870f0c45a48f187a62d52476c2f511721bda473c2e1071a0dda472c6030a4123762d985f091ab018440b48c1903e0bda2fec7890f161be43b082f70bfa12e245cc761097521ee2e8837f0c8921d624285ea90cb18147bb461f8b82187a431c3d51efd215e1de884f88e210ea3f1c7e30c8521260cb8a24865b0d2c19648458f321e1442d48418e220daa25ac0d502b512ce018801f02690bc625d84b505e212ca41dc7610f111d6e3de86f10eb60bd42fe84b68c3f187c7c34833a0a23062415c56117d91fe6073909c8ea71d4c3b947f583ba06ba3e7cfc91f5a414a3dbc79b0f32173a3d9c3d31efd1eae3cd87988f4f16e45f347a18e260daa3a2c0610c92238236fc0e511ed066e152819a8d8f07b471245f981ca245a2f5c3d1105516c603390588b5b037c3e7451d854643aa28cc0f10f9113a607187b685fb00ec17e409f8086027a263c1d311c912fe0708d80828f07540a343f981c20fe213fc2ab04fd0fae22e87b2878b01a43d5437b88aa131a137c107120d090615e901e844f03743d3412585b60dd2074c1e90a3102ce092884e816307a475240a9856a1b1a042cea71d46105c638404d809a0224043808d044e33c40458d17078a0d6425f808501ae0a2c1b88645011a021c2f485dd08f2351c0f9857f1a7d02161e2804d044e02c4043808d0f4213a428e80a90166021423f844d0e8a1c243c6826f1f861b7c2d840b3810e022c0468d1706b2030c144801d01d102c60448087011a33c40458d1700660a247df85f88153013411380870116023468b8359097e0f1405880a90bd617bc6a48d470af6223c0f940b1810e0134045808d044e345c0448cf1078a030c0608289051600bc1b881af0482147a054c08d010e350c0448cf10116345c0548d3f010a00cc01883bf0512147c06981ae810b021c0468d43015234fc03880850be202be2e1840a8153021c045808d1a2e0d6425f87a10152003405980af01620fac1bd8cff04320a2411e82b900a23b146058f730f510dee1f584bf011a021c1bd8c0b00d6021476281f30b8616b2042c089010e0234678808b1a2e021415c83e983ba03621b4c43d0876128c1db84c2844f1e841e2804d015200340058001010e022c1f4822706d211a423a84711a32347c68a87f519f22124601841b00fa19ac3938fdf1fc601dc68e825b1a051fd6043808b1a320224673837b1806211468782f1038632fa1bdc41b0ff10da6026808b010e1e8428e83c507d2089c046843d08760dec019801f076e0ef411e8d131a2a33e41b4847f0bde113468e87450ad61c242d8c83311710da6043808b10763462113c089010e0d641b480d708ea11c4144828b0066089c21f81a90a42339467b8cef0c0616c21b4c43d087600cc1e1836905190fa602683c5010e022c1f487f50bd617bc2348d1f1a3a10ec1de8d150af2221c0f947f58f4201341e280870116346c68c8841003e10ec23a84711a2a1fd46018051009e33e465f82f1108a343a420c04d010e022c68c87a1078a02246738d1b108211d42388d150fea300c4248cf9108a343c1788cbf0206061c097484984ce17c2422c2690be11fd6054800108361fd403e4841810e022c68c87a1087600cc1db83bd047a344c68a8cf91077104c3fcc8d5045e21023fac0a9001a02cc043808b0cd619d4393875707f6123c264855119ae1f5e0bd8f6887d30f141f482b70bf30ae432243e985120a2c019843f087611d431f86450c060dc429041c78b06196a026c7a1038e03ac026426f811202340458f9f0f1a3f0c2e789210bf21452026c4e90a3a029c044808d011601340e28e0e809b1aac02b804d003a0d64144828d056e0ae41f485ef04dd0fa605386ab00ae01543eb90750be20fa4261860b038a0dda3ebc089011a07146fd43e9811a021c04585c303e615943fa83e90b9d1b7e0d48522838f1e841e287f9018a10f421d8033003e)) (q (ReplayFast.packedGroup 6 0xb3c56d40a1871e028209ac02902690ece1d982f2926b37a461a841b1bc924a62b1883c9237018441f490d94f208bc5694905876a1032481c5630b952306138869b04d922be03088e09103050c17f475387aa1d4a09ac019026a3242428c3930af920d66c5829c8d5f126435747d383fe04923a9c3d316b91bce1178882879b0f541e646af87a616dc41a43cd87a62d4a0d4c49b093a2eba0d1c39f19020dd2092c125079a2fa4496892f190a0e4c0d18701032206a45cf86050c4e2f9c5eb842f06ea2f1c2b28275093a1aba2b4c8af1e590f367d28125079a19245fb43d993062a1419f8972879b19240928fa5128e250c3e98acf072632140d481a30e022f7c5d386270c522fd42178bd1162a15940d2c2cf1b3104960d286050de6049449a893703470e4c642864103460f32092c881024a1bcc0d282e10c0a0b343058c2707b20e4c6428c6d0ad2390404881a30a9613c43a98c6509860f1c441822f10a2377a441cdb505e50f6661386f3034a0b6c302887310de0f62440c1a51f4a1bcc49c893b11011bce32486f31f4a253c0d289511103181461383d98726321463683d90ad11da63248ad48ecf08bc46090348ea7070c64244b59a1212d2379c6490ac606943028fa50de61d4c1c98c8518da39040488191034614a42a585d10ece1da4289c5cb115e144a3b4c60518da152c1c98e41085e23ec6ef4767924e377a3a9cca70de7069461386050ad30e4c6428def18d9069609281a50ad11abe3a98f2c8ad33e9425bc1f90a0d0e362948cee869b1e1437982f905e6044c2fd8d9709850c0e1c6904c834b12841c9862718de39020a1c239047600d2092c143069a15a45f48bb5024a2b0c64281a917ae0c0c0d28b088607126c1c98615059e1c045f3856519262e7a092cbe905b632141c981910352068c0928bd71a66126c10c8303022612dc3ac8f9f19562e7a2b4c6490699069648281a4879b17846ef434d82863e945f58bbd069a2b3c642819103522f7c1e687710eba33940fc89c8879b41946578ce317a10d367d28beb05b632141c98d0d032206a40d1812513922f7c699849b04323d7c181834702262c547d487690eb22f447cf8627196232ba0a1c1430c4e329c2b483cd0d5e32141c98c6d1c8202440c881a30a52152c1a68905110229bc5198a671472158c24d86150ecd220644089351bbd22062b18ddf0e0221bc48e8897126208bc24d8615059e21fe2da8f991f011d9e1678f9c8d5f050c2b486271202240c35743cd8286329c2b486271f4a2fc45388bdb19460e4c6428c6d079a06442948ac9120a14441178b0f0ee20b3c37982f306720e922b4c64902861d9c1a68fa5072615a451a8ca714d2189c6428c6d032214a465787710eba33944b5884586b60e922b4c76702860e4c2b4849b1f4a0d343138c8518da241472080910322068c294854b0a221dc43798845045e0e9419c82f3059e228c6ef48459102377a2b4cfa5194e24a449386270ad232121a6cca705b632141c981a3069917ce2f9856e8ecf19243b3482b908a36323b3c1430c4e3e94486890b0d5f32141c9856998da0f660d186410a96377a1e6c2db190a0e4c63681910c82049429485d118de09d424b8d8d115e14420a1cc85035206940a183cd07b231e43e985691796298c55d8afd1786158c11782cf067a126c35745698fa606940a183d918f20f341c984990ece21fc58685690e0220aa43fc39302860f341ec87d30ece12640d28c790ac615a43808b0b0b6a20d41e98ae68ad30b3c19e865d107215a43dd82f30ad618d23b3c499158e1c0456285b5106a0f4c54e43d9879a32140d48143034a3e945f88bcd19462c3c2b1861b0fa62b2416787ad0ec2246c0fc89c2879b32140d48143034a3e945db8bb914be2eb45d88af90ac631e424e87d3156208bc0bac2cf067a1aba0a1c1a5190a06a40c88fa5036e19240ba87d302860f345e28b031ab607e44dc43cd990a06a40c883cd17ca2c6c6ad8cd4879b12642b183cd0a564194681877107a6368c57743cd89322c1c30d82cf10720f4c5bf41758c922bec0fc8d4282872afc560888310fe2b5454584990a5641942b1861b0ed2340c3b38771079a0f640a1875d0f3605d467947d3990a068c0d4839305b60d360928d3304323dba0d2c3930c5206941a687d29bdf19040d185e10a9d350e5d78bb31a8626ca6f0c42d1f71377e2f18fa69b7f10bc6cc4623859e0cec3114db5903e40d2478c3d511e1112e7e8844a9b33186c24e8d988cd319a43c04dad86723e8a613c1a919091ffe3ff84b88fa70b8461387d29b57125c3cf4da3859e186c3cd4d9f8e6e1e226cccf9b1e41365e1e385709b1b158c2e64d8b8dc21e2a6c0c22f0a711a8e37886a29ad722bc2e5483b897220ec42d4d5b859e0cec86c4d039a0632ba6a6c22f1a9716dc7c04d49845e243a6a3c7890e6e10aa6a1c49d0ed314ac3b490649a830f048794d3f907615ca69ec3d5106934ee1678617093220e269cc0d5092934ce1c981250512349606b82b91a3f39042a786449a37042c0af4d0d86a62522684c4730879340e3b88cff8eba132a367c6cf00b2072a46dc06111b5188e08c8622990b0e4c6424cf988e610ea67bc3cf1efd33be2e8863e82eb0b540ba811c99cf0cfc4b84ce582323ea2671c52919af189c6364cd583f2273a649c42f0f36) (ReplayFast.packedGroup 6 0x19bc0bc810702c232e47a2c1d31e87137c6674f3f8b060ea423284029e63156427644e185fe3ec402d813089af138426b860c9e5708ac1394d93a066364a6cecf2b1b3a111c6664f2b8892110c6654d97854a247a475c0e511d6285a50cc0dd2111285e2218d968917286424549e3855a40424aec95d142e04644f14f1d950628e41178b089e3704340d64f19832e1dd20bac5630c2a05d278bc34b1d29133e324892e86ef0d1c74a40218042031c1cb84cf07490086010802d003202441c983769ad710bc6b5850e9ac70a4c1488d629e2b181430485aa9e2723640634f1181321142787c5651e1b12744904195832606547ec4f0b851e3302784ccbb0ad6331a61fcc3f1859315662a85c918cd3c1663b80c6899f024c048834b06f2133a46cc09301222362781c3c52186131a174c03300620ba277ec5450cb13bee10081f50e6d3bde077869a9de711e41c84eed8a0a3ba610284fe9dcf03dc0eb81489dc7146c7a74edd88a220842b945fb8bf60bca03fc07f1db343144124ed79f3215b276ac4571e7e2092766c56112413b2e0ea8bc29d8f03946994ec58a961a5a761c979045e272275fca1b0232279a75cc15b005e0952754c9cd02322b4a753c0e72075144e21785129d4b0b44751c27b06d53a7e1a883a490cb078c0ee886498df0e4c1d240b186e602c46374e9989b61aa274ac3970749314e1bf836490d717444354997803a314a4c0c9810c3e270a4c0c9bf1382158c4d289690bb61c044c0870d0f0a20f44cb498186fe1df41c98981131a0b4c6484e8f81de0822742c6270a9a190a741c06300ca01a461b4e7d81c61c72141c28320fd39ce0fa83970d62080439b46698936158c1ea856d085e19a26a8c49d1aa139c604982b911e5397e1578248838f11940e34e5981ba01f2729c2b9050d392e235840e9c930d2c129826c9c7f33bc32145ad87a215b21cac1ed072a1ac207fc1b90b59010e021829501fe027a71ec02f025d38e601683e29c6f03ec0a44e35844a0a1a719c29105420b0a715c22513c9389601c807a9c4718543098ae29c4311a46354e1b813225aa6a9c41b1aa5384e0d68e078036381a708c2d306cd07b60f681609c1b170c2f84e0b841e0a3c7fa4e09998232ec19a8cbe9c0f00c41f141e5820e0792702c16102be030411b4e0188e20ef487947938af623fc36687930b7937f67b983fd1bf700346fbc0130f9937c61db8cf89bdf14f429041018202057a6f4c1eb02c136d605083a49b4f046c3f44d9788aa122a4a4c05f04790d261a4862905b225242c58d97072e24f402d8f43066136660958fb09b2f0d1c7d84a1580be2f12388c5451d71144638885108e6b0a8c39a493983ba02440798ffa926307740d6492d81ce122a48fc063213124762cd8f3a92271d5c376404b8886012a480c30d1e0d234e34c8fcd0241225e078806b03de4332437c093056a0362412c45d075e0fea3e8c1d70fa12036078880a8ffb0ce4037806b002e009411e826a87bb038c03e43b18e4a0f721afc62700e201b4254835e86af0d5c44b834b12490d7e2a284ec86af365c1d8893106ae24e4037806b06720cf419f886f0ffa09ac13882290b6624b446985610ade1e243b0835f122601c403684f1030a240418083d30c16181426584ed0a8a24721d8c06f00d6365c19c85c304e10d7e6cb806f00d60ce4138835f07611c7e168865c8b170b647b7435f901a0d5c49c861300de01ac1af8271124a09ac2d988970452234c496806107ea15842b7830d0e3e162a406c80d1b2d05c60728170901b0d5c49c806f00da0ce441287fd067e2032412c825067228541d883f511a5209619c83571272247c19e886f019a02fc038806d0046005c0c281f91aa60b6c41281ad1b4e028c0dc8cdc923f01b419c806f101b247c44b435f86b60d5c262850686af0d5c3fe85c700de01ac1af827086af171c037806b101a21bc1ab8270901b365c19c833b101a225a6cbc06111a5362e15c8225051117e622b85f89ab70a9c86b451d861a147204fc0df013d350e0328ff28c9b11543264d3986121632699c421007e01ea686c6c90ce201e400290d0962f01447d74b1380ba3df409845e78c4a179c3204b018236417251dc05d07c1261616f830091e703cc82348a19f6a3e3482e41a38c820ae40d18379021a06ba44fc20719dd10a6214855903ee081c450889f0c8a1cde2f088f2885307fc4f98205130a343430786250c4e187458b8b0116362bb41fa85b915ea2c4c8168a3b07a215b404c87890f0e1ae439b87c3038210a40b686349a1b227c45082070da633ba681c3a519df0e6c1cc80d899cb0cc412b833699c7117c2868d7899ab180c3028110996309ec6d4419b81be066a2d2c5a50c1932be0ee81b4995712542f84ca784f60a5a651c8670b991f1e37c87c70c69324e7418e33052a343a5e2c0951789324613d83649903030469c41e583ca057225fc045097d312e10c828c85b70b6c1804c2783ca041c0ad4c1183ce06d25e5c27b0f9d2f161db8034978703dc0a44bb1927628d2197c333065e07ac0ae41a18342077c0884bad98fa3b1c20b8eca95fb312c47485f0835306a46088bb295f300ec03d4abb876a1392537c3331307042c306493b952609ec56a44e585ba0b7c01a44d989ca136430644dd80ce137249bc62f09560b8c306438f85a2))) (q (q (ReplayFast.packedGroup 6 0x34e482186e70d923d8c6608309055e00446698237197e024c15c884d01aa07740ef87231c9632e2426c2b9012603bc0358e71199a1e8c06c423784ce32ec14782c4829703bc1338cbb041a08fc03581e1106232fc1548269198208dc14782430d8a1b248138f6320c60d847c18cc90022334c15f814b01b222640488019018e213465c90db02aa392a7c1c06b01de20c465f826719763304154820d04d208fc0f0823704861b1481382811f063e54669452d92ae11c4235847708a601ac07781e11f06334c66082b104ce32ec106823f00ce332c0468ccf199a039c8058cc7206609a411b82430d8a1b34821873b0eae406c1bd852d1e99402e65d820d047e03bc07e826902ee08dc65b82431f8a22da7c1c2bf090211e401680d89edb00842bf857b19923e0c6694237860e03bc65e8cc3061a32dc38a8177046d1016669845b01ce15d414f80d7098a101465b806503aa092c65e82b5197e42a4837424b83aa01941888ce9203640fc821800f049533a6004800b19d11b56073829f05760adc65e8cbf1f4632ec18d8f6d2121101620286d49223022c10889109fff136c6674ffb996e0c946624ff59fea03bc5fd4ff58b4e33242ca8cd101b600f420e807d0ce63fbc6608fe1854242427e7c32502c6260e08489829f930a8414782829efb1bac5fd4f5583ae074c65b8cb91d82123c5fd4f398e4e3fac79c8307064a0c6465b8cc302d6053279cc6cb0d0a33242ba859508023ae620e8cd09c9722ec65b4d979986095c65d4d7584c6330a6b6c41b0aae333247fc41d07fa4314840480d81160aac80d46839e0e32fa316c0ad016e115c22a845908b633246658ccf19a638047c28cc082fb05f45fd80ad0172114c0aa8165060e18b4666845708aa116c6648ccb19a63ccc7008cc70aea169c69988ff197918b60be8bfb015a02e4229815502ca18b46648463101a333a316c3071e66392c2048cc70aea18b41e0803f06461a0c65e480d82a2203247fcfcf0491222e1518cc0901b05ec839465f87723ffa30fc06f20fe01e465d8037042e00fc01a83b9198d0cb634e8cc7031a156430f8cc901de2034666841308ae0ea4034806b1e921a6c00c801b197641cc1018cb719a20044134826119a633046618cbd0106226407388ff061a331419683fb1116075432f461f9fae136c30f8506935b0c9465e48ff8546255a3d1c20d0546039c23d8475199e332c046845700d23d5c3d1872f202e3f1480d824303ae074c1838cb71d8232e23d1c3af1efa0ff42bf8cd0891f3d5c0348cc101ce00f403e866b0e4e3f7c2478cbd054608347ce824319a60c1c23d8475199e332c82d882503ae074c2628cb71fc232e2247cf571982039c01e807d0cea1d5c335872708a6123c2ba86eb19a611ec23a8ccf1996023441284c5099232dc0bd8eb903ca0c9465c8cc503a2365a247c45301ce4284665847519a61e8c247489781de40ac5fd8f57007a3fca0c5c0831359052e2318897199d00462e88d751ada32dc66088ff02ca062c6618957054e11942c1830d04921b243668f630e6200440a548ff91fe3ce47aa8ccc91ff03bc07e8cc71aea014465d89571e7e160c3978fc511fd35b66698d7501de05dc07e8cc71f9233341338f391976006c1308715198232f46b683071e7e404c3524fc999823d546694d75898a35d47fa8cb69aeb13246ba8ccf08da33047e48ccc9feb077c0bb815d00363ce46668f5519813df61d7845d104a0ff444c8cd30b06255e1308cbc913313144ab8d75196e077c44c4d75898a1324667818d0d3a15647a788770a012266077817702ba07940b08899003632e418382bf05720af479c8cc1198a32fc65e8ccd01ce08446ba4957898a035423d8ccf099232dc0c6815d0b7b006c7a4420387523d5c22b80211faa15ac66080e712ae15fc65e82bd0b7a0fec39184751996285c101804a8e4703bc035839101b232dc0f189ac8b7b15ac1d487290e46012c665872f0f223d5c7ea847519823df42de4ff381ca01f27bec57919a615fc65e82bd00de1cc433a90170042115c03480e71da23df45fd80ef01b207340f0901b1fc70a94662495792ae0ff27eaccd31ede33027e8c0e7091d3f267b78f5519a13d5e20d84131f522fea7aacf551ead195615c84750ca93df60458cbf0afe0d6465e47a3883611943d490a108023df4665852f0f46333a7e1c25908d611a42378cc91996334c7e1826119a13f0e1d7869d1f6b15e46638f09082a3f8c4abc9570b793ebe3548cc889ab022c26a4fad84921f2c7ef800107dd3ea634e8cc69f4f004c03b4fa39ede33447ce8f9f84ce2fea7cec0e70562106c0e34f978bda334244bc45d08ae332c6668095112d3e562e4885719953e4e15187cd041608447918cbe9f1f0ef421d40cb8002002c0654f858aea078c23b80710b4e164c65e8cd1054600842ef8ed301b233340778bfb084a3e147c6ce9919953e1604684551fed1e8e22b8f850f46405c1fe83a719f13e1615384570bb13d5e7ab8bfa9efb0ea46638007001a115c07382a70d3a247c5fd4f6f9ab615e415384570dc61ce42ec46eb99820a9c073841b1eae33443758f5f8e5e19cc85d8fe29eaf0a9c073841b038e32f412d8cbb007a3d5a7aac2a701ce09841338cbd1976160c82788fe8cdf07ac0c1866f02fa2fea337c417198e381c3634179839a) (ReplayFast.packedGroup 6 0x19403389ad196d0e4665d825b19a10aae1558cbe858715d42d387a919910abe26b840c82e7022c86940fb8e3203ec2118ccd02e6332406a8421084a331c6688f3b0b260e4466940fb8846333407d84551996116466781731d3233220e6c01f21b5052e3ab848881f7108c66685b1058603ec65e81cd029607740f08bfb1972331404482af1fed16c6072871885871c642ba81731992073406a82c30816248c1da8ccb198e02342d842c381f60b0c65e45b1807e247a0b9c5b102e51b0620980808b63108c666845701f632f40a581dd03c607845fd8cb9199e331407284c90f61108e21187188a63222c65e4423884633441c885ed19a5108e134842301f632f40e68531199215fc20e8dfd05870abc161453181f632f40f18ccf084607342988ccb011a0e4466981e1198a16c48218173055e0c443e582430aea003c85b904a8a630ef406a843a884703540f18ccf08c6117c6648f8f19950b0e0f08cc48507248c66540fb839a03ec00881df03ba078c0f08bfb196e32e46678cc5072205ac0448cd31986097c12b8cd1198232ec07182a5007a0a0c66682c3123e118c22f8cc91996169c49142c3884610746638cc90b4e3cf2141c4250a6103ee66080fb0317038c38c40fb81f605ce0ef8cb681f71c8c661825d02e633141528bfb0d8219cc7f781e3199e0a0c12b8cbb0f263fac07d8cd303ba40241618213051e33243658cbe82e71e4c7f58283039a07ac0f38173196e402466480fb0292334c0c582408e471e8c37390410e451e8e19c828300221e8c6648831197609cc2cd86851fc232fa418c21704823f9c66947a380222fec360904100c61e4c7f58283039a034c0b98cc5054a0b0c3d1825b045633442ba81e3199e118c80d800d11fd1e8e0698cbb051e32fc10f828882e707340f581e703de32dc8048173199d1e4e33587238d821c660088bfa8d831b04668825b198232ec071907e8d83330414180d501a6038c768908120fe331c20e8cbb199208ac2d38f3319a6138c07d8cb68507094c0088bfb0506096c6608cd101c61b043358ed12102331c212841d0e323332360c3071fd61b02141ccbb0506330238ccf3d19911b060ef81dd196e3c0465c428380222fec01e8307039a038c03c866b1ed6078466280e3054a0a0c1c2828f0d7f32fc1b080a88d4b18c428345d584b632ea298c459123d10560f48642872309fc03181df03ba078c0f08cb71972333c66280fb197a09a41598089039a035434687b10f4a131426485d9065b33242ba840e858b1b8c131427f88ca119c2308cc91f1a333a07dc1e1002203ec04481dd197103ee5fd8cc50566073407d816b1986097c12b81e31982334465d8ccf01c600f423388b7123e1de420e8423084a17646648cc7199a15d479e40fb97f6331415981dd03c632e4667846701f609a60718cc084c70b2c66040fb81f602240e68d4321960c2c01e8d9684c30a9c660424f80e2008406c900d053e0aec65f8cbd198208447b690d10d9a1e947ca85d48317087c65f8217197600ac012824f0b4e3fd40c58cc8849f131401982351992091e26482378c7a333a11ac47921e5080e65f82a11981012e1308cc11ede3342008c0ef002233440a5804b1992096465d8203199a3f0c810404b998203bc00880210296012c11a823708d617c211bc14b04b232ec3608cc5054a077c01080ef00d60364437824f197e3b04147820f19720b14298827e846b0af4779404b996e052c3608cc504ba330c660830b0095052e0088cd101de32f40a5818d0d3a08dc66486a51e921a6c65f801f006e32ec784821111d215d418d86c50d7e3c2c11a4237865a333c34e8cc7029632f40088cd1004203bc035857f082a0ea423183fd0e5e405c7e28755063632fc15c8237196e077c1c888f308ea33346658cc101ce285a11bccbd002233442bf869d198e10541d4832d199e118c1fe872f1f8a0c6c65f872d1ec6052c11b830d0622330c662826303c232ec4268cc0846f091c00787d082971a746698cc70022334465e80ef029a052c20a841f199233342359020829b063477b414b99763c243c94011829a3324008814b198905364ab814d19a6120400f8f48829b05346628269198633041848237009632da11bc0ef04ce32ec0a68cc504d2330c69c90430dce33046ad8ccd08d605dc86d801f015d052e1308237197900460088cd30d8232f41338cbb1982052c23787a319991b0638c82bb03c203bc035825904c232ec66880210d820364664872308de3334101c2031f511c8e7ea8f4719991c6615d81e100d6006402880531976331c1308cd10d8233241d48203199a23cc7da8cd28d8301ac07781e100420aec06c846b0a5b11e446e414d8a5a052a025c1d5054a012c5fd80e302d6400a025c1d501de063434e869b21b6331c65d801f00961c64391404b9ff2410c392814d0b1a131465e86a90da209846658ccd19a20eac025414d80e2075403288bb029a22cc65c816502d60024001800f17f61a740ee80ef0d3632ec418871921da1b04821858d197a09846688cc11e120a9411a828f197e21bc229846b20be039c666483183aa3304391c2a507111a9623c80ef00d6024c41882b9198a03641c882af039a077465b8cb906221c8c34f90ed1f8a1a9465d8219061e0e12391c8bb098a3d2400f8c4e846f099c65d82691986)) (q (ReplayFast.packedGroup 6 0x32e41b1818b04ca382c65d4151817603c466982bd197a019c0838cb9057e331415c8cbf06c633040c5815701ae022410180f500621b148218fdd033e406a085c0bb01e2334c15e8cbd057232fc1088cc103160afc66280d7020e32e40858109040615d42ce8cc904c641b486840f19982054466480f1197a02ec06b803104a2138c879415182a22fec03181071972062c0ab80890406119482f8fef0303062c7f34151820e32e405d80f1197a0aec66282b5197e0d8c0c58e0b04b232ea078c18b02ae02ec06b810719720224101803101e2333c233815117f6054c66483910316363c26a8cbb197e0adc66283131ae9054e0c585831b1e32ec7d19007199905460ab8067020e32e404482032036405c82f8fc501f60544664858300ee1f2c0098005060e100c7f484c502ca05820a8c0bb01ae03ec0c0803102a61022078c27f00ce062c0ab80bb020e32e4044810b0212080c018905f1f8a03c46628157020e32e404482030176035c01880fb02a233242c187cb06260c1c661817f030503c606b80c3056e32fc108807701e233220abc0bb0186041c65c80230052074c0e88ccf198a020c26f817b072903c607d824f09d633447b090f28177041c65c803101760e1466480f103a6333c0a8c4eb081103c6014802301f602ec06c902b02a2334c660845b01b6055c66280f1197a041c65c80891f260e1466482c5199615d42718e00872315d4205438582a2334c014802301f602ec06c80f1197a080c1c242c582a2334c014802301f602ec06c80f1197a080c1628cc9070b036c008902b1eae071c5fd42c5817600c4204815119a61184014802301f602ec06c80db01e232f40338107197202240848203098a3dd466781d30a1a1a243bb853682a300a401180fb0176036406d8157198a03c465e8067020e32e410180310c7a333c0e9843b1996416c16240bb81e232f41348151197e114c03381071972022410180bb199211dc2388479199e332c66981d30a1a17243468743072102ee05d8ccd01e232f41348151197e114c033810719720224101838519a611ec23a8ccf1996074c28686890eee154a1c2c21108a6041c65c8203003601dc2c186cd09aa1cc40e983ab199e0ebc2398cca817709a40a88cbf08a603140ab8cc501e232f40838cb9040600a423580bb08da33246698ccf0b06074c26a4269802209a45fd415188a603c465e81071972080c0a881d3199e11ec23b846d0022334c6648ccd17f6160c7ab865a82a3114c0788cbd00ce041c65c80890406006c344905f20363f947e29017070a334c0a8847108d2332466685831f4e0eae06287a9201e2fea0a8c10719720224101845301e232f403386891fca0e14669901b202e03140ab8cc501ea006c0178ccb050e0d842638ccf08ee11b46648ccd0b060ebc85083fd17f619bc0a890da8723114c018801b086e0eac1f18cc6870b03d4017847b08ea333c665830f098d098e0e8820301ea00c41b184d5033f067c22e850b0882332a0abc1071972080c0e881570e3600bc1449087197d08d6275823482af055c101832b0dd2098a195c023005203ec06d85b101b211bc6664157820e32e40e880f5004600a401780fb19a6055c06d85b101b23334235846d08d233246678ccb0a1a0cac39f83eb051232fa195c5b1199a11b46678469199614340568fe50eee067429a81b70aa21f5a0abccd3020e32e40e880f1197a019c044820306560e1480d901702ae13142718cc90b0637dc201415781e232f401881570b06103466443858212041c233846508c2333c6648ccb1eea3802195c57519a6055e0838cb903a203c465e8203005e0a2465f84d50212041c018846708b611946678ccd19923dd436840f181e20c941958023005203ec0ab80db0b620364666846f08da191a0abc157199201a40838cb901e20c9466281d1060e0224101839119a6167c666845720be43b40e88203005e3c9c1c28cbf06c2394a2cfc107197203c41838325198a055c664839119a614c6011802901f623ca1c8c06903a20224101846520be43b41c8439da05603621c8c1d104060e22172c04b1ef9055e07883250212042c195860d02ae00c42d0823521e611dc32340f182160424017825501e23324130c5a10b521832078c10b021200bc12a837d19a6041c65c820301e200445fd826904c2074c667846d0dd63332130c37d00222fec669846500d215d4044826105c90aae7f78fe681e3042c084802f04aa0df46698023005203ec06c82ab17f6012c0788ccc8557042c084802f04aa0df41558cd285cb40647f4841d007a0e42155c029004603ec06c86eb205509861be8cd308ca15d404480fb02ca0584315860d0b22334420e8f45203108de65d908104b63ae2101c20304c2334a0a7c2e5029d080e298829f01ea00bc101846f08f211ec23a8ccd1992333c665823704aa0c1c7ab82ab196e13243e882e59eca2092155c02f0a620a7c11b825502160cac1928cc51b160aaa11bc5e504070a7c0178237050e080a11bc029053e008c2988031003600bc172823706fa09541ce8fe319810df62cf85a4846f00c4014802300360b941b08531053e03d4017810b095e043c65b84411972332c39185750b4e33241be8f03046d0df61ac837c8e4709541ce82891839088e23a843a84431c8c110822309ad1c8e019840c8847) (ReplayFast.packedGroup 6 0x332a087c04b197a02ec65b80650406406c821810f19a60ae4341410f815a332410185830491012e02582b5197e022c1018cc1031602ec65b8065057633140ea868d0e860af466980d70222333c03b8cb9015a332408784c50ab2098c7a78ccb0a160faa087c04b1982062c05d8cb7057633140ea82b5197e022c15e80d70186044466780771972080c07a80fb0e5605943278559034e3a72025c111199e01dc65c810f021a02ec65b820301ea00bc0c4813f0096334c1be814904aa0c1c81f81d50c7a3312025c21100962fec05682238dd6332209fc211015a332409f82e519a504fe05d8cb7044604fc0888ccf031201dc65c810f021a02b466480650406008c014802f01f60df40a4847b04aa1dfc06c866b0c7a18a467288971975088e1118718809702b40258cc8844702b466480bb196e08440888ccf0312080c07a802f04ba088c0ea8cc5015a3324185c63d0dd6334a131c4731dc509760888ccf00ee32e4018808d199611cc120c51b088108d62a88488844701946a1868d21960c1c398800704aa15d43d442118222333c011802903573b4c6664189804600a407d80db0b6203642368ccc822301dc65c8529031206ac183802f022232f415d8255021e04341be88868357044465e8189017632dc0eb80ad1992132403b8cb9040603d4134903f011632fc0cfc371015106261348cc5031202b466480f5017632dc0cf87d10d421cc47fc8111197a075c2648077197204340328203005e40fc406800d197e100c15a857504aa18a41984189833e02b466480f5017632dc3e886a10e62044465e81d70992080c0c48cc107f6062c006903e833f044465e80bb196e075c0568cc90992080c183830b1982330c0c5825d04ae06245fd8cbb007a01f433a8263123e1cc42ba84868313097c12e8cd1083a2fea088c1111981052603b8cb9006200bc045808d197e0524665411182221c620a9c583021504460c580bb196e075c0568cc9099201dc65c8203006200bc085858319a60444045808d197e332c15c814988ea0a1c0d58440822302ec65b820303ae242466180ad1992132407a8313207d042e7b98dfb080501de05d8cb7022232f41118cc1021602b46648023005203ec11a8cc1029233140c5807719a602ec65b81cf011202b4664820301ea091c81f41498216062c05d8cb7039e022403282030292062482f4149815a3324011802901f608d2085c18b00ee334c0888cbd017632dc0e780ad1992080c07a803101ae0afc15c8cc5197e0c441b1810b033e0e1203bc269015a33242328111197a160c05d8cb7039e0224032820320be1a347e28731029233040a9807717f6004c002840302823fa20a4c0ad1992119405d8cb7039e080c0448111197a160c3e5411184d2084405d8cb7039e02240568cc9040609046698111056a0aec65f8cc5070a0c2c661825f04ba33445fd8579212504461208cd3011202ec65b81cf040601940c8814904221a247b180ad199203d401780fb04aa0c1c17182e5207e1f440888ccd098a333c257846d0aae153a120c089017632dc0e7820300ca052410886891ec6417c87680ad199203d401782bd04aa0c1c3e88ccf0c7a0e246624211815a3324011802901f6119422b8cd3199a0af44794149832209a405d8cb7039e02240568cc900ca080c1088cd302920044232825f04b62fec3bf8cc3197619ac0b5907e842309046668211057614c2120ccc104d202ec65b81cf011202b466480650406115c818421184d202ec65b8cc5042233442ca8cd3048201940568cc908ca073c101808920be43b4195802f070a32fc18780bb196e02240e7820300ca3b221c2c0bb196e02240e7820300ca417c8768f2686570ad47938cbe848302ec65b830b04be330a108ccc5032202b466480bb004600a407d85b302920af4108823588a6115c1ce4211817602b40c885b302920af41958575196e073c04480650406417c87682111e4e1afc1c54211817632dc0e78089015a3324101830b198609748498bfa8293335478a85ab0c0e0442056c0bb196e01941018235015a052465e85a719a6084465c8089039e090482f8fef1fce3302120c235029232f41288023005203ec06d85b101b211ac6664211821a043c1304149817632dc1118210815b1c641088307017632dc01780ad02d609fc6618cd304820e12056c0ad016e114c11a8575017632dc10180f50062102426281491ec6343465e85a704fe334a11ac031046a102a1c2ccbd06270c44162c3a31989098e1018685197e022c48f423584220c1c05d8cb7005e035c12a8cbd04470c441868bff1989084605d8cb7040603d4018821108a611dc238846b199e332c66681d7011a16c481f84c5081a084423b8ccf017632dc22981d708d633342d8820308e2332c046806520be1de423c8cd30aea1762108c211199a40ac8104211806210247ff85b10062102c2ba84090956131405d8cb7040603d40eb8459207e02246748cb9197a04341304183923a33420a8c15100f9055e1ee8151800a090a085c6ad20860844078c311048502ee10180f50062041c65c80890176055c0788cd3057e0ae415e8cc1198a32fc65e818b06c6019c0858151199208d466782231996131c22f8fda82a302ec0788cd3057a32f40a882b9197e08441018cc121a215fc66882bf198a3c1c1848cc3020e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c02580fb029e042c262816302ba0c1c0b28fac82a7160c0bc410b829e01b4085845d08c6332c0b98cce821702b46668cc1005a32f4151818b0216054c0bcc57f1f2e334a0b9c0ad199a11b40088bfb01f63ff40b98d6d092905ce0568ccd198200b465e82a300222fec0c581c719a63e5c15c857f197e0c6c3668fdf0e6219ac1ff800707b9053e0568ccd198200b465e82a300222fec0c58cb70a3a330c0a7857502e6334c7cb841d03561f042318ccb199e05e416283111cbe1b247ef8f630cd622cc00183dc82f302b4666855b098a098c0c781cb0c9d05ce0a7857500222fec660802d197a32dc28e80ad199a0a8c0c580fb038e11940a9806109aa132465f8ccf08da4034380414f996e33040168cbd054600445fd818b00c6053c669858308ca054c0f987cd0f961dfc002814107dd053e0568ccd198200b465e801117f63e5c237857f03e61ee43fd8cce8193018c3bf901b123e1a1c3359043000a42040a08242815b00b465e801117f6330415184570316106c32d857f19a23e742f48cd280ef075465b802d197a0c1c1848178805b00445fd802d057a334c0648ccd04460324666802d056a32fc14f80d7198200445fd8077123a331c01f8421015901de0168cc10192333415a8cbf031600445fd8cd1084a053c1288cbb124601da0a7c03d00fa19cc7f78fe0819300b415a8cbf057a334c660818b00222fec0a78cd1019232ec19a8fe10b921b9c66590411c423b4466340c9998200b40a78cd100ee00445fd82bd19a6062c128892319923f9c20e8fef1ebd01de10b8cc100222fec01682b5197e0af466980d7019201bc0258ccb0b9201dc7688cc700be00d41da8cc9083a15e41288b8e829f00b415a8cbf057a334c660814f1992166c49181731995053e0a781891c42332a0c4c02d056a32fc15e8cd3198205ce0c585c904b638220a7c02d056a32fc14f8cc100222fec663803f082e02b60c5801117f6096c03e8cbb0ce60a3c7f8402d80de03ec0168ccd1ffa332c0a780ad1991053e0168ccd00de03ec235814e815b00b4666806f01f602b4667846d029f008406c40ad805a3334660801117f6012c07d80ad083a3e5c669814f0302075c0a8d083196d053e153818b00222fec031880e815b1174046802d199a01bc660818b00222fec0a78cd11f2e334c15380ad123e00f42ea40ad80222fec02580fb030207640eb8cc5196e02b40ad866b02ca42020a7ccc1031600445fd80fb004203642378cd305563d7a016c06f1982062c0088bfb00c603ec0168cd10042109406c845302a206246648f6f19a605cc23d847504aa333c6658307030202340a78cb7064a4304662414f8992053c41280030e6219d4120415180222fec6688cc10316012c07d81a71992169c23b8471080e334c6678ccb04a609340b1826902a1069e2ba801117f633047b78cd308ea332c850872f1fde39f41ac8cbe805b00b46648cc104b632ec0088bfb007a09043398fef03163f8465f806f00222fec07d848f10dd00b6660818b00222fec031804b01f6166c12d81491976333c01e8459005a334c11082a704aa097c18381811986248c665808d200a069c7f4402d8b3603ec23c802c84d3075c65b425d807e080a0bcc1791985090620d8ff28423138c65b4203884223aa0d3c165034e32da016c07101b200b420541ab883a196a0d3c4e302b905ce669847b199e01a42d88453042e087c65d8cbf054205cc06b80fb03023d520c4c47f0a59054621281508303075c0ec8ffa82a3018c04682a708a61fe448f9033006e0ed47ae41499eb2052426d8cc71c0200fc4758cca82931094668859b1fad04fe7e48cbe82230c1c0ad410f811a332a05dc17b02b902b682280bb015a32fa05dc4611982087c049808d031602ec3428325084632dc3bf81cf1f7e32e205dc2bb00de1c9c07d85750b3616442cc8cc9075e100c1fe84c51f9e32dc1e28ccf1eae06aa056c5c919820a042ea407781f601bc3398fef0042036415e8cc10302334a025c031015a332403b8cb90096114c231845d027e333a025c023005203ec0888ccf0176043c669847b01b240ac0568cc9009632f47ab810f19a633040088bfb0e6a15fc2f48cd0821f33040568cc9009632f40888ccf0176008c01480111da62fec7ce8ccc8177043c0258cbd015a332405d8cb704060524134815119a6160c1258cc5056e330465f86d506363334366873120c23cfc6658439198d0546087804b197a02ec65b820301ea0afc15c8cc5197e075418890c88293043c0258cbd0222333c03b8cb9017632dc10180f50a36332c04682690292334c15f8cc503aa42c20a4c26900ee32e40888ccf0a36332c285810f009632f40568cc9017632dc10185830496419c66285c9056e32fa087c269015a332405d8cb7009632f40888ccf0406008c014810f03aa3314008863d17f6334c1cc8ed3199a3d5c0e3410f84ba02ec65b81490282043c66280ad19920194101901b208205440258cbd00ee32e4101802f09aa3efc65f415187ea420438c4149821e33140888ccf031218f4669410f815a332405d8cb7009632f403282030622043c0c48cd30292406c8209043034e15fc1fa8cd10b1a05447cf8cba834f080c02587cb197906260258cbd015a3324101858304ba1f2a087c111199e01dc65c803101ae043c046813f8482) (ReplayFast.packedGroup 6 0x109431985be801b07ec82b40038012000465e800f1982001c65b802d01b600445fd80631fd200dc001803f007a350c6638cbb060e0032007c08b011232fc0cf8cb8800300240088bfb000e32dc000800582d62ffa000c02d01b63304845802d01b600445fd807900160004002400b805a001c65b902b03ae333c06d801117f634cc8408cc71eae3d6466440059982001c65b802d01b603140088bfb00c61dfc80d8fe909ba19ac8218005098a420486883f506590026660802d01b600445fd8063000e32dc66281d50012406c8218ff90efe19ac06280ad198e002c65e83111c621f2c0ab80f1019615d403a800f048222cc66484c50271002e03b8007196e33140ea801117f6018c01680db00121dfc33580ad198e002c01b803d1976003610b802d018602fc05e801117f6012c12a8575006a2f141da8ccb04b633243e08cd08017001c65b8cc503aa00445fd8063005a036c004877f0cd602b46638fe902d6330c8158257019232ea004ccc5000e32dc01680bf00222fec025808b011a00240058cbf1996003465d8219142a331c056866b1fd63f7c0788cbd04ae330c0b58146815b00b40088bfb029e40aa006c08d199600240038cb7198a00b40068cbd062216343648fdf1ec619ac4598897098a3eba006c02d00ee40ac0088bfb011632fc0008007196e036c342800d02d6330c12f8d4519a100360088bfb001a00b406d907f0cd619cc3938fef0586356c6694077998a00b403b8cbd015a03ec663902b0096022c65f821f011a332c01680bf142a32ec0448cb9001200041838007196e0314064866b1fd622cc2628f3319921f44667810b8ab2098a064c01117f600b406d80c500fa225c06440fb998200b4815802d01b6422c008814f17f502b60038cb703aa00b406d801117f6018c3bf866b019602b40a78cc6819740ac01640ad800e32dc0ea801117f6018c01680db0efe19ac18380c5017e02f40258cc1200a330c18b831d015a32ec01e8897123e03266648425030502b610b865e80ef0c1c0038cb7198a075401680db018a00445fd902b198201dc0568cc71e66332420d80c90002002c32b83dc815b00fc0a78421123e19ac0058fdf048501de0168007196e08fc66281d501b6012c07d84c50c5e1ec41258337197215d430582e1036a01dc26d884680ef00445fd802d2056001c65b80db19921f6420d80c90a36043a003c07702a202b4003866b1fbe1c9c66080cb197a0a8c03b84c5009603ec26f8ccf08c60fec009824302f60442056c0070cd6032c65e8077098a00445fd841b199a054c26f80ad199d001e0088bfb00ee00b406d804b01f6001c0ad816500f200fc66384f107bd001e66080cb197a01dc26283071e860a8c0088bfb005a118c8158f570482055c0038d370d99032e6608077098a00b406d80bd00222fec031804b01f6032c0ad862f064a0c8c66282a50216332409f866b0c3e357c6678463030240ac7ab86870002090209fccc101963dac07d804b02b60c9466282a5060e41cc66781810711042e2718076819701dc0a88165005a036c0088bfb019619ac83f8236819705fc03b815502ca13140658ccf00222fec660802d01b6030c05685751e56096c342813f197502b62318727005a00445fd80ad0801032e02586c6815b106c8154077809603ec05d402d809603ec03b8cc9019600b423b8ccf03ae32dc0b980ba805b01dc6648cc1005a32f4065810b196e075466280ad01f6073c65c809100e2075c667808319a6093c668900d197e0a8c0c581790cd619cc7ef8fef1202424466182651975042e0b9810b199a01dc6648cc1005a32f4151801117f6012c07d8163060e05e43358fdf0486092400285751c0204e46658203198d05e60b9810b199a01dc664801117f6053c7998cc682e7032c03b8cc902e632dc0eb8ffe82e701dc0a8c4e31991032e0858ccd015a01dc6648cc1005a32f4151801117f6062c0a88cc7007e108448f80cb011a15d4141415180ee33241da8151197e024c0858ccd00ee33240388cc101f605cc205900d01b2102466282b9080905ce0088bfb00c633040c5802d197a0a8c03b8cc908e2332c23b8ccf20b640ba0a8c10b199a02b403b8cc9198200b465e82a300222fec0c580630116135480d85752082053c66383b511d23a9c669414f807e10847f9410b815a01dc6648071198200b465e82a300222fec0c5806301f611ac0858f970042036415c8cbf0116053c80d84d5208215d47688f3d198d053e0858077199201c423580fb0042036415f814e8217042c2f78cd08217042c6658cd300ee332423580ad198200b465e82a300222fec0c5806301f6093c407814f998a07540ec8cb7199e1c043a8410b80ee33244918575005a01dc6648cc1021633140568cbd0546062c35484c504960842085c07719920ef423580ad00e233040168cbd031603ec8068cbf0da2248c2ba891109c63a6465b81d7199d02b603b8cc900e203ec13f8cd3015a333c22c845f199a332c7fe85df124502b613f8cd3016e01dc6648cc10316136c7c2904a80ef012c07d8077016e053c08584c502ba05f40b14077809603ec056830702a205cc0568077198a00b465e830d17fd02b60168cbd015a33340a9801117f6330415182490d9a1e940c581ab1f2e17646694173805a32f40568ccd02a63304151801117f6)) (q (ReplayFast.packedGroup 6 0x16ec2b987890e9a29040fc83a5073627e41008cef01321cdc31f8547089e2d0c2178b3a872b0d4c7d58357025220a47d880c704760ae21c8c2dd12790af616982d11505095612a80c301ae0af4655417d82fa33bc720438b888a089a1c4cbe904f62cfa1c2c09107d10dd622d8ea686df0dbc69880e71a410dbe06f80e11d750cde04c8000855b0cdc76782ad1d110cde15082a71d550bb6043808d19e1022e0458087011a345a15ccf25098508666de8dd50b9237420a9c81302a6337c2248df283d709a477a8d948127024c403419d83ce0dbc78d419b96b22e541e98ba4823b3ecc31a410d87260dd207ccd630001026e51e8a35067625aa033cebb1f620c0416f809b00ce3b6c0f5815b02ca181430583051b060cdc16d8eaf1c3a03e417583851c5634c474b80410372037c14882ec80cf0c0416f83051f62360c19b82db01363abc70e80f901120bac15281d1070a34c402081b901be066c74b80a9207239a406982b900ce056c77c8165023a1a3c86f877f1ea606742328ef10a163dc4775409b81360e14182409b860a3aec16d809b043227941d2409b9a62360c19b82db05d63a5c04d81b91c3a24c4086830081370a4406f8d830082377407b809b0cf61a4c08e81651dee00da1c2c8f5066f0cdc8678384866f06dc6c182eb191200ec19b8ddd006e03dc08e86950ce208b475d43379f620cdc0bd8c26866f0c0416f8fb10712059419b43898712038c75d43899b060bac01d81b71c3a03e4348811c870b34c418082df0c0a182c1828fb1036e0b6c6c182eb070a1c546ee43859d760e140b28ef6870b03dc06f8041023a1a3c3498feb0cf6026c1488e97015238ac7348e271db50cde0ef815a866b022c150901a866308bc0b9407787aa22e403b432d823612641ea87fe8657012c1b443278a7a223a192c3230ac23e62191c5b70ac216b218ec49d0a5613320f4c1e903610c6e3e3905c8633006471c4317832e126c189c5111c210c4602f8de2861f3fbc45b430b86163afc08b811515710c2e4d98961023625e2184cf1b1f2206b2178c3d3000d0b9670384c285c722c428f42e1908e137c7578932858b12a42a2867d0c4e07f4757885709d90b0e302860b1c690afe0ab8524856b127433142ab89e2102423b840d189e221a147c46113c50a0e06f8e328503116c496424b81a6092a0cdc1d1033509fe22e8d7884d3115c3604187830e1f2205dc1df0175098606e8e24838700e472c40f1838603c212fc6271d89068e1cf81a284af01ac58b424f85c629ba126c4530c99092e1cc8d2484930ed41df84c2848f11ac0e34243839e38da120c2b91f8d07660ec90aa847f355477541ef8ac216d40f742379b3e3c7a10bc485042d088e2ed877c84433e940f98769158d087e2a38696842f16b41e88d4683df07bc7bf421183221492101c2d3062907ce0f98211156d07ce10189770ab2223c5688aad154607cc56a84f3157a126467b861707ea1d643b284d102820d3c544420389fa080a108c4f704072b540f9cacd155a2a8c2ac888f15a2158441e87870f861e243b086110b7618d40f98ab7109633dc5448abd067e13d44bb41f38ab2212c54481f315220b4c27c84ef157a15644258a89111e2b4443c887d12ee0cfc0fb82070e6e2a8c32285b906fe18d4333831483e7156443c887d03ee081c39b8c3283df427c3af41ed913e0e920e5c54310a906ae2b7881f035505462608150838f15741f941b38282032a0d5c2d105ed069e135819f857609520c7c649149d062e11787830de217ec2b7418987a60bc20c1c4df03d906062b086170bfd05fe16883b282fb33bc742873682f318942a085e50c7d05ce2da850282c701c455d4157835a06cc0f4851e82ab32742228c9a82a7204c6f3415180ba12cc1f2414f878210220a4ca9f152a0f5454b414792ba051c08b811b12e9051e4d78115156904fe07580a68273189432141118482115c67d410f8b9a428c1b240fb820606ba078c1030fe903a602a80a28197045419d816f0d461fa2064cc751d76108475a40b9830e146205ac37101d102b641a856e80f307bc380407787aa15b203ac53f1095012e018801f025d00f604a847320a9000e0018d291a020a3c68e4037806e355c6ee816d187500de01b8c2302d6360a01bc16902ce3222016c1dd1d1d0046301860b0661003e13d8c92801b021c15082911f79002e217844b1aa10026168822f1d4a09ec3ea81b905ed001e08d89b1097500162dd85728007000c74682931c85000e14a82911c7500060008cc1054a33141508cbf054e334c1518cbd017202d40038cb700222fec0018cc9000a19ac1238f38800b00b4815801117f633040018cc9083600041518cbd000e32dc06d9081112e05ac6cb400380020a9466282a1197e0a9c66982a3197a02e405a8007196e00b406d80c5017a00445fd804b0b4e1b2c18c831f064e330c6a0816b098a187c79c866a800300b40008003199240ac31684591ffd000e0168457205500060048007196e00445fd80050006001c65b81d7199e00240008cbd00160c7c0068cc9005a40ac008830b17f50036016902b000e32dc0eb8ccf039e32e40088bfb0292325c130400b805a40ac001800b0ce61e440038cb7039e32e40048001197a330406d80c300222fec025800d197e3f2465d82570456096c661857519a2) (ReplayFast.packedGroup 6 0x127c5af801502fa1cc41fd84630a26065c0fd89fe82ab05546b5431389360c4c5c98b910ac60c5c19b85d10aee1df45778a5705a61eac87343378ac610bc6b589030a521e644258aef05a618643cd43178ac6126c1ea885b02921e0430786290cba0b4c577431389360f5418985b5171e158c18b85d10efa2bac169861510710c5e21783d5120633fc3cc4313893634f41ea8b8f0ac218440f78ed70c922dcc1698b8500ea2bb216fc49d16be104414ec64916c509e65bc8b65171a2e2c13c8b890bb6223c380877d0a520dfc5748649062e2e040ff8a0684f310bc24d8b8d0aca184413c85d10efa2ba416986bd0f2a173c13d8a5084f310bc6b585cb0a521e64425879b05a62ba212bd0e714ad08b6217851682bb2c9c58f8b23165a0f5424d8b2b085e0574594888f0a523e820aec3d503de16d45908627029105563cd852905a6212c5704149885e0f54334838d0a2d050e5c680d18c922e02067c649164903365528a971542052454f81ef1531015638b881500aa130a065cb6b0ea62e3205fc9d9045e281a056c53d0c7d01de00b888080e331b430183930c8a1f8c32a851e80df14143138933184e211a036c98302b901ae0aa8c0680c3105c73b402787520f6a012cc19188a30146418c870642322a011c11700ed005e030833900de01ac00b85c704e1005e00b83570c92250c01180610672249445180cb00de01ac138826b18de170c11488bf12960b4c30c85611a961e0432e802506be249c24d84f1121500963fe89190932242c09481428047005c1ab864900c20ce449288a3019602fc037806b074a2304135837f072621642e18229117e252c4a182d31a961e04384836504f6253a00bc0cb00c20ce406680bf00de01b403580270046005c1028071004a18cc19f81ff118209ac63787db035a028c3ef85c304521fc43f5809910060f8c400856107a202b46768cdb1a0e301c0c9851c804b08142a880cb00c20ce406780bf00de01ac0138017004a192c37680d1074a07fc460826b072623ec051882f050e21642d985c3045202644a5894307c615841e880ad1a263b74073871c81a30ce41164071840a032c030833901a2249445187e709e633ac44985c109ee01c212ac27b105503460308633040a032c19c80cf017e01bc0358027002e009449281ff102220dc05188c118de09ac44685c3050e08a404c889d11360f8c2b083d1015a301c68384e91a2501c6038889c8197018419c80d101962494444833f040a1fba116c0bf00de171c27e88c081a30d5c32480cb9f4a2382030c023002e3e94457864906ae034443080cb194208b403081ff025d018603081ff102e02fc00b88c301460cdc48d422d822a07fc46a40cb86b603447d288af00c208b4466864906ae095c0308925111221840a081ff0196205a068cfa5115e19241ab822d00c20d4412a888901a2095e1028ca081a3018446188cd01a202fc0368027002e05046b2843b0d56375c6ed844719b109561a38924845b3e94457864906ae01842aa88510afa104446b88a906fe0e5c2e8888911b60b4c2b2810f04f620fa055c0ab00f507d609581db8986182c180407187ea222444d807100da01ac013801707ca22441e98c9902d637920cac56100ed06060c88dee80131e043c587090dc21be4004415789461b0a0a2c60d06e638d20a1c00b09f213ec1ab87fd0e89002e1ad893d10520e541ce860b059a181416f822909f213ec005814304ae01bc1ab81450c92250c42c83a506fe253c877827b20e21e020a2c5b304e1002e27c835b1f620e4400585b304aa24f401386090c0a0d6c1ce820103ea0634138825104923cbc06c400b86b620a411d893d0c1607e438b83a709e213ec27c82291f620e540b2815700162c544a0894517d62e9c5e88a75171a28ac04c8001028a0f1c26141458132121422887490e9e1ccc370842b084e0a7414d803b045a0fc415080e304f2410419a81950a5e0e0c0a281da801720a41ad81f909f213ec27882291f620c4c0058a1d14ca2dd45cc818117990c4e51e8b0f15ee27d40c08aee80170e5427d8829127a07e427c802704520e741d58605059a0d6c1d2820106fe0674677839f00162e7450f8a6917b606061e88099090a3b72005c181032e289c50884850a560f440058a2e830312741b383130e2614a429581810c7e17945f743ab89f613e41ca893d059a0e741ad8b8714160e94100837f033a33bc1cf8b7f0a56127478c439f8a8e157a15cc099090a0f44228415786b613c427c8fb102ae192463c415786b624f40138605073a055c1008d0308e60ad623a863e82af0e74013893d0c0a18240ab82490b863bec2d5415786b63eac49e860b0c0a20a411d81f9004e13c427c839504520b7c1668fb1073a0e440ab82b90a4a0f1c32482b4864b127419242b586b60e940c6837f033e09c42f4839f17ae2f1c5f38be917022e7c31f83f50a520ad21cfc5730f021c241b38365073e21245ec439f8ac609ec32e8a63093a299a12ac5b304aa0634138439d82520d4c7d88f1285870adc161439589f224f4305812909860e541ce84fb06a63eac3248b48873b04a441483c7072a0d4c7d584fb045219245228b2d03f22cc44fd8485013211443a48785206a2d321cac3531f5604a47d880c7127a181427d882904520e441ab8b45072a0f1c5928b2f167e))) (q (q (ReplayFast.packedGroup 6 0x8bc19e8172817f276450080bf141212740ba43dd867e0cf44b643cd9c4629f44f58ae305a208bc24e82d515d6158443f43959c4628c44e88a4b146e0b4424e833d05aa294c2b085b51242307a0aac01509de002c1bb8155072a0f7416983ff07de2db45a883cd16e50fbe1698377072a13bc71183f104f60fbc1698995067e10045bd870106fe0c5437e8364880316d431a87bd0e160d941bf8e9e87e313bc1bb8e2313362df45ad833f094614f46f78099111e06441f88b8e87ff282450183fd84f60fbe251853d1bde07f40c8842d06d6428c7dc43dd87ba2b7c5768ae5079b09ec251853d1bde07f40c8842d0d763ee21cac4ef1c4625945268a55146e0cfc251853d1bde223c0fe819114a610b42da86350f7a1c2c3cb8e1110f6240a0aac3771c4605541e683ef14022d445b9819721ce0e5421784970d750fbe169849d07de065c1fdc2d507f606d62b1827b03690fee4cd8b8f067e15842da858487df27f41f78a0887af09ec3db43cd87ba2b8c56f8aed0797065c24e839482ab27445258a4714aa28dc0cb849d1e5a158c0aa877082e307fc00a83c5147e27dc0b88a8d045e0f2c591853d111e212c27c8b2915ae0f5c16781728797005427783c50a1622b40e583ca82e3005451f84ef1642184c0058377079a262456b8b1d165602640b88b23094614f46f7888f03222ca41f8c5b50c6a1ef435981bc82e3050430988a71156127421781711652223c29486610a1d0fbe79490e687972c8451f8b23151a2cac56b849d045e05d20e5c84b03961df21e2c0d107962a7c593801503fe281c27c8a5113320d0408a905d0dde1c2400a84ef16e20b445ab8b8b04f63a9416b8191078a2de21e5c0d1164e0fbc169801509de2dc45ab8b8b14a209ec0ff8a0705ae2de4251853d1bde223c0fe8191171210b42b286bb0b9d0b5e217849d032e210428a42d5832e223c380852906fe1dd213bca4f0de62e12118cde103f905c624e842f0ac6184c2da86350f7a1f143c187470ede1e5c3d786a721de348c2268f2d1aa2173c48182d505ae08c41e5817108b6074c13b8fd8872b15a487341b58f4217fa095c12b024a0e5428384a10986381c0da86ce87df0ddc57443eb84f608821f4c53d11a10f761bb89ea825306440cb83c516fd002e094800a87b729f41a0897c87af26241a08a8c879b262419f837715ad0f162518dee877f09ec7dc43b383be05821d5c15300d605ac1cdc39b073b0e7422284431a550e7676f84491a5d01ae035848308861124605439b9a623bc42238ee0872f0e5c063832c836b304474281b4872b04ac28387111dfa11d41b44385954a08bc52b4015802a0e141ae8c6e8723081c14e438d826a241a1c2c015072631dc776885102fa0804284417d84be05f21c1c20701b101c629e807081270d446374017802e024a1b9c01707090d7e00b8d0283db005c0f641cb802e072a01ec017007905f600b817c86af005c7fe4347802e39ca19bc01719290cb600b8cee85c3005c44f42df802e24e215bc0171b690a7600b87368143005c0504257802e139210fc0171bbd07be00b8f508287005c7694083802e020a06cc01701b100d600b8034826b046c08b896c819b0f544c840159f4a00540668b6b043e0a72066c015026a03342a2888f05c1033616f8135056e050c19b8307072e0ddc38080cd05a20cb432488f116de07bc12b42df802a087e29e82de826b005c00a81350c4e1514847825f03f638fa09ac017002a07fc15b8347066e18a4425877d06ee087c0fc8549026a377a19bc35716ea2e4c19b8aef0932158c3b082d30c361eb21abc64911e22dbc5c28ae718f212642b182d310710d1e0ff8142866f2d744318b74865b2d745ba8b911416185c2b0832c85c3189c17043179af6148a189c8bd19690ade7d282b685bf223c425820500dd0ade00a8b27165a2c740678b1f07aa2cb429e888f10962ca40f78b2109ea01ba13cc64915cd095e5c1822315cd08363248a0482bb0d0419e897c829319245bb4023850e394c15b8640802b3e9400a8b5316ba2c745a78b57093605240ae85db111e1c043be852906fe2d6c56f85630c2a2c142b1879b0e1a0834011415d8292126c5ab8b5d16b215842da861116b61e6c3d6865d00461c343b087bb0ba21df456f815d0c7e1904294837f160a08362e4836482bb18143138b5119e618d40898339067a0c0454a414985a60b4456f83771529008e3cd87991b1a09ec5234015802e0f7c0ae8279002a176c44787010efa0e6c1cc8d0900462df44688b6116fe0f34572856305a618540a485b30be219247dd8b768293192476b8b77093215545b64023911e14a42ed877d00462da45b58ae1085e158c1698615160a12745af85550539008e44785290936008c5c9842f0a1e1dcc3ca82568047126c1ea870107320e6c44785290bb61df401185b300420a2c0a4842f0ac6143c750877104f628dc0aac2d30c2a1e6a0a4c0170be219247dd8b848047005c38083990736176c44786250292237c3248b851f76383200ac279002a2d845bf83cd16f615842da81ef0c922db45bb81ff140613d40118994802b09e41898b6916d62d9c2da8611002a1df457082d305be158c3cd879921ce292200ac01716d2158c21788c7119623242e885e1045a240c1e583d70f321e143c78f810b0e16241068155093a) (ReplayFast.packedGroup 6 0x3cdc1a187050ce20ca468984211a310aa615482b118e510160718e2e80c3018420244278b2e053a211c0c301a6082220bc3431e6e1c0c6168e471885102e3388328880b10146304407903643ba202cc5b082631721e2cc7f0b9231a21a2c3450e0e0f12030c0610842106c73a406180c239ea200cd0b0842341a1ffc03b007200021fecc07181a104c60443e79c9a0f9c72d43fb98aa317a1f8c16b126a0fbe21084171bd9069e0d383a487bb0fbc01b43db87b60f740b48c2d050630ba1f7c16d02d6354a1f4c05d00be0c1217ec3391a4e0f1417e816b1aa600da1eecc150506305a1edcbfd02d20002042c085175a0a0c60643d7996632b42e48c70878b349c19482fd000104b634d90db025a0c1211fc23f078a372464443cd9df23bc42e48e96806b00d418043c7822e0f1a1e5c5b7078f0f4c45c885c878b34442098c82873f0bfc180805b1e810e5e1e98d3f0f6509e631282790c190e5617985f70c690e361d48110826b04d41c689d8870b026413d8d1c86db192456141a1849210320afc15f02c204240d041238c56048a1b5c393072d09e63028278869b0cec3f642ed81120bb2161c36d0585003606f800c866f0b6427042b791b20ada0d1c0d30345044620d811082ab31dc19b4137820226140af4103820610ec06a813702a909e630582791bdd0cc61e983d1133d052606a8148824f170c2ed84ef04be049a03bc3510c16129c2528076865f39042a5832c86570b4c75142e582f207b209cc39302710b8e309861515fd0b5e30a861116210b5608a88a0858b07ec0be42bb8c2a245a118c3a50da60b82106c27304e208ac15d83a483b306740f38137060106fe23381d8836b19244f8419b87261c0207dc2d307ad008600a819b058a06d42dc85bb01f6008478b8a2914e62c445f98ba509f202644e2833f06a23a7c049813f1f8208345a341b58b7216ec07d8021177628a45398ba507be0f3c04c863306a204fc69540fb802a00842dd85b9159603ec0cdc1ff058903ee01085bb0b7228a478b8b1117e629cc32481b5059e066c2778bcf174a026407d8b4704f60b5c5ee84f9046227140c881be859b046c476419b802a00840cd85b90b762b2a0cdc2c503fe066c2dc85bb00422eea0cdc5b90b76008478b8b11067a0b3c2dc85bb1452046c47683cf033502b630080ac858b008432481b484f314f40ce864284ef19245844021804216cc127c5db0e02223c1cc81430be108c6251855f0a4a14ec06842118bba12442f8420d84f6343a099c133000102b6303853d05c602b20f9c545108d06f61d085e30d6106d62dd87a6831f3e2449b41718c6214120aac55f08e6040a0a4c8771c26157a081c4a3057e040c292404f809e130a01ac12d0069048e30384e70b5500d60918034821f0dfc087412b849e0cba093c3f30be100567d2801481a30cac67c40bf84f60b5a00ac015017e03441c98b5d14ae03ec0928a0b013232140c88127154a02c457781bf108a2672058c3930c52212c058877c824f024c068c0bf024e282c52b8b2d171a00545ae80d1154a0e145c982d10132158c13d829b02521b641b5878d0322065c2e78b7f085a42b2068c0bf14ae049c5058b5d013203445968b8d002a002c0c78b7f032e06f435b879521ce2e4a093c0bf14ae03445968b8d002a2d745c98155154a0e140938f1715dd049e13d81291b520dfc3808b9105a60dac0c8861902562dfc251867d073e14946358126825709ec2b190e7085e1e646d587b68253158c386870f0f0a1b743ca85710faa111c2e740d1817e2cb45c688e3002a072c5778a5705a607fc505812909de2dd45ae8b9304f60b5c1b58b7f0e1e14f43ca8230816302c47c540bf817e00541c9870101f603440958125041a19245278b5517062a7404c85610b6a08bc2b7878b18de1b8419c829b02e609d4166810c8257024c05f40d1802a02fc06880fb80e2321443281ff019f1b0c0d780fb05c902fe78b812b017e0f1400a8149019e19240b84181885a08420b8ca4f16ee2b9c54e8181045e128c19e8191069a14943cc842d077e2e120a4c0bf025605c40db8015001605240c7c2c50a0d05c609580bf078a00540da8279019e083432482d316ee2a740c084a3067a064413b867d078e049a095cf1702e202fc1e2812b031e065c13c864903030b4c5278a9d067a08bc0c088952079063e05f820d078a02fc0b8812b04f207e41ee8649149e2e145aa8a9d21ce219c6a44181949e2e0c1988a9c8257031c05f818f04f200541e28171001602fc0c082d5032e04ac28581f30c4e097c0be84a1087a030c0608e35036219245aa90a717090b560cb82d30c2a12741fd4181830200520f9c64916dd06d600a80bf0303002c095820c82e302fc0674155801604aa05fc3c503fe05c40aa80bf0302212c1f481ca830300540da82d505a607cc169822f067a0bcc0b986ef0e12060431285db0e0202b41bf8cb116f906065c78b7b1d4a128c0c041f383e60ff454d42d589de388c53e8ae5045e14f444784f915d60f6c2da811c836b13bc7118a3113a2293451b833d0a7a223c27c8a5312ca16d408a831a817f05c40ff801509de0f1405f81cb1032210c46788c50796237a05fc3c503fe05c40aa801509de388c1ca83cd017e065c0da849d15322dcc117833d179506d60cb82d305aa06d41108b8f02eb)) (q (ReplayFast.packedGroup 6 0x87e2f0821e83e7189c0f940b18162239a094c22f02510976472863e84b7150c1c142579b0205cc5f6422b8c2a09da033c4a30206019c115425387a20052125c2e9078508ee4828c4908f908ae0818876844b108c14542198a8a212a10ac24b05150296052870c83eb28cc1958a8e83cf046c2fa875b0c6907662a28cd6835b1924519419f8c221854585419583ee0e42081c04b0205060e110833d085105ae06a81ad0a4d05a65e88bdf17ee35445d3416381820b9a0a9c9bd085e26aa0a6cba717be10bc5fb4023844a008a0a4c3990bcd02b625180ad04f104de5328099173104b660d84b8824f178c322406780ce381c15f40cb806a032a090c485085e17aa035c06b17ed045e5308b970132286a07fc571206a15845fc40f1932e0ee42b340cd9e6a3f0432040c98362079c20a40bd81f23582059c117032902963df8634812716dc6914085932603344cc407790b6348c4e54073984e060c2af406b969209ec53a4067989237c40a48368806b00d45de83cf07a62e9a01ac3d107a62e5a012c50110461422005c3510016053421c800b804a07fc01a800b0c5e2acc01a802506a236640598508806b3c4c01282c5001500960128351001600d42c582050c5e0b642778337073e00c425583331e62096c1298afc806b002c01282071e2605f2012c00b194a00941a48351004a08040058035018e05f201ac18505b500961bb850909620d441d281e1041202f47b483f3084607bc00584c505d6029401283e903b60c1416d830106d2005481c81d902c6049c1068e83045617a401a83ff00d6019c17e816b0cd619b43388feb1f9a1c141218343061a356407b812080cf0bac033808b0896021420d8077039e3862035c3ff00d60bf433586730e4e3fbc1ee80731b7636e46ad8dae80e701cc20d82ad080a373a039cded1bea41846f9406b80ce018620d8dd8806b0bb4175803500c201ac20b8c6718c2310409b8c5680d70f6c0b486e3185230546108739051d01866478067188a04dc63a4035981e30bc61f8bfd185603fc6164025801614242508351074a189c0128fb7024e067a012c00b06a20e9404981d90a120784211867d0c4e029425084b10412036c05e8f6907e607bc175826b002a08ec7ad8035050e07d403084db07820bec012806b00e60324078816b068a19244d240f1842a399a064c3ff05d60324186816b0561032603380c920a20a8c3f9840480e70ffc03983ab01ee1a44090406b80c6054c03580f104ba11546e08cdb1b4a37346f581d3001903c601b812d12cd01ae6f984211bcd0096035821901e200941868256804b009403340f1981e30e461e8c3517fa30ac1908c3a80c301841f7823f061a0f5c078806b0471095e07882398c922bc210cc3c518c2304c6208c5f18020c8462d40a5814a26140ad41f5896a00c421f41db89822c4a09dc58f09ad04b66708dc70522374a03bc0f711a62f0a039cd9d1b263642005c13b001607e4039812d06aa171c03b413b801607e4039835503ea04b60ff850080e7002c0ff850680170d44142800b00e603bc0964137839e0dd203bc6390c0a1304180407380e601dc13540f195ee0eac4c3407784ae01cc17f82dd0c0a162c13981a70ab2165431f40738476095c103828506ee3c4c03b82710bde17a411c803500e60ed41db855908fa0d7a045c35318b1021620d844b02ce376203bce9f04720b940cf4073802a0ddc11c8e9f050a3c4c03b823b04ae081c05181db05f615741be82710bd21564144800b026e154417580730d523a0c030823f07de0c341eb809306d60ff4154813b1c2a114c04383f1010a038445b868b1fde3f1422482cb1e0e3a1a039c37704723a7c1428f1300ee08ec12b82070146076c17d855d06fa09c42e185e90ab213dc01a83a70512002c09b855105d607f40788f7b0816183c1b5845304320adc1b780c9011601cc10a82a305961b94371873b0e7210d421b85d718a20e742868e28842b398c734825d18b1022e064836f01160c3c3ee8215079a018c1518421073a1a2c0e98e16856f0ca415b833f1352271c4db898f1376272c169832486530c3c226833f06520c340a9896712b2268c215898a8653349c03183c508020fec1f38329084241046d98e5103ae0cd2226c44d02d60c344b089ab12d60264200444d82a628445988a5d173a10ae13d81971b4108662a882190851102e142825703b60bec1bb8f1300ee156411c8e9f0aba0df413885e90c7d0df612d819f06fa17c21f7c93507de10aa1a1c16b06850fee6dc8e031caa397468581cf00190fc60e981d718550f5e1f882b0878b11347404219861e086406483cd0fba10842748e90861f0f5c03583fb05520c3c07382cb12261232187c3c518f5086610c816b06860ac4382840b0801086610c830f084236cc2748dc0861f36e42748dc6856f273c1d58baa85130a2414680c301ae0ada042c3fd196631f40428c3b08ce037c187442b8b0230da12bc2850016141c62685c7085500d612b8034889b318c2108e78889735fc6bb8f9d1b111106220857b0afe3bba220ce650af239ba1a9ce65083639a209dcc9f027632a2142c28506a60d4421ccf6706090a161428ef706a70d4c142850506aa1fdc215ccf504190d4e14285c70a090a16215818506a60c0430282851dd110ae10285c709fd105e18684168563) (ReplayFast.packedGroup 6 0x1ed2142c55912621482136c0c305810736207840d018a0732025c04b0819095e6228e1d0836386212acd2d180a106c6984253989609b2124c7571fa108ee761896a8257180c0954231839608c211cc02f003608f211bce6508c639aa118c34f0a0d013e86d80fd009d08ae5158b4917be053403581971c1d08962958d6a83eb184c3088bc883db08f44a48c24837b17f42b941b58e1217443bd8da8835b28bc08d8bc0833f298408d89d481f3000407c82951add012e025824882b3275408a896a802305640f180110fb104ae303860b0255066e1e8823706450026117800883270c7c135418386723a520bac05b047904be83481c2819b002c037c021019a01bc0ba8649025d05d60fc8004825f31940974173807a0ad2076c0e701c63222059c5470bca221a037c005019a04940638015016605cc30a86350f7a1e0c037818b01da24a4324828880df0884494806e82e7192478e8a8315b628e415e825681db29dc1918a5a819b07fc002407783023ee2002c00b0009019e01881ae800b008403b8067000a000c11480cd059e0cf432485391745033603b8005047101de0108067000a01dc0664009801243ba066c0cd00ce0014001822902ea000c1148af50a720b440cd8ad8819b019c00280cd00ef081403b40cd80ce0014001822902ea2bcc30880cc80cf0014033806f8c922aa2033c02100de001453f8067067e03444b74067800a000c11480670f7a1e0c877822080df00140018229155616d47c087870f8629fc033833f040a25ba033ca7f0c2a18d2002c02100de05cc0338005067a0ce463780150c9203b451c4005800608a41a0833d067231bc00a83d1000a08140c18963001225ea033c0670672000c1148c6f002a0f44002878b0dc219245198a8f01320fac14d412f99ce2a0a033c339000618c463780c7050a10440b885c303da17bc11882050a82180c033823b0a0a130c02d8e7f025d05ce0b98003045200541e880050f161e1c37c87c3072905fe4cb894882e701bc001817f0c9205cc56285c30e0208841c98f7911ea28cc1c28a8e82e71924541861502e505fe00a800304520f4400287870f8618d415d8555150105ce11480cd988e3e02037c02100de05cc066833d0682255427c81b4819b01bc0b98003045203340da82cf0a72192451240cd800608a40668175859e18543e382f2819b08a427789ef0c2603344f94173800608a40b9833d068227b40da895507aa13d42b989ef02ea1e220b9c003045205cc0da86150c920c4c509417382e6243c37a878704a615ca0b9c9ed07aa05fc2b989e90f1221443b0886313dd01be010817313ae0cfc4a9819309f201ba0c9c0030452276c32483d513be15cc27a878913ba05d63b0886282e7275c30a800304520884066cc4721dd01be32489de8007000c03780cd044603441158172819b01bc00180cd02ea133c1a34175819a000c03780210c92002c16b835b18de2b0c5358b09167e0e3c19e86350f7a1c2c1c4836506fe2112066c1750c520d2c637806f0006002c066813f0c9229ac1518389192505d6037800305ae05ce010800b02870f641b686350f7a1bc432482a881db0f440764077867a0d044bf400380421924001807701a30d6c63782230b86031c127407780ee000c1ad806f18de034452c88ef17422cbc117834705a205cc19e8af081a3005403783d102860d1c0684143811e214c4138319050d03461e8819f071e03440768a6d14720c8c19e8c4681db08bc6b9878b0df222d4586800915b503464f88a2302ea274a03bc06f0006002c55489df10e601dc56280b38b86093a03bc561001628cc04c887110da21cc1ad834718de00545418a8f07a20c8c3c087890f161c243c6874d0dc23c44110827b03ea173414c819306e9000e3248077016601bc4c0834100de088c2ed87010b8617c41c98fc101da000c4e98a411472045430a831a80ef1924059806f01a20c0c3be85d1002a01dc1e88a59134a0a3c5074077828606b44b489c1131a002403b41ad86820a3c08a8a6d1482184418d4143944a27e412a89d281a3067c63286350f7a1bc40c589d312d20d3451c40b3801601bc05985db0e02170c2f8839301da089400181ac816701bc0598649001601bc55489df10e628cc04c82b1060618a4425877d037a2a3c06680d10ba2088409f814304f6346468b844310550ac6037800b158a1844554897115060cfc31a87bd0f060ab619180148167002c3248aa913be2ac456280b312e10aa64df8a21069a2c22151c9bf06822b0a147c22f068204540c582f90f7a1bd431a87870be50a2652c8d4d17410a1e117809919f901be128806e810b0cc404242798b863922128c559109501be13c85db04f201bc19c85c304e609b42f88251040a081c24890db03ee006406c427980de0ce413c828598de031c0ca427980de0ce4318800b02e2104463780c7074a17bc102823103da019c301863b04761414261804b081a10fc23e406f84f2176c037427980de170c0b8406f80de0a142f0839304f10a16782819484f3031c170406f82e2081403741718be2124c248836b0ab61912037c06f02e200540058559082218fc32286030726031c2f782e1074608ec2618f670096103411f4171882205c2037c3270c620814033c0710a7a002c033806e81a311cc0684277801636da0dfc2b3037d)))) (q (q (q (ReplayFast.packedGroup 6 0x2e476390950f6904c60ff8024825f098406e83ec822311ec06c40e99cde0a9c72b40b9801a11240748d04804b02e40c28024820b00342238c8104da0d5c73340b9817239a42608e63020700540068421030e316205cc00d098235a405c8805002903ae64689b481b7038c72b4013802639a411980131cd2059486a80b900fb157402f806d875a142202fc55d004a1db430184c2808715746408208804f15747344013804e04fc0094027804e399400981c91ace010c62c81671b62011473183a903be00ec02f84c50221017e047816500a308c40b04045801a41d2021c16507ee004a013c01302ca0fdc0138c58807f108400a4027802605948248d6702ce36c40ef84e31e2e0582009c0131cc61a74013403981c2122c04e40278026398c138826b00be3164021800b1a0a059400681511ace059c6d881df004e399422b8039088a00fc1f1403980723fcc336867901c2027436f81b70aa20822013c3b500b6138c1128026808711fc0b2800d118203f462c808b04d60ed418884bd0982359c0b38db100b6138c01340139a0a03840b2800d0892004c2098421083e399462c8e6d04ce436c716801f1cae0a5404f84810cfe39bc7f782a7058d004e0098c591cae341403e84490cf61d54113809f05020a447168e6f0482393a013cf610819004e6828449008a01b400f80511c5a009c736856b1cae027c021867b00260ec2061c0bb1b61009e224804501c2059472b809f0cf61a0480b87250eae0a0473784811cca115c0138269091212c426285510a0101b60b2800d21b5019600680fd1cc60794262826f04ce39941fb8e2d1cae341414a81ea801b0034032405b8212138c05d403f876e399a006c03f0206182430280c101de316402d8e63001a05940368db102ce15646b384c10a01003602d8e63018a030c72b80c103de34140778c5901e639a400684451be2399a006c00d04c219b433c81030c0a182c04f8e2d00be09da02dc0c50186395c06081ef1a0a03bc62c81030c0a182c00680f31cd2112406d8dff01d60fe450c81b9052a359c716805b04ed03ae06080c3018a07bc68280ef18b2395c01f81030c1218140b2806d1b62059c2ac8d6701d60a541488e2d1c9e0a6436b40eb81e639a4224812e81b7030406180c503de34140798e690892395c0778c59007e03ac11386770e4215640b182630a16036a075c1030c12181430580c3052203aa06dc37b1ccd00fe07784c501b6398c0798e6918b2136c732803f0719036e0798e6901b6115c7ac8e6481d7051472740db898a040c0798e6901b6136c26f8e651b6203ac0778c590bf23d8c1218dff03f60672075c0ef02ca040c62c81671ace041402e84c103f604c206dce611cae0a940758d0501de316401c8087001a036c26f8db103aa247a081c0ef01d6341409a8e6518b204ec0798e6908ae0034081413b80ca03ac68280f31cd2111473384491be2398a09ac06501e6031409a84db1fa6053c2d185f0826b136c2138fd280cb03cc73480c50182030c735845901de07bc62c8d0500ca00340798e690207036c80a81c280cb01940818e650182030c06280f31cd207bc682844510ae399a081c0c10186031473581ef1a0a04ec73381030182030c06281ef1a0a395c09a80c1018603140f78d0501de3164097c00d025e089a09dc0f31cd2395c06080c3018a07bc68280ef18b2116400683af088a04ec1c5867b0cee405c39088250a5610ca09dc0c3026b0a541488e2d1f8e393a081c0f31cd203142248c6b1cc501f682081c280cb01940798e691cd6116400680db01de316472b803900fa092433a400d81e639a40068e6d084a07c2006c13501e60314006859301de040a006c135018a070410f8e631e763ccc2ba813b09c636c472b800d00cb03ac682400d81e639a47378e6b03ae019422d80db010e06fc73082c3001a393a10fc0f31cd210840f8c0ef18b107060798e69026a03147ac84db1cc61024210801f1e92316209ac0f301de022a094c4df1b61040e62c8e690116108479d8e6281ff0b4411790ef04f614e43c083390e12314c1d2406f80de08bc0c1853880ef07e486d4055826a264c4ff8115152d00065d482bb17ea00045f78055090a2e4202ac2eb121a1e7453c8077145a026422887490f0a03fa000c077145a002c5698bf5121a2fe40008bbf0c6e24fa000cbf517f2158c005890d14f201dc5168ba9013200045f1842f0f3a23da000c077001601c453c8a2d1752026456984a300aa13e44e68103022a000203bc1ff17ea070458c8077177e29e45fc800b15a60b3c332876703f23aa203bca791752002c5698bf9024a2d2c094837f03822c645f782cf129a07c410f8bf51c82158c03b8bd31b7e2f8a094c1c116320b3c13d836502522fd203bca7904f62b4c16784a30ac624343cf870d0f3201dc19541c1838225343be81f1043d07065168ba914f2026415e86f70d720704516800b15a6253408a834713990af653c83031696002c56982d103060bcc1178bf4837704540dd42bb80162b4a15bc18306762bea15ac81d019a0c2a0dec11b03790ac60c183d8844b12f41f240f9893a089205ec0f901790aa600e8e3c833f067c51a415d830605740c18aef06762672151c27b1946417214dc3ff00f50a660928c4a851f08bc0058a8a80af015c48a42898b26412a143c4550886) (ReplayFast.packedGroup 6 0x9e01180171cca00b473380251ace004c0148e69004e3d2c62c808b007603940294027805239a401180171cca00b473380251ace15440138177203a341401c80e1088a3b540dc84191bfe01947364027805239a40168e671cca117462c808b004d00a62ae801703be00340bd8208804f00b473380251ace004c01d80e5004e01ec73186750eae122422288151a09008e262801703be02ec0bd802900a1005e732800d1b6200f400b84c5099239ac0c6864f036e0fdc34e80251a0a017c01c4017807a01140128d67005a399c73280230d321cec33c827f0a16005c735850d1bfe011c0db8040808f07742de81ae802f39940168e671b62011401186990e7609fc28586791fba00f400681e3008e005c72780570c7a39840348dff035e07a400d803102a901a60128d6700260d8c800901d1a09015e0f1800d002e393c0128d6701ee06dc02b8dff048a18f47304057836e00946b38041838a341472b804101be0272023ce65005a399c1d7845d1b62011402b840300461a6439d84350d3e43b401e80251ace03dc034808d1cde11043ee85d31cda099c71680470ca2082c03b8dff039e3c8c730838706c20a3203bc069005a399c04680251ace03dc1d780470ca2082c0f1873b04fe142c0068fbf1cc207541c38361195e06c400d8076804700b47338e651b62011402b83af08ba100c01e80251ace03dc034808d0026003410982431d9639ac6ff8e610122020c2208e6d04ce38b40238023086a1cf4329820b041e3efc7274023801a0244041802d0045015e0128d6701ee00b473383af08ba004c00687290e5a1cec7b184350426090c7658e6b1bfe3984048808300471f7405a83710c76008a01ecdb11cca00b473380251ace004c62c803b007a015c04a882480af00f40128d6718b201146d880f7005a399c73283af08ba0234009808b083a39b42f68e6f00ae39ac0eb82130d321a8439d8731086a100c2e980db0e5500f662c80451b6200b47338e6508ba13142648e6b0102022c1fa841d059239b428585ed007a09fc73790a90e8102060128d67007600b47338e6508ba004c02b8e6901ca405403d4057801a202a022c02d1cce011473480811cc6111c6828fcb00ae09aa04ac72d0e623d8c33a80ab178502060228e690d3a08ca022c02d1cce11142218d05008a398a03cc1450d421d5c7a6403d8bda03a2016c0b91cd201e409a80130206398c0168c591d8e4104072806300f200340408db102f6041c0ef81611bfe022404a81d303a239ac73083a10079025622b8095001a406c14f80d908ea03a2040c45700f2020400981031cc600b462c8ec70cd63fac82080e500c600341098e6b0ab2098c01e8dff053e02240e7901a810300946b380f501ee030a03cc1031cc6004c03c866b1d8e3164016c18d005901e626281031cc61c9c7f582691cca136c0a28e6a805b00b41fb8d048087137c735402d8206398c0128d6700f21314040818d0086399405c8e6900720384224826908ae104c0db81b9202e37fc3aa82350059010e02180e1048e39a2021c081001a063403c84e31b62136c7358471098a00946b3810b036e06e40218dff1cd2116409d408180f2131404b80870206398c0128d670026003462c80dd020a06e46ff808108e20ef426d84e306e639ac6d8829f028a03dc0eb8f630e5619c4233907d1cde1204736408198b213140818e63004a359c0098e65100a0a6c33587271fd6020405b8237178604a2082cc59004a359c0818e630092004c01c855d02162014082812e8217091c01c4079804a040c6b380791bfe06e401c813100bf15740c6805f0a0d01e604380251ace004c0838db101ee042c73581d7023e0b7c14f86a91cca08dc26480790e55047e0838db1021639ac0128d6701ee040c73180131cd2047c09ac6a91cc9047e20984570426132435087310101041e08380ba80f3037c72b40539db201ea01cce69004a359c020813500f2014c73280390d3a398a01cc4570071014e0128d670082004c26d84e31cd636c40a280f70d3219e47e684bf023e398c25880531bc501e609a8e6901c200946b38041029e39943548e67088a115404e86770d021c843ab848d0d3a15443548e671cd2004c731837b0a1601e4735852b031a268203ccfd708ee01e42a7414f9cd200946b3804108ae053c73180398892104c01c414f8d3a04d673480251ace01040098c5907f2398c09a812f088a040c73341359cd2004c62c83f91cc603840458425026a0ed47ac8e6d1cce09347359029088a19ec3408ff90eae12342a88145029724142e083b509fe0aac2834145804a359c00984c509c63b9c6d84103826a040c00a847f0d3a022a09dc087004a359c009800d01ee075c395829f06e504d61db884e826300946b38dff037231640098e6307f2040e73480b988d2071a02ec05d076a02e402983e4817339a402e83b50d52399c02c8c5901ca00946b3803b0aa2004c7a68e1f0ea9016622283e100b2341202ece630aa239a42ac8e6b08b2017462c818d0a0a31340e6405d8026108476380e50791009e7639095050d009605c80251cc601742608de2804b00940818026817300340c38c591cca04d4734808b08ae02e473184c10172398c0728131004a1544009800d1dfe28ec68283b704c2399c33a8445029504d62ae8024817304c401285510026)) (q (ReplayFast.packedGroup 6 0x170c2f78023034e00cc4cb823f02fa1032011c01f02ea05fc10e821b055e08fa00ec2a902ea069a00cc00d04ce05941fb80ef21b6007414680fd1ece3e9400280150032000c0078023146a297453a815907a235f2011c005192602f408a893a801f28bc4ea800f13f500667b381ff00d90036006802300560064063823d04f1008e127800d801a3a54106400d804a3e94002816507ee003477b816507ee00947d280050046008403c8c9300d616dc596827b1725008e00281651d7a34d474d87e105061b9433c8e45004629d404f90dd146a295c0db811507a2361c0ed8ee4801b00040108ebd1a6a3a6c3f082a10506290c53b86e70dca09f4821867921a2003412c80239c8a43740db8002800b008c19d833f1b5a0012012c35904a5008e0b280230b8e02041a08165004600942e18000804b020c0b280810682060c58a8561007207fc0428024807305940118081068200f40c18b150ac216cc029803902da085c57b403983062c542b08038810b045401cc183162a008c2d98339007206ac6378adc8103059401185c70101020e0b285c7004502060b28027000901ce278807303e5019e0aa806706f101fe31780f110d101f60f1811080f709942f8407994ae16dc53a4077903a0f441e98085141a0454553401183c2004203ac5b7033501c6079880a802f079c00b406f80d23e9456440699586019678b80cc809308bc2b182d104f6414c3e788830dea1bbc02486dd0f2a1c243ea8ca70b9a173c6d480df0372111c159846103a2408a02fc27b0306417415181b50ddd014e029800480bb37e44358c9080b7016c5a28b2500162cfc06685bb151e29040c1818b0f7a088c31a86111681016e59f834f00b603345a2405b80162a3c2e3835d1f0e18844ad83a5071e263402d8adb166e05041bf8de9062a1bfc3b5805f166e33ac47e8b25051201746ec405f95b62cdc30d852919d6134c592805d87ea17145a0405b83060cec56d4059826e287202bc96b146a0464530402fa16614f401781f705c2081c09380d8805f02cc06a80c501ae14f4425807103fe0c5c23a81730c8a002c3018285074600bc00d8f490472069a029c18306762c3a027ca3514ca013c51e4039807228f2027c2cf0676050417a86f70d4e05ba023c9ab137a010424e80f91e4217443b88da30efa261a022c973008a3e944bc4045819a1f94324897100ea08c2021cb4d06062c6a020c153139d00fe12a8257037216ba01dc9ab1c36258201cc28f1629001619c8c6f001600e40b28005007a088456785b3110a060c5458339176207fc01283c7007613bc55f83b3028200fc000804b07ea370c7e083a4807f081c0fb814902f2036201cc00b15920ce46378bb1007e009419c816518de002c01e818301360e947b48fc1007204fc1f98099090a346201fc00b02ca22141628506800b0594002800b110a060c19c824f041a03bc0be8506805b040468d815e8047060c0058023004e229412781830046002c0138339013631bc56e8b1b162a2a2c000815d0b6e03fa013c183019a0f62002c02709e6002c002820703fe00b201ec15d154900ee15b8ab8805b060c04d8025014e00e404c802c8073060c557833b15ed00b62778029861604ca002c00b03fe060c00282b0804f002c0148023005a0cec51a80230a0a00b401480230676009c0ff802500722a4c1698a93155e2afc11080bf015a2b0201cc029004600b419d8885004e0ce410383a504220282016c029004e008c0c188a506720b92014c00b067e0d040ff8183000a2a12013c1ff0306009c0058029000a0d045424029804614140ff8023004a002c0c1802715160454581800115de012c1fa80291b3616dc58a402983060ce410682070f91009e011833f0676002c552833b067e008c0058abf028200040ff802507ea1414025800b03060ce4106809b07ee3814557809919b90096012833b067e002c4f34025830627d41a0800b13ad008e19c8cea803f00cc00f823c802f297c7d28bb9002e2ccc18180cd1769005e0058ab105a22edc010806f1769004e1978658801b00340118e68801b004c731800d007e3162009c017076a009c262840908ee39ac2998e69189e24140068c59005a399c009802500b605ec0f283b3025637fc7b085270a1a39b42128994804b005c23b8e6b001a316426285331cd203947378453004a359c01d802d1cce02340098db103ae395c15390ca804f00946b3800d18b200ec00b8013004639a407280271eb239ac1dd8144804f00a400b814b004d00a62a8800d18b2008c73480e5005a399c00b802908ee39ac01e8079007100f60118e69005a399c00b8013005211dc1da805909f213bc0fe80ea8073005c009805d09f22682014c017076a102427783de804f09c4006c023005a00946b38013001a063434e83f71a0a0e6c005803912de06dc0dc811b1bfe267c0ee8157009d008e1238017804a005c013802302ee435403e4023804e31640118e65083a17bc7364023804a359c01d8023005a399c732801300fd009e0148027036e00e468281c501163fb47a440299cd200a40738e56805300b473380231cca20943988675004e06dc01c8d05011e39a400b81df004a359c009800d15f231640bb80510052110c07e8e628053005c0168e67004639944128027036e00e468287290e7607146ff8ce30085) (ReplayFast.packedGroup 6 0x18fc44785d1000215948528a74807b251c0be80c104be189c005803f095215140ec8219111e0c24846824b0875009e5f5850b00162b3c01383930e020094181814d00022f4458a801b0349009e285803d0002223c3128d09042a009a01ec00b159e2d24168850b003600f45e88169093a185c7cd403d8036142c0a6800b159e2d24168803d17ee189c12f843d008617443be8b150c322c1424b8e35004f009c064822a80872e9c2898197145600fe0ff8027896e251c1624005804e00140114031959e2c545e881b3145500b6005800480573e940018031160e00b40058ac117be29a41178303167a414c37a8223002a1e1c0154031802a00b40058ac117be29a411782cf173a0f444418be4805b002c0168005004100b60168003006100b61a7802c806300b41818b3d17be00c40008a6900162b040168183045e414c37a87870077352c00a4031844600b60168fa50062000c50f8b0717be2ecc1678a69023608bc17b86f50dee1e1c3b0801507a60624166403987a60052018c003005a3e945ef80311f4a29a41178b07059e002c5f284f900460014441801507a22e72018cfa5143e2f6c534822f002a2f942b18b9d07a212142b888211e2100b60058fa500062b02014c00301950066491840d095a00c2003c0191f4a00541e9800b0442000c51781ad09761d7c3b187870df2001c002802301a2024c0004007800e369c021401980063e945e040178c52000c00a80170c3a1894000801b003200bc31381a90052183c0658039005a16dc76b82cf05de0e5c5814039962a34ec5e840178c3a000c31280010c4e00a40058abf002e2b3a016c02f00060f4c2db812d10761d644908428805318743128003000200640178bb30c522bec3138baf00162ae45de85611e1a1e04530822f1a962daa010c1f90045006e2b0856517ed006630e862709fd005e11086af1549003e1c98845072631dc007802f03fe081c00b8c6d0c82068c03e4017801e07fc7d28003005e0c0c42882070046219400586051eee06bc00d80a3002e0c2c01480030016045c00c80590c46013c57b809913e9005e01780ce801f3e9401285068007002c00b8f17019a003c0018125018e085401081f9004e00ec01f864900720b14016403997ae2c244958be9173e29ac4df842f071237147588e8b027a17a42f78eb300723ab201fc00b049610fa01dc021001e3c5c06680170016183c31386250c9218d40378bd716122fa45e38be71e1e1eea007c1ff0007003c001803f072631dc01d403f9e2e031c001800f007706540b840038076003c00180211e2e033400582d70c9201bc584833d0c6a1ef437888b504520d6c0c682728077000c0108f17019a002c16b81428007176c001800f02e1007e0bc8149072604e463b825a80070344312800f0c62002c352888f0bb6048c0018f5b03da1422007c5c3002e002c2f485ef000605fc47a877d0452007c03d80cd087e31bc007803b004e0e6c4d3403b819a0b5c2d9800b040a00fa00bc047000608a4010802f002e15242a28045001601242ed864900de016c01d81f5023a0a7410080268093011c001800b0452008401780170a8a01143be80cd05c600fe324803f00dd011e0fc80170a8a00bc3524017909601140638017008e064401080cd005e002c3248069161229ac5f4805b067a18540528ea4808f148412e85230c0611d432181fb0659005e022800b000608e44988016807f2c2401f805a802f002c42580cd004200bc2af864900d2288400b8b08808b00bc0ec86310a0e01061ad8c6e802f0cf400b4031881a3f4c207803102d50046008805e807f0cf408e403d81a6035c1cc85e31a3d00ee032892e804b189c66b8c850726076409281a30a9a06bc543802480230044024403980220dd201bc011218100ce5d58a5d04f62cc2015cd4b00560f445cd402ba06a352c5f04025836206bc00d806680470094283802b0e2210b4011402b939e27242b180251386002c0228041008e26e4011c9cf1392158c4d5800b101205f411d802303f600ea012c00b03fe00bc01d80411356273c4e4823b0ac6008e47b83d113390076829886721cd006655789e7013228d2008c00b0099003e637800d800a05947d2800d0b86006400e8023001e07fc28483a503fe059401983ad02fe064c03f400f804605940028fa5001a0064012802b0066128400e84c30b8600740c7893108460a2c7b48f3b002208240f780f302fe000c00a803f001d00ce0b2850680570944011402582ca00147d2800d0b86006400e8023004a35dc0028c1901c6018c0b28509060e15742ac85051b063614262818f126235740158d4f09c616bc00a402b811211640eb88bb06ea3fe46c483351e6a35c2012c00d0b8616cc7d2800502ca0c2c0a3805512be207430886350f7a1e0c03b885a8047008c7d2800d002a031c0b28005003200742e18025040e07dc019802b0aba1564076803713c2116401c84ef009608fc77f8255010e00f414f82cb1fde22dc0308c30807b265c0bf8c0280730ad41ef8832806701440ad8f8902121362012c165004600147d2800d00320092015cd771b96059c63a40258a0e14242508f69002a170c0e38627004a007c0bf80af047d00961358fb7034d008e0b280051f4a003400c801d0b8607fc036899702fe069a00ec5c31d2a00740fd8015018e))) (q (q (ReplayFast.packedGroup 5 0x16dc203401d805e00ac7d28003003a17442ed8001000e10bc48180538f321e14156401d803a1b4c320820706d500763be80151f4a1894000860f0c0a00bc01580070006158c277800b06461e043c684f921c6001413a810d00c20074786849d0e3e008a00ec05100a60064117801c806b001c00a800b005e10442aa84ef0056174400085b7006a08b4024822f009500361e981bc8007000c0064033800600ca02bc00300ad018e001819e8003000c000406180062ec202fc003035100d6001803480b3000c3a94055800620b2029c003167101460018abe809f000c5cb404d80062bda025c00314b901260018aae808f000c5cc4045800623e2021c0031421010600189d4807f000c549403d80062a2a018c00314c100b60018a70804f000c598402580062912011c00315b900860018b34803f000c4fd401980062992009c00313e9001e001800b04420034003822f14f5001e001800d001608840098a2f12a2001c01781cb00562c6c1678019169a065c00f8003000e00bc0158013145e00645a6800b0042088200cc00312a2072c58d802f005600340098a2f001608844288bd5093a0814011834d0dde3b3400c40078006002c1108013145e001c5a6802501622f5458d81b30082008a003c003002600340058221145e0b44003802b032e007c00180218046001416a401f80060d6c06883a5000200541bf8d4b10be0d9a003c007032219f400f80d10a0d007e001800d000e064433e8bd517e2000400a80751755006e2db8014800f000c0058221002628bc006800705a2007c1bf800309460034380800100361e7c35a81bb108a008a00fc00300160884009800d000e128c168903d06ce0014386879f003603440004019803e0002009c1f90006002c1108a7b001a08bc01081ff00263904283401380061f4c5a680190016088453d8951001a08bc82986ef0df60084011877d16360dfc1018bd503f6004a010c0030fa62d3400c800b0442414c37a8787001a176c01d80008033000c0168020801b002c01f800d000a03440008bf7004e2f4400a83f50aca28ac567800f16920b440358a75040a21141008beb1f82029c5d3831d013200ac00c8d14801b2fdc013800b001a088c068803100450036515800f00d62d245fb802717a229d40058acf128e000401e800d13920d1c58a801507ea010c377905316021fa45de8113034208a475b8e93052a02a4696901d04d5010e5e8861717ee1594384878d1e1a1c7c19585cf0056125c0c0403d80162b3c1ad834b004606cc58a4027807a2d2401f8026807b21440124027945600f40158197008614a429f80268087002c56782d10c4e) (ReplayFast.packedGroup 4 0x74000804b00ea21d4217801900e600aa004c005000600740008011045e00340fc80150b6e352c3c4874d0012016c00f82b9004d0026001800900aa00bc009400d8006008c005801d00360002002c00500221422002c005003a00040fc80150006005c11785b71a961e04384878d004a0084006801e804b0b4402e40058016007400080250062000c019800503f2005403183ca806700c401c82d1001600cc01881f9002a0bc402040338062015c476402f800608bc2b2802f005600cc3c2803a806708bc13d82d10db61c343cc87d5194e0cac6488d8d077e037c0cc8381101d00be11782d109461e7c3868799065606041df402385a20b3c011401b800a006c6c040298c7e190c2e8810e803b176c2e185f100e2223a008cfa50006001c2b1801d005e00ac00580450092012c01484ef008e003c0138033006a060c0084035804e0b4424e822f008a158c026861b1b4603ec36d870d08620a5c3ea8c911d4a037c0e8803680533e9400e804f0006001c0058049009608bc0ff804300b224fa00ec01d002e3e94001802f0056001c2b1842f006a017c029863f0a52143c3b887730f0a1d743a5879521c600a422790350526132c01840539f4a00bc0158007085e000c2e885db1206014c00040359f4a001c00185550822005401a80010ba2)) (q (ReplayFast.packedGroup 1 0x1bc00e80010aca000c0048627005200542a2802b02420122004c00b00060014008806f003a0004028801500ea0122002c0150012004401680050006) (ReplayFast.packedGroup 0 0x78f171f4a001c0058005007e00f416980610022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h64 h80 h84 h96 h100 h108 h118 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4026 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z801 80) 96),(R Z4993 u100 100),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1790,Z6718,Z1790,Z1790⟩,⟨(R u121 Z2955 121),Z7326,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4306,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1046,Z5318,Z1046,Z1046⟩,⟨Z2031,Z6839,Z2031,Z2031⟩,⟨Z3380,Z7624,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5477 u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6957,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3579,Z7776,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z583 80),Z4806,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1564,(R (R Z5687 u100 100) u114 114),Z1564,Z1564⟩,⟨Z2629,Z7131,Z2629,Z2629⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5036 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨(R u121 Z3047 121),Z7370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4356 u117 117),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1132 7),(R Z5358 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z6861,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3430,Z7661,Z3430,Z3430⟩⟩,⟨⟨Z464,(R Z4627 u114 114),Z464,Z464⟩,⟨Z1379,(R Z5523 u100 100),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6982 u88 88),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z626,(R Z4850 u102 102),Z626,Z626⟩,⟨(R u127 Z1597 127),(R Z5733 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2655,Z7176,Z2655,Z2655⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4207 u86 86) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z5228 u86 86),Z932,Z932⟩,⟨(R Z1923 u117 117),Z6766,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7516 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4416,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1177 u88 88),Z5395,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),(R Z6890 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3491,(R Z7699 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z503,(R Z4685 u114 114),Z503,Z503⟩,⟨Z1410,Z5567,Z1410,Z1410⟩,⟨(R u127 Z2435 127),Z7017,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3668⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4885 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2697 120),Z7230,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4266 u100 100),Z88,Z88⟩,⟨(R u84 Z1006 84),(R Z5275 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3331,Z7588,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5444 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2223 108),Z6912,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3534,Z7743,Z3534,Z3534⟩⟩,⟨⟨Z544,Z4749,Z544,Z544⟩,⟨Z1447,(R Z5664 u100 100),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7083,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4946 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5828 u117 117),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7258,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4044,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z806 80),(R (R Z4998 u100 100) u117 117),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1813 u100 100),Z6724,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2962 121),Z7334,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5323 u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2052,Z6843,Z2052,Z2052⟩,⟨Z3386,(R Z7636 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z4576 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5488 u114 114),Z1346,Z1346⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6965,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3589,Z7797,Z3589,Z3589⟩⟩,⟨⟨(R u108 Z588 108),(R Z4814 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5693 u100 100) u114 114),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2635,Z7136,Z2635,Z2635⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5042 u114 114),Z864,Z864⟩,⟨(R Z1842 u44 44),Z6747,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7391,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4374 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5366 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z6866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3441,Z7671,Z3441,Z3441⟩⟩,⟨⟨Z482,Z4644,Z482,Z482⟩,⟨Z1386,(R Z5527 u100 100),Z1386,Z1386⟩,⟨Z2401,(R Z6990 u88 88),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z635,(R (R Z4855 u102 102) u117 117),Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5745 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z7182,Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4215 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z5248 u86 86) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7541,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4475 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5401,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2207,Z6894,Z2207,Z2207⟩,⟨Z3503,(R Z7712 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z515,(R Z4695 u117 117),Z515,Z515⟩,⟨Z1423,(R Z5575 u114 114),Z1423,Z1423⟩,⟨(R u127 Z2443 127),Z7026,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3674⟩,⟨⟨(R u80 Z689 80),(R Z4892 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1717,Z5797,Z1717,Z1717⟩,⟨Z2735,Z7235,Z2735,Z2735⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4276,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5290 u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2007 71),(R Z6818 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3341,Z7592,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4520 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1282,(R (R Z5448 u100 100) u114 114),Z1282,Z1282⟩,⟨Z2232,(R Z6921 u88 88),Z2232,Z2232⟩,⟨Z3548,Z7748,Z3548,Z3548⟩⟩,⟨⟨Z549,(R Z4777 u86 86),Z549,Z549⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5668 u100 100) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2563,Z7101,Z2563,Z2563⟩,Z3719⟩,⟨⟨(R u71 Z746 71),Z4952,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5839 u114 114) u117 117),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u120 (R u118 Z2905 118) 120),Z7267,(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5010 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R u57 Z3020 57),Z7338,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5336 u117 117),Z1079,Z1079⟩,⟨(R u120 Z2064 120),Z6848,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3413,Z7644,Z3413,Z3413⟩⟩,⟨⟨Z436,Z4592,Z436,Z436⟩,⟨Z1358,(R Z5494 u114 114),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6973,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,Z7802,Z3595,Z3595⟩⟩,⟨⟨Z599,(R (R Z4838 u100 100) u102 102),Z599,Z599⟩,⟨(R u96 Z1582 96),(R Z5700 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2643,Z7146,Z2643,Z2643⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5196 u86 86) u100 100),Z883,Z883⟩,⟨Z1885,Z6754,Z1885,Z1885⟩,⟨Z3071,(R Z7501 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),Z4384,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6876,Z2136,Z2136⟩,⟨Z3447,Z7676,Z3447,Z3447⟩⟩,⟨⟨Z488,Z4654,Z488,Z488⟩,⟨Z1390,(R Z5540 u102 102),Z1390,Z1390⟩,⟨Z2412,Z6996,Z2412,Z2412⟩,Z3651⟩,⟨⟨Z649,(R Z4864 u117 117),Z649,Z649⟩,⟨(R u1 Z1674 1),Z5761,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,Z7217,Z2665,Z2665⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4226 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6799,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3319,Z7570,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z4484 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5408 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),Z6899,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3519,(R Z7718 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z522,(R Z4716 u117 117),Z522,Z522⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5654 u100 100) u102 102),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2454,Z7044,Z2454,Z2454⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R (R Z4925 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5805 u114 114),Z1724,Z1724⟩,⟨Z2825,(R Z7242 u88 88),Z2825,Z2825⟩,Z3892⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4287,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5296 u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u71 Z2016 71),Z6824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4531 u102 102) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1302,(R Z5457 u102 102),Z1302,Z1302⟩,⟨(R u108 Z2272 108),Z6926,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩,⟨⟨(R (R Z571 u16 16) u44 44),Z4792,(R (R Z571 u16 16) u44 44),(R (R Z571 u16 16) u44 44)⟩,⟨Z1487,(R (R Z5674 u100 100) u114 114),Z1487,Z1487⟩,⟨(R (R Z2585 u54 54) u58 58),Z7108,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4959,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1770,(R Z5848 u117 117),Z1770,Z1770⟩,⟨(R (R u120 (R Z2929 u88 88) 120) u128 128),Z7276,(R (R u120 (R Z2929 u88 88) 120) u128 128),(R (R u120 (R Z2929 u88 88) 120) u128 128)⟩,(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4076 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5017 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z6738,Z1824,Z1824⟩,⟨(R u57 Z3033 57),Z7355,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z267,Z4344,Z267,Z267⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5354 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,Z7649,Z3424,Z3424⟩⟩,⟨⟨Z456,Z4614,Z456,Z456⟩,⟨Z1372,Z5501,Z1372,Z1372⟩,⟨Z2334,Z6977,Z2334,Z2334⟩,⟨Z3609,Z7824,Z3609,Z3609⟩⟩,⟨⟨Z615,(R (R Z4843 u100 100) u114 114),Z615,Z615⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5723 u102 102),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2648,Z7155,Z2648,Z2648⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z5215 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1919 u102 102),Z6758,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7506,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4399 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6885,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3456,(R Z7691 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨Z2428,Z7009,Z2428,Z2428⟩,Z3661⟩,⟨⟨Z657,Z4874,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z7222,Z2674,Z2674⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4246 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z5261 u86 86) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6808,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3325,(R Z7581 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z333 71),(R Z4495 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R Z5420 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2219 108),Z6907,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3527,Z7735,Z3527,Z3527⟩⟩,⟨⟨Z538,(R Z4740 u102 102),Z538,Z538⟩,⟨Z1436,(R (R Z5658 u100 100) u102 102),Z1436,Z1436⟩,⟨(R u108 (R u80 Z2487 80) 108),Z7055,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3707⟩,⟨⟨(R u7 Z725 7),(R Z4940 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R Z5819 u117 117),Z1732,Z1732⟩,⟨(R (R Z2850 u56 56) u63 63),Z7250,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z3955⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4298 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1028,(R Z5305 u86 86),Z1028,Z1028⟩,⟨(R u71 Z2022 71),(R Z6832 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,Z7609,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R Z4545 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5466,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2281 108),Z6947,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3570,Z7762,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z578 80),Z4797,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5681 u100 100) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2619,(R Z7119 u88 88),Z2619,Z2619⟩,Z3756⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4972,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1782,(R Z5864 u117 117),Z1782,Z1782⟩,⟨(R u57 Z2945 57),(R Z7309 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z802 80),(R Z4994 u100 100),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1791,Z6719,Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z7327,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z189 u100 100),Z4307,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1047,Z5320,Z1047,Z1047⟩,⟨Z2035,Z6840,Z2035,Z2035⟩,⟨Z3382,(R Z7633 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5479,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u108 Z2291 108),Z6959,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3581,Z7777,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z584 80),(R Z4807 u114 114),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1565,(R Z5688 u100 100),Z1565,Z1565⟩,⟨Z2632,Z7132,Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6743,Z1834,Z1834⟩,⟨(R u121 Z3048 121),Z7372,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4362,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5359 u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6862,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3433,Z7662,Z3433,Z3433⟩⟩,⟨⟨Z476,Z4631,Z476,Z476⟩,⟨Z1381,(R Z5524 u100 100),Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6983 u88 88),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3633⟩,⟨⟨Z628,(R Z4851 u102 102),Z628,Z628⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5734 u102 102) u117 117),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2656,Z7178,Z2656,Z2656⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4208 u86 86) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5230 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z6767,Z1925,Z1925⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7520 u88 88),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4470 u100 100) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5397 u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6891,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3498,(R Z7705 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z509,(R Z4686 u114 114),Z509,Z509⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5568 u117 117),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u127 Z2437 127),Z7022,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3670⟩,⟨⟨(R u80 Z679 80),Z4887,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),Z5789,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7231,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4267 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5278 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6815,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,Z7589,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),(R Z4508 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5445 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),Z6918,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3545,Z7745,Z3545,Z3545⟩⟩,⟨⟨Z545,(R Z4769 u86 86),Z545,Z545⟩,⟨Z1461,(R Z5665 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z7084 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4947,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5830,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7259,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4056 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5000 u100 100),Z811,Z811⟩,⟨(R Z1814 u100 100),Z6725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2963 121),Z7335,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4323 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5325,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R Z2053 u56 56),Z6845,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3388,(R Z7637 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,Z5489,Z1347,Z1347⟩,⟨Z2295,Z6966,Z2295,Z2295⟩,⟨Z3591,Z7798,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z589 80),(R Z4815 u102 102),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1579 u63 63),(R (R (R Z5694 u100 100) u114 114) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2637,Z7139,Z2637,Z2637⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R Z5045 u114 114),Z869,Z869⟩,⟨(R Z1844 u44 44),Z6748,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3058 121),Z7489,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4375 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5368 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z7672,Z3443,Z3443⟩⟩,⟨⟨Z485,(R Z4649 u114 114),Z485,Z485⟩,⟨Z1387,(R (R Z5528 u100 100) u117 117),Z1387,Z1387⟩,⟨Z2402,Z6993,Z2402,Z2402⟩,Z3645⟩,⟨⟨Z644,(R Z4857 u102 102),Z644,Z644⟩,⟨(R u1 Z1666 1),(R (R Z5748 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z7203,Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4216 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R (R Z5249 u86 86) u100 100),Z943,Z943⟩,⟨(R (R Z1945 u46 46) u54 54),Z6773,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),Z7547,(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4476 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5403 u114 114),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2208,Z6895,Z2208,Z2208⟩,⟨Z3505,(R Z7713 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5579,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u127 Z2444 127),Z7037,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3675⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4894 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1718,(R Z5798 u117 117),Z1718,Z1718⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7238 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4284,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5292 u86 86) u114 114),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u71 Z2010 71),Z6821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,Z7594,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4524 u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1288,(R Z5449 u100 100),Z1288,Z1288⟩,⟨Z2233,Z6922,Z2233,Z2233⟩,⟨Z3550,Z7749,Z3550,Z3550⟩⟩,⟨⟨Z554,(R Z4782 u86 86),Z554,Z554⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5670 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z7102,Z2576,Z2576⟩,Z3722⟩,⟨⟨(R u71 Z748 71),(R Z4954 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5841 u114 114),Z1765,Z1765⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7269,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z5014,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨(R u57 Z3021 57),Z7341,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5338,Z1082,Z1082⟩,⟨(R u120 Z2076 120),Z6849,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3415,Z7645,Z3415,Z3415⟩⟩,⟨⟨Z440,Z4594,Z440,Z440⟩,⟨Z1361,(R (R Z5495 u114 114) u117 117),Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),Z6974,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,Z7809,Z3596,Z3596⟩⟩,⟨⟨Z602,(R Z4839 u100 100),Z602,Z602⟩,⟨(R u127 (R u96 Z1583 96) 127),(R (R Z5703 u100 100) u117 117),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2645,Z7147,Z2645,Z2645⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4191 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5201 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z6755,Z1893,Z1893⟩,⟨(R u64 Z3089 64),Z7502,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4388,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5376 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z6877,Z2145,Z2145⟩,⟨Z3452,Z7677,Z3452,Z3452⟩⟩,⟨⟨Z489,Z4655,Z489,Z489⟩,⟨Z1391,Z5544,Z1391,Z1391⟩,⟨Z2423,Z6998,Z2423,Z2423⟩,Z3654⟩,⟨⟨Z650,Z4866,Z650,Z650⟩,⟨(R u1 Z1675 1),Z5766,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2666,Z7219,Z2666,Z2666⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4228 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R Z5253 u86 86) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z6800,Z1977,Z1977⟩,⟨Z3321,Z7572,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4486 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2214 u44 44),Z6900,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3521,(R Z7720 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z523,Z4735,Z523,Z523⟩,⟨(R u96 Z1432 96),(R (R Z5655 u100 100) u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u64 Z2462 64),Z7046,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3690⟩,⟨⟨(R u7 Z720 7),(R Z4930 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5809,Z1726,Z1726⟩,⟨Z2838,(R Z7243 u88 88),Z2838,Z2838⟩,Z3895⟩⟩,⟨⟨⟨Z141,Z4288,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R Z5298 u86 86) u114 114),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u71 Z2018 71),Z6828,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4535 u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5459 u102 102),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2274 108),Z6929,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3566,Z7756,Z3566,Z3566⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R Z4793 u114 114),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨Z1490,(R (R Z5676 u100 100) u117 117),Z1490,Z1490⟩,⟨(R (R Z2586 u54 54) u58 58),Z7109,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u80 Z788 80),(R Z4962 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1771,(R (R Z5853 u114 114) u117 117),Z1771,Z1771⟩,⟨(R u57 Z2939 57),Z7278,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨(R u57 Z3034 57),Z7356,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,(R Z4346 u114 114),Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5355 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6857,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7650,Z3425,Z3425⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨Z1373,(R Z5504 u117 117),Z1373,Z1373⟩,⟨Z2336,Z6979,Z2336,Z2336⟩,⟨Z3610,Z7825,Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R Z4845 u100 100) u117 117),Z620,Z620⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5727 u102 102),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2649,Z7156,Z2649,Z2649⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4199 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z5218 u86 86) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6759,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u127 Z3256 127),Z7510,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5383,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6887,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3458,(R Z7692 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z496,Z4668,Z496,Z496⟩,⟨Z1397,Z5559,Z1397,Z1397⟩,⟨Z2429,Z7010,Z2429,Z2429⟩,Z3663⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4879 u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5774 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,Z7226,Z2680,Z2680⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,(R Z7582 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z334,(R (R Z4498 u100 100) u117 117),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5424,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2220 108),Z6909,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3530,Z7736,Z3530,Z3530⟩⟩,⟨⟨Z540,(R Z4745 u114 114),Z540,Z540⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u80 Z2489 80),(R Z7057 u88 88),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3708⟩,⟨⟨(R Z728 u16 16),Z4942,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1734,Z5821,Z1734,Z1734⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7251,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z3974⟩⟩,⟨⟨⟨Z163,(R Z4299 u117 117),Z163,Z163⟩,⟨Z1032,(R (R Z5308 u86 86) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z6833 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,Z7613,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4546 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5471,Z1322,Z1322⟩,⟨(R u108 Z2284 108),Z6950,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3572,Z7767,Z3572,Z3572⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4799,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5682 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2620,(R Z7122 u88 88),Z2620,Z2620⟩,Z3757⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4977,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1787,Z6713,Z1787,Z1787⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4036 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u80 Z803 80) 96),(R Z4995 u100 100),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1805,Z6721,Z1805,Z1805⟩,⟨(R u121 Z2957 121),(R Z7332 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,Z4308,Z194,Z194⟩,⟨Z1049,(R Z5321 u114 114),Z1049,Z1049⟩,⟨Z2041,Z6841,Z2041,Z2041⟩,⟨Z3384,(R Z7634 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4567 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5484 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6961,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3585,Z7780,Z3585,Z3585⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4809 u117 117),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R Z1574 u32 32),(R (R Z5689 u100 100) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2633,Z7134,Z2633,Z2633⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5038 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6745,Z1837,Z1837⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7377,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4364,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5361 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3434,Z7667,Z3434,Z3434⟩⟩,⟨⟨Z478,(R Z4636 u117 117),Z478,Z478⟩,⟨Z1384,(R Z5525 u100 100),Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6986 u88 88),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3635⟩,⟨⟨Z631,(R Z4852 u102 102),Z631,Z631⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R Z5738 u102 102) u114 114),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨Z2657,Z7180,Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4211 u86 86) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5233 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z6769,Z1928,Z1928⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7529,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4472 u100 100) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5398,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,⟨Z3500,(R Z7706 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z512,(R Z4687 u114 114),Z512,Z512⟩,⟨(R (R Z1420 u20 20) u32 32),Z5570,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u127 Z2439 127),Z7024,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3671⟩,⟨⟨(R u80 Z680 80),(R Z4889 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2701 84),Z7232,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4271 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1011 84),(R Z5283 u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1996 7),Z6816,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z7590,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R Z4516 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5446 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2225 108),Z6919,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3546,Z7746,Z3546,Z3546⟩⟩,⟨⟨Z546,(R (R Z4772 u86 86) u100 100),Z546,Z546⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5666 u100 100) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7095,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R Z4948 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5833 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u127 Z2868 127),Z7265,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4058,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5002 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z6726,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7336,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4326 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5328 u100 100),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R Z2054 u56 56),Z6846,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3390,(R Z7641 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R Z5490 u117 117),Z1349,Z1349⟩,⟨Z2310,(R Z6971 u88 88),Z2310,Z2310⟩,⟨Z3593,Z7800,Z3593,Z3593⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4819,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u96 Z1580 96),(R (R Z5696 u100 100) u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2640,Z7140,Z2640,Z2640⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4113,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,Z5049,Z881,Z881⟩,⟨Z1871,Z6752,Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z7491,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4376 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5369 u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z7673,Z3445,Z3445⟩⟩,⟨⟨Z486,(R Z4650 u114 114),Z486,Z486⟩,⟨Z1388,(R Z5530 u100 100),Z1388,Z1388⟩,⟨Z2405,Z6994,Z2405,Z2405⟩,Z3647⟩,⟨⟨Z646,(R Z4862 u114 114),Z646,Z646⟩,⟨(R u1 Z1669 1),Z5754,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,Z7208,Z2662,Z2662⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4220 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R Z5250 u86 86) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6774,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3317,(R Z7567 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5404 u114 114) u117 117),Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z6896,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3506,(R Z7716 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨(R u96 Z1426 96),(R Z5582 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 Z2446 127),Z7041,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3677⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨Z1720,Z5800,Z1720,Z1720⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7240 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4285,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z5293 u86 86),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u71 Z2012 71),Z6822,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3352,Z7595,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R Z4526 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1291,(R (R Z5450 u100 100) u117 117),Z1291,Z1291⟩,⟨Z2241,Z6924,Z2241,Z2241⟩,⟨Z3551,Z7752,Z3551,Z3551⟩⟩,⟨⟨Z560,(R Z4787 u100 100),Z560,Z560⟩,⟨Z1484,(R Z5672 u100 100),Z1484,Z1484⟩,⟨(R (R Z2581 u54 54) u58 58),Z7106,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,(R Z5843 u117 117),Z1766,Z1766⟩,⟨(R u120 Z2910 120),Z7273,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5015 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,Z6736,Z1821,Z1821⟩,⟨(R u57 Z3022 57),(R Z7347 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5352 u100 100) u102 102),Z1088,Z1088⟩,⟨(R (R Z2078 u100 100) u102 102),Z6850,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3417,Z7646,Z3417,Z3417⟩⟩,⟨⟨Z452,Z4603,Z452,Z452⟩,⟨Z1364,(R Z5497 u114 114),Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),Z6975,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3606,Z7810,Z3606,Z3606⟩⟩,⟨⟨Z605,(R Z4841 u100 100),Z605,Z605⟩,⟨(R u96 Z1584 96),(R Z5712 u102 102),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2646,Z7152,Z2646,Z2646⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z5206 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,Z6756,Z1894,Z1894⟩,⟨(R (R Z3095 u44 44) u58 58),Z7503,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z4392,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5377,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6881,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3454,(R Z7689 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z490,(R Z4658 u117 117),Z490,Z490⟩,⟨Z1392,Z5549,Z1392,Z1392⟩,⟨(R Z2425 u63 63),Z6999,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3656⟩,⟨⟨Z651,Z4868,Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z5768 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z7220,Z2668,Z2668⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4235 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z5254 u86 86) u100 100) u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),Z6806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,Z7573,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4491 u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R Z5413 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2216 108),Z6901,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3522,(R Z7722 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z529,Z4736,Z529,Z529⟩,⟨(R u96 Z1433 96),(R (R Z5656 u100 100) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z7047,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,Z3691⟩,⟨⟨(R u7 Z722 7),(R Z4935 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5812 u117 117),Z1729,Z1729⟩,⟨(R Z2848 u56 56),(R Z7247 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3939⟩⟩,⟨⟨⟨Z156,(R Z4291 u114 114),Z156,Z156⟩,⟨Z1023,(R (R Z5301 u86 86) u114 114),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6829 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨Z387,(R (R Z4539 u102 102) u117 117),Z387,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5460 u102 102) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2275 108),Z6930,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3568,Z7758,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z573 80),Z4794,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5678 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4964,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1773,(R Z5855 u114 114),Z1773,Z1773⟩,⟨(R u57 Z2940 57),Z7286,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5027,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7357,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z269,Z4350,Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5356 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,Z7654,Z3427,Z3427⟩⟩,⟨⟨Z461,Z4622,Z461,Z461⟩,⟨Z1376,(R (R Z5521 u100 100) u102 102),Z1376,Z1376⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,⟨Z3611,Z7826,Z3611,Z3611⟩⟩,⟨⟨Z621,(R Z4847 u100 100),Z621,Z621⟩,⟨(R u127 Z1592 127),(R Z5730 u102 102),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2651,Z7158,Z2651,Z2651⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z5220 u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6761,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u127 Z3257 127),Z7511,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4403,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5386 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),Z6888,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3467,(R Z7695 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z499,(R Z4675 u114 114),Z499,Z499⟩,⟨Z1398,Z5564,Z1398,Z1398⟩,⟨(R u127 Z2430 127),Z7011,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3665⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4881,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5777 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7227 u88 88),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4256,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R (R Z5266 u86 86) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3327,(R Z7583 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4499 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5429,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2221 108),Z6910,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3531,Z7741,Z3531,Z3531⟩⟩,⟨⟨Z541,Z4746,Z541,Z541⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5661 u100 100) u102 102),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7058,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4943,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1735,(R Z5823 u114 114),Z1735,Z1735⟩,⟨(R u120 Z2857 120),Z7252,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3976⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4300 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,(R Z5315 u100 100),Z1041,Z1041⟩,⟨Z2024,(R Z6834 u88 88),Z2024,Z2024⟩,⟨Z3376,Z7616,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z401 1),(R Z4548 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1328,Z5474,Z1328,Z1328⟩,⟨(R u108 Z2287 108),Z6951,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3574,Z7769,Z3574,Z3574⟩⟩,⟨⟨(R u108 Z581 108),(R Z4801 u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1499 u125 125),(R (R Z5683 u100 100) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2622,Z7129,Z2622,Z2622⟩,Z3760⟩,⟨⟨(R u80 Z799 80),(R (R Z4991 u100 100) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,Z6714,Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z7320,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4042,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u80 Z804 80) 96),(R (R Z4996 u100 100) u114 114),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1808,Z6723,Z1808,Z1808⟩,⟨(R u121 Z2961 121),Z7333,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u86 86),Z5322,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2048,Z6842,Z2048,Z2048⟩,⟨Z3385,(R Z7635 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6963,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3586,Z7784,Z3586,Z3586⟩⟩,⟨⟨(R u108 Z587 108),Z4811,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5691 u100 100),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2634,Z7135,Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),Z6746,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7387,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4373 u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5363 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,Z7668,Z3437,Z3437⟩⟩,⟨⟨Z479,Z4642,Z479,Z479⟩,⟨Z1385,(R (R Z5526 u100 100) u114 114),Z1385,Z1385⟩,⟨(R Z2347 u125 125),(R Z6987 u88 88),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨Z632,(R (R Z4853 u102 102) u114 114),Z632,Z632⟩,⟨Z1659,(R (R Z5741 u102 102) u114 114),Z1659,Z1659⟩,⟨Z2658,Z7181,Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4212 u86 86) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5247 u86 86) u100 100) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z6771,Z1931,Z1931⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7533,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4473 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5399 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2202,Z6893,Z2202,Z2202⟩,⟨Z3501,(R Z7707 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z514,(R Z4688 u114 114),Z514,Z514⟩,⟨(R u96 Z1421 96),(R Z5572 u114 114),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 Z2441 127),Z7025,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3672⟩,⟨⟨Z683,(R (R Z4890 u114 114) u117 117),Z683,Z683⟩,⟨Z1712,(R Z5796 u114 114),Z1712,Z1712⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7233,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4274,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5285 u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3339,Z7591,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R Z4518 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5447 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6920,Z2226,Z2226⟩,⟨Z3547,Z7747,Z3547,Z3547⟩⟩,⟨⟨Z548,(R (R Z4773 u86 86) u102 102),Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5667 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7097,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3718⟩,⟨⟨(R u71 Z745 71),Z4950,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5838 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u127 Z2869 127),Z7266,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5005 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),Z6731,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4328 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5333,Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6847,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3412,(R Z7642 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z6972,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,Z7801,Z3594,Z3594⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4822 u117 117),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R u96 Z1581 96),(R (R Z5698 u100 100) u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2642,Z7145,Z2642,Z2642⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5052 u117 117),Z882,Z882⟩,⟨Z1879,(R Z6753 u88 88),Z1879,Z1879⟩,⟨(R u121 Z3060 121),Z7495,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4380 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5371 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6875,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7675,Z3446,Z3446⟩⟩,⟨⟨Z487,(R Z4652 u114 114),Z487,Z487⟩,⟨Z1389,(R Z5535 u102 102),Z1389,Z1389⟩,⟨Z2408,Z6995,Z2408,Z2408⟩,Z3649⟩,⟨⟨Z647,Z4863,Z647,Z647⟩,⟨(R u1 Z1672 1),Z5759,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7216 u88 88),Z2664,Z2664⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z5251 u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6794,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3318,Z7568,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R Z4480 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5406 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z6898,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3517,(R Z7717 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z519,(R Z4714 u117 117),Z519,Z519⟩,⟨(R u96 Z1427 96),(R (R Z5653 u100 100) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2449,Z7043,Z2449,Z2449⟩,Z3679⟩,⟨⟨(R u7 Z716 7),(R Z4899 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5802 u114 114),Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7241 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5294 u86 86) u117 117),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u71 Z2013 71),Z6823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3353,Z7596,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4528 u102 102),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1296,(R Z5452 u100 100),Z1296,Z1296⟩,⟨(R u108 Z2269 108),Z6925,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3563,Z7753,Z3563,Z3563⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4788 u102 102),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1485,(R Z5673 u100 100),Z1485,Z1485⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7107 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z5845,Z1768,Z1768⟩,⟨(R u120 (R u118 Z2916 118) 120),Z7275,(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4074 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6737 u88 88),Z1822,Z1822⟩,⟨(R u57 Z3032 57),Z7354,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5353 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨Z3422,Z7647,Z3422,Z3422⟩⟩,⟨⟨Z453,(R Z4608 u117 117),Z453,Z453⟩,⟨Z1369,(R Z5499 u117 117),Z1369,Z1369⟩,⟨(R Z2321 u61 61),Z6976,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3608,Z7818,Z3608,Z3608⟩⟩,⟨⟨Z609,(R Z4842 u100 100),Z609,Z609⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5715 u102 102),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2647,Z7153,Z2647,Z2647⟩,Z3803⟩⟩,⟨⟨⟨Z35,(R Z4194 u86 86),Z35,Z35⟩,⟨(R Z888 u20 20),(R (R Z5210 u86 86) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1897,Z6757,Z1897,Z1897⟩,⟨(R u108 Z3117 108),Z7505,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z315 7),Z4396,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5378 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6884,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3455,(R Z7690 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z492,(R Z4660 u117 117),Z492,Z492⟩,⟨Z1393,Z5552,Z1393,Z1393⟩,⟨(R Z2427 u63 63),Z7003,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3658⟩,⟨⟨Z652,(R Z4872 u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5770 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z7221,Z2669,Z2669⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4239 u86 86) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z5256 u86 86) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),(R Z6807 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,(R Z7578 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R Z4494 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R Z5419 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2217 108),Z6905,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3524,Z7734,Z3524,Z3524⟩⟩,⟨⟨Z535,(R Z4739 u100 100),Z535,Z535⟩,⟨(R u84 Z1435 84),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2485 108),Z7048,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z4937,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1731,(R Z5817 u114 114),Z1731,Z1731⟩,⟨(R (R Z2849 u56 56) u63 63),Z7249,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z3947⟩⟩,⟨⟨⟨Z159,Z4295,Z159,Z159⟩,⟨Z1027,(R (R Z5303 u86 86) u117 117),Z1027,Z1027⟩,⟨(R u71 Z2021 71),(R Z6831 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4540 u102 102) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5462 u102 102),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2280 108),Z6931,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3569,Z7761,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z577 80),(R Z4795 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5680 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2618,(R Z7118 u88 88),Z2618,Z2618⟩,Z3754⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4967 u100 100),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1777,(R (R Z5858 u114 114) u117 117),Z1777,Z1777⟩,⟨(R u57 Z2941 57),Z7308,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6741,Z1830,Z1830⟩,⟨(R u121 Z3046 121),Z7364,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4354 u117 117),Z270,Z270⟩,⟨Z1129,(R (R Z5357 u100 100) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6860,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3428,Z7660,Z3428,Z3428⟩⟩,⟨⟨Z462,Z4624,Z462,Z462⟩,⟨Z1378,(R Z5522 u100 100),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z6981,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z625,(R Z4849 u102 102),Z625,Z625⟩,⟨(R u127 Z1594 127),(R (R Z5732 u102 102) u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2652,Z7164,Z2652,Z2652⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4206 u86 86) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5223 u86 86) u100 100),Z917,Z917⟩,⟨(R (R Z1922 u102 102) u117 117),Z6763,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7513 u88 88),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4414,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5388,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),Z6889,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3489,(R Z7698 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z500,(R (R Z4679 u114 114) u117 117),Z500,Z500⟩,⟨Z1404,(R Z5566 u114 114),Z1404,Z1404⟩,⟨(R u127 Z2433 127),Z7016,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3666⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4883 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7228,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1005 84),(R Z5270 u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1992 7),Z6812,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3328,(R Z7587 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4500 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5443 u100 100) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2222 108),Z6911,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3533,Z7742,Z3533,Z3533⟩⟩,⟨⟨Z543,(R Z4747 u117 117),Z543,Z543⟩,⟨(R u84 Z1440 84),(R Z5663 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,Z7062,Z2507,Z2507⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4945,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5826 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u120 Z2858 120),Z7254,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4305,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1044,(R Z5316 u102 102),Z1044,Z1044⟩,⟨Z2030,(R Z6838 u88 88),Z2030,Z2030⟩,⟨Z3378,Z7618,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z402 1),Z4560,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5475 u114 114),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6953,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3578,Z7770,Z3578,Z3578⟩⟩,⟨⟨(R u108 Z582 108),(R Z4802 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1553,(R Z5685 u100 100),Z1553,Z1553⟩,⟨Z2623,Z7130,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4992 u100 100),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1789,Z6717,Z1789,Z1789⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7322,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)

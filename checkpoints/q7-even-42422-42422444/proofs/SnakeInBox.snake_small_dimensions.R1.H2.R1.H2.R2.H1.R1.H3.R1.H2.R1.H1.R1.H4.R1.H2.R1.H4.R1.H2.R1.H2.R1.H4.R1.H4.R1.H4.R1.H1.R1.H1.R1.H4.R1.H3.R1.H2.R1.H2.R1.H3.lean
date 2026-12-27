import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s17937 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116991671687970868) (lf 155653) (lf 155653)) (node (lf 3557187619) (lf 1103478676735262756) (lf 3557187619) (lf 3557187619)) (lf 61029808136231) (lf 3211625)) (node (node (lf 83418980732527781374738436) (lf 8855401025763917086774) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650796011694) (lf 7010555464011580047382) (lf 139650796011694) (lf 139650796011694)) (lf 132507192107185) (lf 963869282075574296)) (node (node (lf 10805829783) (lf 1026932871938015296) (lf 10805829783) (lf 10805829783)) (node (lf 62128917192781) (lf 101166881570864) (lf 62128917192781) (lf 62128917192781)) (lf 2089087) (lf 7822230220953321111580)) (node (node (lf 12416589991) (lf 9150611998930776129622) (lf 12416589991) (lf 12416589991)) (lf 14832804045) (lf 3211559) (lf 981879282807029804))) (node (node (node (lf 4630683653) (lf 8412679166894570913844) (lf 4630683653) (lf 4630683653)) (node (lf 1098977826827436180) (lf 16443179078) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1621361844068098150) (lf 3449251)) (node (node (lf 118209782210711) (lf 112155286831162) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412128261) (lf 999900282681540634) (lf 46734412128261) (lf 46734412128261)) (lf 2023651) (lf 119852807700504)) (node (node (lf 53330676293657) (lf 1035945568885194816) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430134467) (lf 130854232637510) (lf 14430134467) (lf 14430134467)) (lf 17249018097) (lf 963856087936090140)) (node (node (lf 26941055131661) (lf 9150666044325327929434) (lf 26941055131661) (lf 26941055131661)) (lf 122610245099727) (lf 3522871) (lf 1144008871808335916))) (node (node (node (lf 13691617421) (lf 9150620987438333214772) (lf 13691617421) (lf 13691617421)) (node (lf 9076653869361651826838) (lf 134705073422430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175177933) (lf 98960341893131)) (node (node (lf 86871888846994) (lf 1117004865827602490) (lf 86871888846994) (lf 86871888846994)) (node (lf 120410282221763) (lf 765702103586127908) (lf 120410282221763) (lf 120410282221763)) (lf 8523800679) (lf 1117004865827602456)) (node (node (lf 6644097059) (lf 1080990361923141696) (lf 6644097059) (lf 6644097059)) (node (lf 12618104422856248672278) (lf 1071961172301447230) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195149) (lf 1144000075715313692)) (node (node (lf 4228259887) (lf 9372063007504822370404) (lf 4228259887) (lf 4228259887)) (lf 15101321437) (lf 3342663) (lf 9150666019036560490540))) (node (node (node (lf 1812127763) (lf 963870381587300406) (lf 1812127763) (lf 1812127763)) (node (lf 532525) (lf 8191210129628363997196) (lf 532525) (lf 532525)) (lf 17114718439) (lf 1026906483658555416)) (node (node (lf 720662262378037388) (lf 1144034160575987770) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129757137707210) (lf 909828290939273254) (lf 129757137707210) (lf 129757137707210)) (lf 9372063017957162926262) (lf 1117015860944044056)) (node (node (lf 12148121765) (lf 8486529211176512684116) (lf 12148121765) (lf 12148121765)) (lf 52232909840411) (lf 3227927) (lf 7527082324569524437036)) (node (node (lf 16040452263) (lf 1103512760522489876) (lf 16040452263) (lf 16040452263)) (lf 1859779) (lf 3490135) (lf 963869282075623476)))) (node (node (node (node (lf 548875) (lf 8412634130898297126964) (lf 548875) (lf 548875)) (node (lf 12148170915) (lf 134702523793446) (lf 12148170915) (lf 12148170915)) (lf 135255904018658) (lf 3309935)) (node (node (lf 117110136348821) (lf 9150566945342316298294) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592305) (lf 101165136740374) (lf 4362592305) (lf 4362592305)) (lf 132507124990128) (lf 1116991671687872536)) (node (node (lf 12819095707) (lf 1144026463994478656) (lf 12819095707) (lf 12819095707)) (node (lf 12396716473473078771728) (lf 855780693203468336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1720444884563509310) (lf 8486313007608072929308)) (node (node (lf 1450149) (lf 9150666042126304673878) (lf 1450149) (lf 1450149)) (lf 53332690034775) (lf 3195179) (lf 1080958476085575724))) (node (node (node (lf 581639) (lf 9371909858729212428340) (lf 581639) (lf 581639)) (node (lf 65425170161687) (lf 134706147819630) (lf 65425170161687) (lf 65425170161687)) (lf 16040878251) (lf 3187075)) (node (node (lf 117659959279767) (lf 123151745286202) (lf 117659959279767) (lf 117659959279767)) (node (lf 11953940565910645915652) (lf 828759099197227040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1859763) (lf 116553870213144)) (node (node (lf 123705863954589) (lf 1026940568519524416) (lf 123705863954589) (lf 123705863954589)) (node (lf 1744981) (lf 130854232637520) (lf 1744981) (lf 1744981)) (lf 3162371) (lf 1080949679992553500)) (node (node (lf 97318390292645) (lf 8855464099248444571744) (lf 97318390292645) (lf 97318390292645)) (lf 140202699579551) (lf 3350935) (lf 8043744281021662281772))) (node (node (node (lf 1695903) (lf 918834384642457654) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 6493929530858903093260) (lf 16711622839) (lf 16711622839)) (lf 15906480301) (lf 117653516009483)) (node (node (lf 1286173) (lf 1026937269984591930) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 101166076264484) (lf 14698537163) (lf 14698537163)) (lf 7986798647) (lf 1117009263874179096)) (node (node (lf 15235063971) (lf 1144046255204073536) (lf 15235063971) (lf 15235063971)) (node (lf 16577650839) (lf 122052099571782) (lf 16577650839) (lf 16577650839)) (lf 3326221) (lf 9150539909450900865052)) (node (node (lf 4228243495) (lf 134699570216972) (lf 4228243495) (lf 4228243495)) (lf 17248821409) (lf 3178833) (lf 819754092523339828))) (node (node (node (lf 14161191059) (lf 1035927976698970166) (lf 14161191059) (lf 14161191059)) (node (lf 368669) (lf 828753600833699860) (lf 368669) (lf 368669)) (lf 17114718383) (lf 1144000075715018776)) (node (node (lf 990879889489035404) (lf 1144037459110920250) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436465227) (lf 1071957877524906022) (lf 5436465227) (lf 5436465227)) (lf 25233924214) (lf 1117018059967332376)) (node (node (lf 1368103) (lf 9150621005030519259220) (lf 1368103) (lf 1368103)) (lf 122610245066955) (lf 3490073) (lf 8412526040109193527340)) (node (node (lf 11215908654132681342992) (lf 134700241289238) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1603338648727339076) (lf 3318163) (lf 1035926877187293236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096207105371308084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 134701583761450) (lf 1482805) (lf 1482805)) (lf 135255904018598) (lf 3359091)) (node (node (lf 116560313417877) (lf 8486529194683838267446) (lf 116560313417877) (lf 116560313417877)) (node (lf 1597507) (lf 855766397270605846) (lf 1597507) (lf 1597507)) (lf 974947) (lf 918834384642424856)) (node (node (lf 14966841503) (lf 1026937269984591936) (lf 14966841503) (lf 14966841503)) (node (lf 5704933443) (lf 104465953325118) (lf 5704933443) (lf 5704933443)) (lf 1153061708850118878) (lf 819740897981153308)) (node (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (lf 69825498701855) (lf 3211569) (lf 954857684640202796))) (node (node (node (lf 614411) (lf 8412724202890844700724) (lf 614411) (lf 614411)) (node (lf 93696104730988573316399126) (lf 16442523716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 130857723052202) (lf 3383707)) (node (node (lf 153933305790484) (lf 136347495432250) (lf 153933305790484) (lf 153933305790484)) (node (lf 12027736546106338197510) (lf 101165807747104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007269) (lf 125351036977176)) (node (node (lf 15033704604) (lf 1035951066443415616) (lf 15033704604) (lf 15033704604)) (node (lf 186922681532436) (lf 104458302816318) (lf 186922681532436) (lf 186922681532436)) (lf 3326211) (lf 954848888547180572)) (node (node (lf 130303739076749) (lf 9150621011627589025888) (lf 130303739076749) (lf 130303739076749)) (lf 9371954918371161129118) (lf 3195205) (lf 9150566939844758159404))) (node (node (node (lf 3288473613) (lf 1008906378532044854) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 7010501415318493364236) (lf 4228341787) (lf 4228341787)) (lf 13503521126143398363182) (lf 123151745286155)) (node (node (lf 18143888187405) (lf 1144030862041055290) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921925) (lf 8191210142822503530532) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 1026938369496236056)) (node (node (lf 8338730055520019054755) (lf 9150566957436944203852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 2040023) (lf 3260687) (lf 8855446047466539712540)) (node (node (lf 11879702699) (lf 1103473178103300116) (lf 11879702699) (lf 11879702699)) (lf 6778806307) (lf 3342673) (lf 8412535051706494795828))) (node (node (node (lf 29138736029715) (lf 9150503894947532996662) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823350956091) (lf 828747003898052630) (lf 69823350956091) (lf 69823350956091)) (lf 1974385) (lf 963864884028997656)) (node (node (lf 4228128799) (lf 1144039658134208570) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 792726999885283370) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284664) (lf 1117024657037197336)) (node (node (lf 12282290339) (lf 8855419057754612645974) (lf 12282290339) (lf 12282290339)) (lf 990912328639266970) (lf 3293467) (lf 819749694074175532)) (node (node (lf 11216124835161333678096) (lf 1103512760656707606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 134155788370084) (lf 3490145) (lf 918833285130879028)))) (node (node (node (node (lf 13020446866) (lf 9150539922645040398388) (lf 13020446866) (lf 13020446866)) (node (lf 99517816152213) (lf 134701986414640) (lf 99517816152213) (lf 99517816152213)) (lf 66528037642343) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 8855473083357955145782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 82468741349398) (lf 14161633475) (lf 14161633475)) (lf 2023669) (lf 1144014369366392856)) (node (node (lf 35736342732825) (lf 1144030862041055296) (lf 35736342732825) (lf 35736342732825)) (node (lf 14698586323) (lf 130854232637508) (lf 14698586323) (lf 14698586323)) (lf 1148553160883421374) (lf 9371765730346996776988)) (node (node (lf 11611234467) (lf 9371972930014716657754) (lf 11611234467) (lf 11611234467)) (lf 123710025195679) (lf 3391797) (lf 1026915279751872556))) (node (node (node (lf 81000834017446539126980612) (lf 8855464075059188760628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 134706147213382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941733) (lf 85765799510023)) (node (node (lf 85231410240267290920763402) (lf 1008918473160097850) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99739700883462732043010058) (lf 1071957877122252832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523817079) (lf 139646432968728)) (node (node (lf 3422855203) (lf 1035953265466703936) (lf 3422855203) (lf 3422855203)) (node (lf 1761367) (lf 999903577189695550) (lf 1761367) (lf 1761367)) (lf 3514795) (lf 1026906483658850332)) (node (node (lf 1062946280693858444) (lf 8855473108646722584676) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332689952801) (lf 3211591) (lf 8855464070661142249516))) (node (node (node (lf 5436219409) (lf 1116992771199549494) (lf 5436219409) (lf 5436219409)) (node (lf 483381) (lf 7010555458514021908492) (lf 483381) (lf 483381)) (lf 16175194287) (lf 85765799510040)) (node (node (lf 88521223348365) (lf 1117010363385823290) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104460) (lf 7010555472807673069606) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114783927) (lf 1144034160575987736)) (node (node (lf 10773348923200854310916) (lf 9372062994310682837068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 2040033) (lf 3195157) (lf 8855473069064303984668)) (node (node (lf 11745452199) (lf 134700107087892) (lf 11745452199) (lf 11745452199)) (lf 15369789603) (lf 3490133) (lf 9371765743541136310324))) (node (node (node (lf 29138736029701) (lf 9371900852629469298742) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823216672799) (lf 828752501456273430) (lf 69823216672799) (lf 69823216672799)) (lf 62129454063665) (lf 819754091852234776)) (node (node (lf 6375596059) (lf 1117024657037197370) (lf 6375596059) (lf 6375596059)) (node (lf 7449862223) (lf 855777394668585002) (lf 7449862223) (lf 7449862223)) (lf 2007277) (lf 9150359765465805717532)) (node (node (lf 15503646887) (lf 8486511197877514797142) (lf 15503646887) (lf 15503646887)) (lf 14832853149) (lf 3326241) (lf 94562295431212)) (node (node (lf 131953275027628) (lf 134700912394272) (lf 131953275027628) (lf 131953275027628)) (lf 57731273482311) (lf 3506533) (lf 1008905279020466228))))) (node (node (node (node (node (lf 286725) (lf 1144013269854847028) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 134702523777060) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798918) (lf 3309929)) (node (node (lf 99516339626131) (lf 9150548930943806783542) (lf 99516339626131) (lf 99516339626131)) (node (lf 139650796011678) (lf 855785094336987158) (lf 139650796011678) (lf 139650796011678)) (lf 141303419363505) (lf 1026919677798285336)) (node (node (lf 12819112095) (lf 1035940071326974016) (lf 12819112095) (lf 12819112095)) (node (lf 53331750395921) (lf 101166881767472) (lf 53331750395921) (lf 53331750395921)) (lf 69826438225983) (lf 7896017197248293535772)) (node (node (lf 1450151) (lf 9371972927815693402198) (lf 1450151) (lf 1450151)) (lf 14832803997) (lf 3227943) (lf 1008900880973905964))) (node (node (node (lf 4630814725) (lf 8486466143189543338036) (lf 4630814725) (lf 4630814725)) (node (lf 1098979476296204436) (lf 16443179088) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16040960203) (lf 3473785)) (node (node (lf 100066162565266) (lf 116553870213178) (lf 100066162565266) (lf 100066162565266)) (node (lf 55530505150469) (lf 101165405372442) (lf 55530505150469) (lf 55530505150469)) (lf 2023635) (lf 136347495383064)) (node (node (lf 87045020344130017658339344) (lf 1117010363385823296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14430134419) (lf 111063023091786) (lf 14430134419) (lf 14430134419)) (lf 17249018081) (lf 1008892084880883740)) (node (node (lf 24741897609229) (lf 9372026973210245202010) (lf 24741897609229) (lf 24741897609229)) (lf 140202699612375) (lf 3391803) (lf 7896161321232462676012))) (node (node (node (lf 253969) (lf 9150666023434607001652) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 134706147213416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177901) (lf 1035926877187244039)) (node (node (lf 981871590655615122) (lf 1144026463994478650) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13758980291) (lf 828759099465662500) (lf 13758980291) (lf 13758980291)) (lf 8523800663) (lf 1026937269984591896)) (node (node (lf 87650737709102135901454371) (lf 1117019159478976576) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103367511432038389123694614) (lf 999903577860980798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244301) (lf 8412670146501176623132)) (node (node (lf 7449485359) (lf 9372026979807314968678) (lf 7449485359) (lf 7449485359)) (lf 17248821471) (lf 3195211) (lf 9372026947921477763116))) (node (node (node (lf 10134659219) (lf 981884780365217846) (lf 10134659219) (lf 10134659219)) (node (lf 532509) (lf 855760901994168332) (lf 532509) (lf 532509)) (lf 16040911055) (lf 1035913683047514136)) (node (node (lf 990879889489084564) (lf 1026943867054456890) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1062970472097464460) (lf 101166210482214) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2039929) (lf 1144037459110920216)) (node (node (lf 15369347237) (lf 8855464092651374805076) (lf 15369347237) (lf 15369347237)) (lf 1558297154224275530) (lf 3277079) (lf 7822230229749414133804)) (node (node (lf 16040583343) (lf 1103473178237517846) (lf 16040583343) (lf 16040583343)) (lf 1859747) (lf 3391835) (lf 981883680853540916)))) (node (node (node (node (lf 286739) (lf 8486421107193269551156) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 134701315047462) (lf 12148170899) (lf 12148170899)) (lf 1108016365720846502) (lf 3342703)) (node (node (lf 98966516703378) (lf 8855446061760190873654) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362592289) (lf 999900282413105174) (lf 4362592289) (lf 4362592289)) (lf 1153054011731837104) (lf 1144013269854748696)) (node (node (lf 14966579355) (lf 963886874261880896) (lf 14966579355) (lf 14966579355)) (node (lf 12396716473473078755344) (lf 999895881279586352) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1720444884026638398) (lf 8855247889082935050268)) (node (node (lf 1515685) (lf 9372026971011221946454) (lf 1515685) (lf 1515685)) (lf 69825498701915) (lf 3309867) (lf 1116987273641410604))) (node (node (node (lf 106507) (lf 8265123228703135580212) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 134702925938750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16040681643) (lf 3219847)) (node (node (lf 963870386419851410) (lf 125351036977210) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11953940565911115702276) (lf 7010555469509138186272) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1728691) (lf 117653516058648)) (node (node (lf 10805821596) (lf 1080983764853276736) (lf 10805821596) (lf 10805821596)) (node (lf 46734814781461) (lf 122058139566174) (lf 46734814781461) (lf 46734814781461)) (lf 3195139) (lf 1116978477548388380)) (node (node (lf 97318390292621) (lf 9150612004428334268512) (lf 97318390292621) (lf 97318390292621)) (lf 9371954918371161194702) (lf 3522881) (lf 9150548925446248644652))) (node (node (node (lf 1695919) (lf 954863182198292534) (lf 1695919) (lf 1695919)) (node (lf 16711622837) (lf 675616914483101708) (lf 16711622837) (lf 16711622837)) (lf 1957999) (lf 119852807700491)) (node (node (lf 18143888236565) (lf 1035944469373550650) (lf 18143888236565) (lf 18143888236565)) (node (lf 14698504387) (lf 1071957877390688292) (lf 14698504387) (lf 14698504387)) (lf 7986667575) (lf 1144030862041055256)) (node (node (lf 11476983971) (lf 1144050653250650176) (lf 11476983971) (lf 11476983971)) (node (lf 1108007568553951382) (lf 130849266335814) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383) (lf 9371900838335818137628)) (node (node (lf 7449468967) (lf 134699570495500) (lf 7449468967) (lf 7449468967)) (lf 1153045214564941984) (lf 3211601) (lf 7527091336166825705524))) (node (node (node (lf 10403111059) (lf 1080963973643763766) (lf 10403111059) (lf 10403111059)) (node (lf 11658630516849915559964) (lf 101165002522644) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 140203773452495) (lf 94561892663320)) (node (node (lf 1302559) (lf 1035953265466703930) (lf 1302559) (lf 1302559)) (node (lf 5436465223) (lf 855775193229410342) (lf 5436465223) (lf 5436465223)) (lf 25233924200) (lf 1144039658134208536)) (node (node (lf 10846928735012479320070) (lf 9150666041026793046100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 122610245001371) (lf 3162395) (lf 8486313016404165951532)) (node (node (lf 11216124835161333678124) (lf 134700241305622) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1603338648727339044) (lf 3375457) (lf 1080962874132086836)))) (node (node (node (node (lf 1335443) (lf 8412670159695316156468) (lf 1335443) (lf 1335443)) (node (lf 3557072917) (lf 134702523875376) (lf 3557072917) (lf 3557072917)) (lf 1108016365720846502) (lf 3391859)) (node (node (lf 1237015) (lf 8855464076158700388406) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 855766397941694486) (lf 4765294659) (lf 4765294659)) (lf 811091) (lf 954863182198259736)) (node (node (lf 8191210140627843104918) (lf 1035944469373550656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704933395) (lf 999903583229689918) (lf 5704933395) (lf 5704933395)) (lf 1153061708850118846) (lf 819740898383806492)) (node (node (lf 90067113590792198824411146) (lf 8486529214475047567450) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 69825364451415) (lf 3260721) (lf 963864884029161516))) (node (node (node (lf 1155085) (lf 9150593965840568942644) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 16442327110) (lf 105015777091735) (lf 105015777091735)) (lf 129757540335786) (lf 3408255)) (node (node (lf 153933775577110) (lf 139646432968762) (lf 153933775577110) (lf 153933775577110)) (node (lf 12027736550504854511622) (lf 101165807829024) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007253) (lf 126450682822680)) (node (node (lf 1335331) (lf 1080987063388209216) (lf 1335331) (lf 1335331)) (node (lf 14295916693) (lf 999903577189679166) (lf 14295916693) (lf 14295916693)) (lf 3350935) (lf 963856087936139292)) (node (node (lf 1062946280693907620) (lf 9371981940512506298464) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9371954918370892693662) (lf 3227973) (lf 8855446056262632734764))) (node (node (node (lf 5435957261) (lf 1026920777309962294) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 738667311682322444) (lf 34638576050203) (lf 34638576050203)) (lf 16175194343) (lf 126450682822667)) (node (node (lf 2214830101) (lf 1026938369496236090) (lf 2214830101) (lf 2214830101)) (node (lf 44535388921869) (lf 828755801064947750) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 1144031961552699416)) (node (node (lf 1351717) (lf 9371927886321861476428) (lf 1351717) (lf 1351717)) (lf 1843413) (lf 3293455) (lf 9371954881531346681884)) (node (node (lf 11879702695) (lf 1103478675661520916) (lf 11879702695) (lf 11879702695)) (lf 15504023779) (lf 3375445) (lf 8486322028001467220020))) (node (node (node (lf 46730922074131) (lf 7896161326730020814902) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823350956087) (lf 828750302432985110) (lf 69823350956087) (lf 69823350956087)) (lf 62129856913489) (lf 1008900880973791256)) (node (node (lf 6375612447) (lf 1080990361923141690) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 101166478917674) (lf 6375989323) (lf 6375989323)) (lf 2105589) (lf 1144050653250650136)) (node (node (lf 15503515811) (lf 9150566962934502342742) (lf 15503515811) (lf 15503515811)) (lf 15101305051) (lf 3178785) (lf 819749694476828716)) (node (node (lf 11879702701) (lf 1103472079396962336) (lf 11879702701) (lf 11879702701)) (lf 1099008066820260004) (lf 3514795) (lf 954862082686713908)))) (node (node (node (node (lf 1409392645) (lf 9371900851529957670964) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 1103512762401538096) (lf 101716973625493) (lf 101716973625493)) (lf 66528037642341) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 9371981917422762115126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 909809593470238742) (lf 15235375299) (lf 15235375299)) (lf 2007267) (lf 4295442456)) (node (node (lf 53328528777241) (lf 981902372551442496) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295916739) (lf 12348686406) (lf 14295916739) (lf 14295916739)) (lf 17249067257) (lf 85766202408988)) (node (node (lf 95669055742114) (lf 8855473103149164445786) (lf 95669055742114) (lf 95669055742114)) (lf 140202833862871) (lf 3359031) (lf 1035922479140831276))) (node (node (node (lf 112711552966797) (lf 9150611980239078457396) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 134703731245130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1941709) (lf 85765799510027)) (node (node (lf 85232590831888008332066826) (lf 1026932871938015290) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12175202411205714526218) (lf 8191210140623480274976) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147495) (lf 963882476215304216)) (node (node (lf 6644080675) (lf 1080989262411497536) (lf 6644080675) (lf 6644080675)) (node (lf 47834326425623) (lf 104460584534078) (lf 47834326425623) (lf 47834326425623)) (lf 3547567) (lf 1035913683047809052)) (node (node (lf 1433647) (lf 9371981942711529554020) (lf 1433647) (lf 1433647)) (lf 193520556818512) (lf 3227975) (lf 9150611975841031946284))) (node (node (node (lf 1204243) (lf 1144014369366425654) (lf 1204243) (lf 1204243)) (node (lf 483373) (lf 792710507210866700) (lf 483373) (lf 483373)) (lf 140203907735783) (lf 85766202163224)) (node (node (lf 121506840682645) (lf 1144031961552699450) (lf 121506840682645) (lf 121506840682645)) (node (lf 1495237412451287052) (lf 855785095410728998) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577781975) (lf 1026943867054456856)) (node (node (lf 11611185315) (lf 9150548947436481200212) (lf 11611185315) (lf 11611185315)) (lf 136354475983060) (lf 3227925) (lf 6715425585324827770924)) (node (node (lf 12819226795) (lf 134700107169812) (lf 12819226795) (lf 12819226795)) (lf 1892579) (lf 3359063) (lf 98960341942324))) (node (node (node (lf 46732801155093) (lf 8043744286519220420662) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833775) (lf 828753600967917590) (lf 140200551833775) (lf 140200551833775)) (lf 1657386792662138960) (lf 98959939239960)) (node (node (lf 6375596055) (lf 1144050653250650170) (lf 6375596055) (lf 6375596055)) (node (lf 14966972619) (lf 855785096081817648) (lf 14966972619) (lf 14966972619)) (lf 2007261) (lf 6715425576528734748700)) (node (node (lf 1035927981531652258) (lf 8855446079352376918102) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15101305045) (lf 3522851) (lf 918828887084318764)) (node (node (lf 1466419) (lf 134700912476192) (lf 1466419) (lf 1466419)) (lf 61029942616135) (lf 3359079) (lf 1026919677798383668))))) (node (node (node (node (node (lf 155659) (lf 7822338320538517733428) (lf 155659) (lf 155659)) (node (lf 3959840803) (lf 134701181108260) (lf 3959840803) (lf 3959840803)) (lf 108203214782563847118798886) (lf 3342697)) (node (node (lf 117108525670547) (lf 9371909859828724056118) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650795946142) (lf 101165136642070) (lf 139650795946142) (lf 139650795946142)) (lf 140753663541484) (lf 1035926877187244056)) (node (node (lf 14966595743) (lf 1080976068271767616) (lf 14966595743) (lf 14966595743)) (node (lf 12396644407632502292496) (lf 855780690787549232) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563640414) (lf 8264952078723155656732)) (node (node (lf 1515687) (lf 8855473100950141190230) (lf 1515687) (lf 1515687)) (lf 14832738461) (lf 3309863) (lf 1026915279751823404))) (node (node (node (lf 188423) (lf 8855401024664405458996) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 134705074077790) (lf 1499191) (lf 1499191)) (lf 16040960171) (lf 3506553)) (node (node (lf 117658348609682) (lf 117653516058682) (lf 117658348609682) (lf 117658348609682)) (node (lf 11953868503918561476612) (lf 828752502127362080) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2023603) (lf 139646432919576)) (node (node (lf 87046200935750735069642768) (lf 1144031961552699456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698569923) (lf 122058139484240) (lf 14698569923) (lf 14698569923)) (lf 17248952545) (lf 1026906483658801180)) (node (node (lf 3288703013) (lf 9372063002007264231514) (lf 3288703013) (lf 3288703013)) (lf 122610245099679) (lf 3178813) (lf 8855392013067104190508))) (node (node (node (lf 81605370723245044590002182) (lf 9372026952319524274228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416639157) (lf 6051207673089068548108) (lf 12416639157) (lf 12416639157)) (lf 15906676941) (lf 4295442439)) (node (node (lf 119857237680274) (lf 963886874261880890) (lf 119857237680274) (lf 119857237680274)) (node (lf 14698520779) (lf 7010555471708161441828) (lf 14698520779) (lf 14698520779)) (lf 8523800631) (lf 1035944469373550616)) (node (node (lf 11476967587) (lf 1144040757645852736) (lf 11476967587) (lf 11476967587)) (node (lf 16577716439) (lf 8781650082664010203198) (lf 16577716439) (lf 16577716439)) (lf 3260685) (lf 8486457122796149047324)) (node (node (lf 3154468903) (lf 9372063008604333998182) (lf 3154468903) (lf 3154468903)) (lf 15101321377) (lf 3244363) (lf 9372062976718496792620))) (node (node (node (lf 10403094675) (lf 1008906378532094006) (lf 10403094675) (lf 10403094675)) (node (lf 434221) (lf 828750302298767380) (lf 434221) (lf 434221)) (lf 16040911023) (lf 1080949679992307736)) (node (node (lf 990879889489084556) (lf 1035951066443415610) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129757137707148) (lf 999900283486847014) (lf 129757137707148) (lf 129757137707148)) (lf 206716307161192) (lf 1035953265466703896)) (node (node (lf 15369412773) (lf 9150611997831264501844) (lf 15369412773) (lf 15369412773)) (lf 1558295504352788506) (lf 3326231) (lf 7896017206044386557996)) (node (node (lf 1450033) (lf 1103478675795738646) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 3440987) (lf 1008905279020417076)))) (node (node (node (node (lf 548883) (lf 9150503893848021368884) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 134701315325990) (lf 12282388643) (lf 12282388643)) (lf 130857387704486) (lf 3457393)) (node (node (lf 116558702747794) (lf 9150593966940080570422) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 101165136936982) (lf 35738356162593) (lf 35738356162593)) (lf 140753663541424) (lf 100059450884120)) (node (node (lf 12819095703) (lf 981901273039798336) (lf 12819095703) (lf 12819095703)) (node (lf 5839167571) (lf 104465953226814) (lf 5839167571) (lf 5839167571)) (lf 141304358953199) (lf 9150395794262824747036)) (node (node (lf 1515697) (lf 8412724223781565628506) (lf 1515697) (lf 1515697)) (lf 69825498701911) (lf 3408175) (lf 1144008871808286764))) (node (node (node (lf 221195) (lf 8412697181293080428596) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 16442245188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 130857723248842) (lf 3416479)) (node (node (lf 18143619768341) (lf 126450682822714) (lf 18143619768341) (lf 18143619768341)) (node (lf 56630687883331) (lf 8781442900588476366880) (lf 56630687883331) (lf 56630687883331)) (lf 1108019663920054450) (lf 119852807749656)) (node (node (lf 123156108132508) (lf 1117012562409111616) (lf 123156108132508) (lf 123156108132508)) (node (lf 186922681647172) (lf 1071978769453793374) (lf 186922681647172) (lf 186922681647172)) (lf 3293443) (lf 1144000075715264540)) (node (node (lf 95119232770189) (lf 9371972933313251541088) (lf 95119232770189) (lf 95119232770189)) (lf 8265145767599913156766) (lf 3547567) (lf 9371909854331165917228))) (node (node (node (lf 13825851550) (lf 963870381587251254) (lf 13825851550) (lf 13825851550)) (node (lf 136351858475188) (lf 7453160222693544607756) (lf 136351858475188) (lf 136351858475188)) (lf 69826572574823) (lf 126450682773515)) (node (node (lf 18143888236557) (lf 1080980466318344250) (lf 18143888236557) (lf 18143888236557)) (node (lf 981897982156300482) (lf 855774093852000292) (lf 981897982156300482) (lf 981897982156300482)) (lf 17114800375) (lf 981902372551442456)) (node (node (lf 12013887651) (lf 9150539935839179931724) (lf 12013887651) (lf 12013887651)) (node (lf 1761493) (lf 1071978764487606342) (lf 1761493) (lf 1761493)) (lf 3211535) (lf 8412724189696705167388)) (node (node (lf 7449600047) (lf 1103469879568367636) (lf 7449600047) (lf 7449600047)) (lf 6913040483) (lf 3244369) (lf 7822239241346715402292))) (node (node (node (lf 14161207443) (lf 1116992771199598646) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 101165002719252) (lf 1564735) (lf 1564735)) (lf 140203773452463) (lf 94562295316504)) (node (node (lf 2214846491) (lf 1080989262411497530) (lf 2214846491) (lf 2214846491)) (node (lf 6376005711) (lf 855775194034716710) (lf 6376005711) (lf 6376005711)) (lf 17249018103) (lf 1080990361923141656)) (node (node (lf 10847144907794593103878) (lf 8412697199984778100822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 999920078253867210) (lf 3195163) (lf 9150395803058917769260)) (node (node (lf 11216124826914795126800) (lf 134700241387542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1603336999258325028) (lf 3408225) (lf 1116991671687921716)))) (node (node (node (node (lf 1597587) (lf 8486457135990288580660) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 134701986119728) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 62129454243941) (lf 3506547)) (node (node (lf 30238247673875) (lf 9150611981338590085174) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033730115) (lf 855766399552307222) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 1008906378532012056)) (node (node (lf 1318945) (lf 1080980466318344256) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 104465953521726) (lf 6107619411) (lf 6107619411)) (lf 1153061708849987774) (lf 7822239228152575868956)) (node (node (lf 10994520702000933650442) (lf 8855464095949909688410) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 105784551419033653416149022) (lf 3309873) (lf 981879282807078956))) (node (node (node (lf 80999653353768227677749252) (lf 9371954894725486215220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841239) (lf 134705073340486) (lf 105015642841239) (lf 105015642841239)) (lf 130857051963562) (lf 3441023)) (node (node (lf 153933775577108) (lf 963882476215304250) (lf 153933775577108) (lf 153933775577108)) (node (lf 98531217821735768159698950) (lf 999900283084193824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007221) (lf 131948912050200)) (node (node (lf 2617548835) (lf 1117015860944044096) (lf 2617548835) (lf 2617548835)) (node (lf 14832803989) (lf 104460584517694) (lf 14832803989) (lf 14832803989)) (lf 3449251) (lf 981870486714056732)) (node (node (lf 1062946280693907596) (lf 9150666047623862812768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9371950412022486253726) (lf 3342661) (lf 9150593961442522431532))) (node (node (node (lf 3288604689) (lf 1035927976698921014) (lf 3288604689) (lf 3288604689)) (node (lf 11584834533905444192282) (lf 828753600296828940) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 17114734831) (lf 810733698323546136)) (node (node (lf 88521223397517) (lf 1035945568885194810) (lf 88521223397517) (lf 88521223397517)) (node (lf 42336231399437) (lf 7010528451209908797478) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975) (lf 1008926169741606936)) (node (node (lf 55528894275619) (lf 9150593979034708475980) (lf 55528894275619) (lf 55528894275619)) (lf 16711950549) (lf 3326223) (lf 8486529180390187106332)) (node (node (lf 12819243183) (lf 134702523645972) (lf 12819243183) (lf 12819243183)) (lf 1876195) (lf 3391829) (lf 8855256909476329340980))) (node (node (node (lf 29139004497941) (lf 8855392018564662329398) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 6272631657866327261206) (lf 69823216705591) (lf 69823216705591)) (lf 62129856913457) (lf 1116987273641295896)) (node (node (lf 2080595991) (lf 1117019159478976570) (lf 2080595991) (lf 2080595991)) (node (lf 6375989319) (lf 101166479114282) (lf 6375989319) (lf 6375989319)) (lf 2105581) (lf 774704901707366428)) (node (node (lf 12282355879) (lf 9371927891819419615318) (lf 12282355879) (lf 12282355879)) (lf 14832853205) (lf 3244321) (lf 7822239236948668891180)) (node (node (lf 16174686383) (lf 134702523744288) (lf 16174686383) (lf 16174686383)) (lf 134156258156708) (lf 3375461) (lf 963869282075672628)))) (node (node (node (node (lf 4630618117) (lf 8043744285419708792884) (lf 4630618117) (lf 4630618117)) (node (lf 1098979476296319140) (lf 134702926594110) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1621357445551800420) (lf 3408249)) (node (node (lf 84023517546408279781031942) (lf 9150666024534118629430) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 124258908455107) (lf 828753601236353050) (lf 124258908455107) (lf 124258908455107)) (lf 2007251) (lf 116553870163992)) (node (node (lf 53330676293661) (lf 1008923970718318656) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916691) (lf 122058139484230) (lf 14295916691) (lf 14295916691)) (lf 17249067249) (lf 918820090991296540)) (node (node (lf 1417261) (lf 9150621008329054142554) (lf 1417261) (lf 1417261)) (lf 140202833862863) (lf 3408183) (lf 1080958476085624876))) (node (node (node (lf 11544002701) (lf 9371972909123995729972) (lf 11544002701) (lf 11544002701)) (node (lf 9076653869361651925142) (lf 16442523728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1941677) (lf 94562295316491)) (node (node (lf 120407194837147) (lf 1035940071326974010) (lf 120407194837147) (lf 120407194837147)) (node (lf 12175256455500754599946) (lf 828753601907441700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147479) (lf 1026932871938015256)) (node (node (lf 2886000675) (lf 1117018059967332416) (lf 2886000675) (lf 2886000675)) (node (lf 52232641372183) (lf 999903577189777470) (lf 52232641372183) (lf 52232641372183)) (lf 3383707) (lf 1080949679992602652)) (node (node (lf 3288719403) (lf 9150666049822886068324) (lf 3288719403) (lf 3288719403)) (lf 193520556818464) (lf 3260743) (lf 8855473077860397006892))) (node (node (node (lf 1543675923) (lf 918834384642506806) (lf 1543675923) (lf 1543675923)) (node (lf 483357) (lf 855785093665898508) (lf 483357) (lf 483357)) (lf 140203907735759) (lf 963856087935844376)) (node (node (lf 121506840682637) (lf 1080983764853276730) (lf 121506840682637) (lf 121506840682637)) (node (lf 121509793849485) (lf 101166210383910) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943) (lf 1035951066443415576)) (node (node (lf 12148056227) (lf 9150566961834990714964) (lf 12148056227) (lf 12148056227)) (lf 1794139) (lf 3162391) (lf 810742494819418156)) (node (node (lf 16040452267) (lf 1103503964429336596) (lf 16040452267) (lf 16040452267)) (lf 15504007363) (lf 3408215) (lf 918833285130829876))) (node (node (node (lf 46732801187861) (lf 8265105215404137693238) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551833759) (lf 6494019608349008805910) (lf 140200551833759) (lf 140200551833759)) (lf 1657386792662138928) (lf 98960341893144)) (node (node (lf 6375858207) (lf 981896874993221696) (lf 6375858207) (lf 6375858207)) (node (lf 16040714443) (lf 101166881472560) (lf 16040714443) (lf 16040714443)) (lf 1941725) (lf 810733698726395932)) (node (node (lf 11879637157) (lf 8486529212276024311894) (lf 11879637157) (lf 11879637157)) (lf 15101305037) (lf 3178789) (lf 954857684640153644)) (node (node (lf 3691421747) (lf 134700912672800) (lf 3691421747) (lf 3691421747)) (lf 61029942616103) (lf 3457383) (lf 1035926877187342388))))) (node (node (node (node (node (lf 286731) (lf 7896125296833490157620) (lf 286731) (lf 286731)) (node (lf 12282405043) (lf 1103478676869480486) (lf 12282405043) (lf 12282405043)) (lf 108203214755541699262988326) (lf 3285391)) (node (node (lf 117110136283283) (lf 8855419040162426601526) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019320927797406) (lf 101165136658454) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1153054011731837104) (lf 1080962874132037656)) (node (node (lf 10671579287) (lf 1117004865827602496) (lf 10671579287) (lf 10671579287)) (node (lf 12396716465226540220432) (lf 855780690921766960) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1720444884563640382) (lf 8412526031313100505116)) (node (node (lf 12416589989) (lf 9371981935014948159574) (lf 12416589989) (lf 12416589989)) (lf 1826911) (lf 3326247) (lf 1035922479140782124))) (node (node (node (lf 319495) (lf 9150548929844295155764) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 16443179112) (lf 34638307581975) (lf 34638307581975)) (lf 16040878283) (lf 3539321)) (node (node (lf 117659959222418) (lf 119852807749690) (lf 117659959222418) (lf 117659959222418)) (node (lf 11953940561512599404548) (lf 828753601639006240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1859795) (lf 112155286831128)) (node (node (lf 87046201075363972919820304) (lf 1008926169741606976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14698569875) (lf 12348883024) (lf 14698569875) (lf 14698569875)) (lf 1157564758855909600) (lf 1035913683047759900)) (node (node (lf 26941055082509) (lf 8486529217773582450784) (lf 26941055082509) (lf 26941055082509)) (lf 140202699579599) (lf 3277117) (lf 9150539918246993887276))) (node (node (node (lf 1433759) (lf 100059853570102) (lf 1433759) (lf 1433759)) (node (lf 136901614297269) (lf 6272568601973985820684) (lf 136901614297269) (lf 136901614297269)) (lf 15906676909) (lf 4295442443)) (node (node (lf 119857371898002) (lf 1008922871206674490) (lf 119857371898002) (lf 119857371898002)) (node (lf 13893198019) (lf 792723701350400036) (lf 13893198019) (lf 13893198019)) (lf 7986798679) (lf 1080980466318344216)) (node (node (lf 12013838499) (lf 1117024657037197376) (lf 12013838499) (lf 12013838499)) (node (lf 14967038103) (lf 1071961172301643838) (lf 14967038103) (lf 14967038103)) (lf 3293453) (lf 8855392004271011168284)) (node (node (lf 4228243499) (lf 9372063014101892137072) (lf 4228243499) (lf 4228243499)) (lf 15101304993) (lf 3391821) (lf 819754092120686644))) (node (node (node (lf 12013707411) (lf 1026920777310011446) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 7010483405318030360596) (lf 434205) (lf 434205)) (lf 17114718415) (lf 1116978477548142616)) (node (node (lf 990878240020267148) (lf 1117015860944044090) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1695823) (lf 101166210678822) (lf 1695823) (lf 1695823)) (lf 206716307161192) (lf 1080989262411497496)) (node (node (lf 1026919682631049378) (lf 8855473099850629562452) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 122610379350219) (lf 3408153) (lf 8264952087519248678956)) (node (node (lf 62126769446957) (lf 134702523662358) (lf 62126769446957) (lf 62126769446957)) (lf 57731139018789) (lf 3211615) (lf 1026919677798334516)))) (node (node (node (node (lf 548899) (lf 9371864822732938641460) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 1103512761730449446) (lf 12282388627) (lf 12282388627)) (lf 135255434215590) (lf 3482023)) (node (node (lf 116560313360530) (lf 9371954895824997842998) (lf 116560313360530) (lf 116560313360530)) (node (lf 1441187619047604256) (lf 1071957876451164182) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140753663525040) (lf 100059853537304)) (node (node (lf 14966579351) (lf 1008922871206674496) (lf 14966579351) (lf 14966579351)) (node (lf 6107603027) (lf 104465953243198) (lf 6107603027) (lf 6107603027)) (lf 140204310388959) (lf 9371756723147742019612)) (node (node (lf 101166882275492) (lf 8486511200076538052698) (lf 101166882275492) (lf 101166882275492)) (lf 69825498701903) (lf 3178801) (lf 918828887084367916))) (node (node (node (lf 352267) (lf 9371927873127721943092) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 16442327108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 130857723248810) (lf 3359103)) (node (node (lf 1261025489527685140) (lf 131948912050234) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12027664488512300269574) (lf 101165807730720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2040053) (lf 123151745286168)) (node (node (lf 15033704606) (lf 1026943867054456896) (lf 15033704606) (lf 15033704606)) (node (lf 186922681647124) (lf 130854232637544) (lf 186922681647124) (lf 186922681647124)) (lf 3318163) (lf 918820090991345692)) (node (node (lf 130304007577741) (lf 8855473106447699329120) (lf 130304007577741) (lf 130304007577741)) (lf 9371954918371161194654) (lf 3178821) (lf 8855419034664868462636))) (node (node (node (lf 2214731789) (lf 981884780365168694) (lf 2214731789) (lf 2214731789)) (node (lf 4228341803) (lf 675616915288408076) (lf 4228341803) (lf 4228341803)) (lf 62129856897071) (lf 123151745286151)) (node (node (lf 15944730714125) (lf 1117009263874179130) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 855774094523088932) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 1008923970718318616)) (node (node (lf 15235113123) (lf 9150548943038434689100) (lf 15235113123) (lf 15235113123)) (lf 1843415) (lf 3244303) (lf 8486511165991677591580)) (node (node (lf 91277957943850287122169894) (lf 1103472078591655956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6778806339) (lf 3260753) (lf 7896026217641687826484))) (node (node (node (lf 1220629) (lf 1144014369366474806) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 8191210134026410508308) (lf 35738356244535) (lf 35738356244535)) (lf 9372026984762097385646) (lf 954857684640038936)) (node (node (lf 2214846487) (lf 1117018059967332410) (lf 2214846487) (lf 2214846487)) (node (lf 7449747535) (lf 8191210143922015158310) (lf 7449747535) (lf 7449747535)) (lf 17249018041) (lf 1144040757645852696)) (node (node (lf 10847144912192639614982) (lf 8486484176279750525014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 999920078253867162) (lf 3277083) (lf 9371756731943835041836)) (node (node (lf 91882494649641645491191824) (lf 134700241584150) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 134156258156770) (lf 3440993) (lf 1144013269854797876)))) (node (node (node (node (lf 1597603) (lf 8855392017465150701620) (lf 1597603) (lf 1597603)) (node (lf 101716973740181) (lf 134701986136112) (lf 101716973740181) (lf 101716973740181)) (lf 66527500755045) (lf 3539315)) (node (node (lf 47832447000599) (lf 9371972910223507357750) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033746499) (lf 909809593067536406) (lf 5033746499) (lf 5033746499)) (lf 1666396739890462770) (lf 1080963973643681816)) (node (node (lf 53328528793625) (lf 1117009263874179136) (lf 53328528793625) (lf 53328528793625)) (node (lf 14430150867) (lf 12348686404) (lf 14430150867) (lf 14430150867)) (lf 1153061708313116862) (lf 9150404801462079504412)) (node (node (lf 11745468587) (lf 9150612001129799385178) (lf 11745468587) (lf 11745468587)) (lf 140202833862875) (lf 3326257) (lf 1008900880973955116))) (node (node (node (lf 81000833945388945089052676) (lf 8486529193584326639668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 16442523718) (lf 135802505322647) (lf 135802505322647)) (lf 1974509) (lf 3506559)) (node (node (lf 1269787) (lf 981896874993221690) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 101165808025632) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 136347495432216)) (node (node (lf 2885984291) (lf 1144037459110920256) (lf 2885984291) (lf 2885984291)) (node (lf 1098999269653364884) (lf 104458973921342) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3482023) (lf 1008892084880932892)) (node (node (lf 1062944631225090188) (lf 9372026976508780085344) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1843297) (lf 3162439) (lf 8486529189186280128556))) (node (node (node (lf 5436088337) (lf 1080963973643714614) (lf 5436088337) (lf 5436088337)) (node (lf 532539) (lf 765688909446594572) (lf 532539) (lf 532539)) (lf 16175194319) (lf 819740897712504856)) (node (node (lf 86322065875085) (lf 1080981565829988410) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388872717) (lf 828759099599880230) (lf 44535388872717) (lf 44535388872717)) (lf 17114783959) (lf 1117012562409111576)) (node (node (lf 10773132750418740527108) (lf 8855473095452583051340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 2040021) (lf 3178773) (lf 8855464061865049227292)) (node (node (lf 16040468655) (lf 134700107071508) (lf 16040468655) (lf 16040468655)) (lf 15369789635) (lf 3424597) (lf 9150404814656219037748))) (node (node (node (lf 46731190542357) (lf 9150539923744552026166) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672815) (lf 6493992586751244533782) (lf 69823216672815) (lf 69823216672815)) (lf 62129856716849) (lf 1144008871808172056)) (node (node (lf 4228112411) (lf 1144040757645852730) (lf 4228112411) (lf 4228112411)) (node (lf 7449731143) (lf 8191210146121038413866) (lf 7449731143) (lf 7449731143)) (lf 2105565) (lf 774704902110019612)) (node (node (lf 15503581351) (lf 8412724221582542372950) (lf 15503581351) (lf 15503581351)) (lf 14832853197) (lf 3277089) (lf 9371765739143089799212)) (node (node (lf 16174686381) (lf 134700912377888) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 3391845) (lf 981883680853590068)))) (node (node (node (node (lf 2483200005) (lf 8265105214304626065460) (lf 2483200005) (lf 2483200005)) (node (lf 1098979476296319124) (lf 16443179076) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1621361843598311524) (lf 3424633)) (node (node (lf 118209782145171) (lf 9372062982216054931510) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 101165405175834) (lf 55531042086981) (lf 55531042086981)) (lf 2007219) (lf 117653516009496)) (node (node (lf 53328528744465) (lf 1026938369496236096) (lf 53328528744465) (lf 53328528744465)) (node (lf 14698602707) (lf 12348883014) (lf 14698602707) (lf 14698602707)) (lf 17249067233) (lf 954848888547131420)) (node (node (lf 26941055131685) (lf 9371981937213971415130) (lf 26941055131685) (lf 26941055131685)) (lf 140202833862815) (lf 3424567) (lf 1116987273641459756))) (node (node (node (lf 13691486349) (lf 8855473082258443518004) (lf 13691486349) (lf 13691486349)) (node (lf 9076626847213796245654) (lf 134706147213392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16175177957) (lf 98959939239947)) (node (node (lf 120407060603027) (lf 1080976068271767610) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410416455883) (lf 7010510435711887654948) (lf 120410416455883) (lf 120410416455883)) (lf 8121147447) (lf 1035940071326973976)) (node (node (lf 3422871587) (lf 1144039658134208576) (lf 3422871587) (lf 3422871587)) (node (lf 12618104422856248672326) (lf 104460584615998) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178765) (lf 1116978477548437532)) (node (node (lf 3288719399) (lf 9372026978707803340900) (lf 3288719399) (lf 3288719399)) (lf 193520556703776) (lf 3293511) (lf 9150620983040286703660))) (node (node (node (lf 1812111379) (lf 954863182198341686) (lf 1812111379) (lf 1812111379)) (node (lf 532533) (lf 101164465651724) (lf 532533) (lf 532533)) (lf 140203907735727) (lf 1008892084880637976)) (node (node (lf 121506572181645) (lf 1117012562409111610) (lf 121506572181645) (lf 121506572181645)) (node (lf 130305886871693) (lf 101166210400294) (lf 130305886871693) (lf 130305886871693)) (lf 16577650871) (lf 1080987063388209176)) (node (node (lf 99517413499043) (lf 9150593983432754987092) (lf 99517413499043) (lf 99517413499043)) (lf 52232909905947) (lf 3211543) (lf 810742495222071340)) (node (node (lf 12819226791) (lf 134700107366420) (lf 12819226791) (lf 12819226791)) (lf 15504007331) (lf 3424599) (lf 954862082686664756))) (node (node (node (lf 83417800140907063963435012) (lf 8486466144289054965814) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015575691422) (lf 828755799991205910) (lf 105015575691422) (lf 105015575691422)) (lf 1657386792259289136) (lf 918833285130780696)) (node (node (lf 10805829787) (lf 1008918473160097856) (lf 10805829787) (lf 10805829787)) (node (lf 16040845519) (lf 101166881488944) (lf 16040845519) (lf 16040845519)) (lf 140753864851676) (lf 810733699129049116)) (node (node (lf 1368229) (lf 8855464093750886432854) (lf 1368229) (lf 1368229)) (lf 15101304989) (lf 3195173) (lf 963864884029112364)) (node (node (lf 3959857203) (lf 1103512761327796256) (lf 3959857203) (lf 3959857203)) (lf 57731273252903) (lf 3178857) (lf 1080962874132135988))))))
set_option maxRecDepth 524288 in
private def p17937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ba60cc52109fd10fe21f848e982f0e2c1de4c158baa17dc1f484930659304e18685d50659304618c8336981f137c11e4b89896a13fa1bbc377058a0db2329c30f0bcb2e242f2464d8ca6095c3264c0d82420efa1ecc3d907ae0062605c31906d9302622f804c825304a40264c078112088216cc165043900c6018802b06020b62602c4d70a31001e01385bf0b762eac2a7800702d9300e2a085b898030f6c2164bff86fe03a21d0c3a1063e0db25fec44905c52fee029801d05ae00e25fcc101025d2fde081812e97c30f8c5f04bf5870613fa0cac02f038e06542aa800f0b820aba5dac02f038e2ed20cac02f038e094c0ca4bf386fa0b82159c45d0a2105be159816e97e3081c10e412b820204aa5f7c43b08652fb6233851097d70f541f74be9886e11542184be7822209fa5ebc38109fd2f4e12980f701712dae0888b6a97a30234048806704392ede14982ae88af115c02645a988a216a42c34ba782da003c1584235846e08d42564b6b83c62daa159cbb7056518c616b8036836306c427f409d867a0272316c1e308dd18ae041862982ba0062310c2cf060d185630a827e8c3312d4257824c8c2f1704158461583c61442308c2930561183e26b85108c1710ec27f45e18bc216321cdc51f09ae0e6c28846098be20eea120c25900fd08e611c84a50481181e5db82b08c0b009c5d3460380b22f5a0c9c02f032517ce1768bd08bbf07045e9409981de026205cc02d017105ae013816a807300ac01c40bb805a02ea158c029056100d60158034857700c415d42af80520aba15ac02905690ace01482b282df009c0b7409d804a027204dc02501350ae601882b8806f00ac01b42bd80620af22e3c6210bbd167e310859e8b5b18b42e3455b8c32156a2c7c6290b1d14a63148528828716b40a145ab8b5a16aa2f8c5f30be117862f985e08bb317cc2ec45fd8c1e17f22bdc6310af517ee31885fa8b5316a430545e98b5218122e8c5a90ba116d62d485b48b6317a430445a78bd2180a298c6070a6115de30385768a5718ac29545a58c5616c22bfc62b0afd125e30b84968b1b185424b457b8c22125a135c5a504d514c62d3826a839f16340e741438af6050a008c531002114ae29580108a5314a40084be381da2f8a5b8c4af16e1088625a822087df12c41f743f589620fd21f8c4b107e10fce25883f2866f12cc19b421f896a087a111c4b50445087625a821c89e312bc2784be58a3e13fa5d7c101175d2f8e016805f019602e25f0c3e100312f7e08080a28b0b1124170456b8c5215aa296c0110a5a161204cc05d015a02622c4c101009906562c4819483e311e41844045808a11dc0f849b987ce26e20b6c02702d92f7612d871a8aa315440224bdb8e2209cc38d4bd9869e04ba5ebc477060d2f56064812a8b8718ac2e14561808a158404d41d383a601322a5c0450a9618a42e483068aab1554022458f8a9601120f8c58f03e12e9e5d3816c8c2718b4309849697a70a340f84bd187720c225d9c011008a2ecc295458b8bd2162a5e7c10f068e02922d9c6190b652f360318bba8b8316a42e0454d8a9a01125dac253008a2ed405c43af808a0c241d7854a8327094c0c94bcb871226b2306c1090c192f2601781928b4718b42d14bc78ba216a42a445478b1617a42a3452d8bd214b25d0c30f174114e629c85d896e72dcc1de4bc58972139a2f1c62d0bc5187e310861e8aa7154c0224bc38bc217cc31b45d58c5a17525e0c4c3071a14225b0c41716c118be318862f17352efe3d883930f552ef617f83b09777043411980a28b1301145d985888b0718642c145418c5615025afcb5f03d917d65ac85f497730fac5d6c497175a17d2299c5c1008a14cc2aa454f8a9e01122ddc6190b752ede2c285e90b7d16561e2812e83df07bc02245618ac218642a741ef8aa607bc297c52f0b291576314855c8adf181c2b7456d8c5615b22dbc6290b6d2ed62b68bb38c561532306c1d50509048e02a8123008a18342b94bb182060a125d7c063014515663158558975b18c43084bab8a5e16125d4c05702452e9e2c280450a5e154a5d2c06b018d2e8e0f48b5f808a163e2c7860d8c52152a29bc5370c192d6e5ad84e4850712e45af42818506011c14045a180920a1229dc53b0b412e861978b9f8bb213a429cc5390c4914f629e862e973b046c1de4b9b897214222ccc62d0b312e6625a8b988a7b14f430d84e89733081c10f4b9782220a145cac04b07652e465c88784972712bc29084f09723095c3cc4b8f97060ef25c6c4b909d1051e0a38018971704841de4b898bae0cba5c3c4c50a11166e318859a970b0eec5c1c5d50c5a17b25c0c0970459175e31085d696ff133428945698a7215a229ac5350b3e08b25bec5d30bb718c42ed4b7b8996025c1a04b7983b6066a5bbc43b06ee0b141704b7587762dce30f86210bdd2dc628d84f096df1314139822a96db0c3419648bb9176230420d88be8ac716f40a4c6070ac5051e0a3814909592dae17f804c96d304141d64b6780c602325b2c37d05c90ebe31485c887570ebc02483aa96c70e1427f414b8296066a5b0c4e707d618742fbc62d0bed2d7e2738b5d8a0e2d6e30d8b598c6218ba5abc4bd09d12d5625f84e88e532d5412b82630e512d5639e825d115d2d4e18d831d00312d460a581d902f52d3e1c4831506c5) (ReplayFast.packedGroup 6 0x14126a0c25f1a8134e669c876c8ecf1d9c3fc4d43853e30526a0c2650f3d1d9e13087668edf1dbc12f82650f411dbe3b78261100534fe12f89349a7b097c49747ad8eee1eb404b86768d1701dc3454d3b8932126c2044d3984c2200268fc5a70b7d17e668f85f89a6f0e3428245fb8bf6186a5b0c3cd09762d8269ac1fd099215ea699c4dd047d34c626e8d209a5f09943cc4d2d84c21da2695c5211a53134c12484f09a4f13342884d258896121214dc2990535348e12f82650f2131ce20b8c729a4305e42074d1f8bb20cc268ec03f03710fb61f6832c9a370a7c5b64d1989b610224b6c30f061a25b268bc4d70959345608e81190db5334e66987389a270e344b64ccd8a363332672c25919c9344600a808e9a1f095c3f44d0d8fca095c3fc4ce399c209646714d0b84be09644544d0984be09644534d078fc6095c3fb492984be24a2682c25f1279340e12f8946842b07f410a4ca1895e3282680c321003133fe26282730a0d33e62ec85f899eb33e467a4cdd883233cc66e863499fb10646394cfb889a106414140c3820e01ac0614cf984ce097c39f4cf7883611f267ac70d04c62002675c61d09d5194e3298cea99e71304226850499e30e2463c4cef899e1022676c07d00f619a2675c30f149d0c8e19184ac92f30e4c4bc4ce980fa01ec32d4c19895e3062673c52507952e7e5cf833099cb097c4584ce384be228a670c7df04ae1fca66fc047025d18be31784e88a7b12e429e8bc099bb187c5e24cdb889a314a66cc0ff0099335e133825f0e6d197e03d807d0cbd33560b183f498ef1874272471b8e3631da669c11b0d6133463fd82630e0d1c0638082630fe519560908654999f096446c4ccd899a1452665c9fd14820ee451e471b84be099c12c871a98ef31dc13182570df931de37f825d0fb500060e08000976b03dc5da4c67882e31da201c4c1080529466338a5098af009c62b4c33898630ca301c2ef0c0518c6029863098c30c346304c5b820a316a664c525091d331e220848e8be7015c2f945df80aa177a15cc2e90571329e0858ca6990f0e146434cc5820202921f5c41507d52dfe1398b868133009404c41d98a362dfa0a5c1d90295330e17f81dd0099330618083ba997f097c12c86468a7314e45ab4cbd897a2e7c2e24cbb8952103a65cc3d507e132de12c82570cf932d628f8514985730ac12b825d0e6132ce12b825d0e6532c620d841911d532be26384bd098627120b5c135039205aa656c31906dd32ae1ef801896b712e45ad850485730a5416882b89953008c1f382a6994f0bec1b583b0994b01ac5dd4ca388760f84161842c82830dfc2928140875f070402c8479075d31de25d83cd18ee139a129c40104a5328629184fe993f0e140744c9d87020cda24ec49d09320d2a64dc0d5007d32661be8be4992f0c3c1964c958a7a1412069c0d3024916062c0816a99270d741d64c9181f60cf404d4c8f87de129c19b4c8d826a05aa201c44d080504f609e86048b2318bc5e2457f8afe16420a0c44309fd04fe0a0813f0af5322e272857b0c3500162de85bb0292153c002809a882312d45b1440d882212842064c8989721412162c2c50859321e224803b05c9162e09a858a990b2dcc275424184822f8a641c5f10779320622384fe8c13182431b4c7f98f62dea63ec37909fd2df61a08b7d06592dc62668b7087a70f4c2074c7b8bb617aa63cc30d0b8a2df45bd45c580f630a22c5c1bf0c09151e25384ab02a115161bc80e8856704d4129c1cb02d9064e2d985c4806b1474159400b88c60f6c204400389b2144a000c2530342000c05c80010016151a001c5710ade162c2a28193000600d22a3c1bd0a8d123606a803c85370a6c2564489891213d4246481380ca031a3a1c81318f2198403d874298f301d403e86c290271a0c3838077102531de30e85f707d131d626a851098e712ec272449386fe0f2a1f6c49306560fb2638c4fd0082039254cc20b010e0882527c38b06c506d6224803b0369292e0b0822285ab01dc61442d385a6293c1688a4a85a70b4c16a8a9898df133c2784c6d8b1a17641964c6b8bb21632634c2750505319e0d1819f14b1294652881a11589319625f8ba098c70c3c1974b8189962e02630c4cb012e01dc1a08b7d065d14ee25f8c608a6b14d431a422d8a7608b2630c22d09d214ee29d862698bf17643128b5489231244249833e829b05340a784ac98bb2d3c1c485e30bda0ef262dc3c50765316601381350a51315e0e480fd0a9d31560d5804098a713042834c51820a01320d4c1d10352313e0a2819a989b24e413087b68c5f18bc30d4c4b8f8a09844a547b18f6224b25ecc10317b11ec613087b0989311f45e4c5370c45151e0d080350a8e2f22623c56f0a8a00da622c0f500c202e2621c3b7060931060ed804c987f040c0264561804a158261ec51f0a2130ee1ee84dd095930e617b83fb056102ae083806b015530de08481db04fd30d60d78040986730a41c68c318ba62d642824c2f84be1fba616cc2d04ae097412d81610ded30b6616871b04c2058437a4c2d84c609a40b0877898571c7c13188a287d70f341f54c29861a0cba2ebc30d0bad2e3e186838d171e0cba5dcc3cd1771309e1c68bc1184b0ef4611c5f10c6d175e5e0832f0bae18d2610c1610439307e12f88ac983b10dc27f4c1b85fe)) (q (ReplayFast.packedGroup 6 0x106420d896092cf258c20b89668da701ec37846cd8d9a1b4c371404580b20112713c43d07b610ba5fac4b317e931de0338018982b305463b4e2587b6118468c4e2388c21022710c163088e0fca6e8cdd1003137c617f8df09a4f1184693457f89ae0ea428a41e989aa1184205415783d215fc0ab41278772049a70fc41b0ea932261c58c8897870c342618bc1071a2f0a0c9c2950576064c1534d6387b6358a1fac44507e938761c183369c3709145f84ddb88a630026c9cb0f07fe2b6a003c1bf07fe001a1efc4db07be364c00c4ca1928a22b413a886884a70bdc09a829304a5164e09385770b25026e030809a9663018405d414d829a2de2575c10f015101160e18044959b2b7c1138b0e957f16d42a447338e660ffc56683e716611d4e21e8ca08e9f1d3c33181210e751cce55f83e715d518166ab85e98202038a2c3c06b1bb5003e1fe82b30b0e17a420e4007800e0ac4004800f0c0919763998121023a1972399c6ab02361cca334c669126e1ae408d87408cd319a43a981190dc519a6090811d0cd1386617c82ef07750f5621c83d49c2f0094013822e880f105c2034e1586e60e5c1b74e1380c6029a708c10d01512db62ea85c48a7314e45b64d4785d20c1a3b0cd470ec1383e1398b5c9c1b1e3c12b877a8bcf0bec1664395872a02ec2b685e69c170f6c2054e0985960db25e2c419178917d666d85f507d5381e02c82ed174537966f28b8c8b2f10041fe8b1e8a6b131429a8b8683db01640f683070ba2165a702c2f1052e0aba0a7c19b029e10b204ec0fb0139335621e8cd487ab0f542174e0388aa121a700c455085d32b61ba8cac9bff084c1f54dfd898614d45e04dfb85ee04d41294df9856e10b230bc617002137de25484a1047d07fe0ff857a866712cc256833304413796609861c9bab02b46ea4d63886e37925fec03b17f9181e1c08d62817f0de405f419581ee0652002c0250009094e200860704a537560778dd49bdf147c1b98dee9beb082c10f4df3873e0f2a604c1e304fd117622e8c089be3075c6284def872e0f2a6f6c38b170d37ae217814b082537466e48dd087af07d422c848880a30f5c1f7400180a200026d8c3791b6137a625484a10479379e0b881508d1b09c4346428582220a126d8cdb106e20e84085804c818f03fc063497392e6252a6d6c4df1acd32be6578dac8ebb095c3ae4de588a610ba191c4db0645378e06380e49bc309cc13887709b5f09bc3ec40bf817e36ba6efc1d103ae10ba6eec1d10335376e08380a49bb3095c3c64631803a18c26ebc10700d6028a6eac05d0135366e14c82cc847708fc11d810d01490286050823e9ac335841b8497391f609bc44f486390c60e2c432495d9b3625cc4ae40bd817a0dba116c4b9045a2e326e3c25b04c222ca6e0cdc11b8d374e11f806d0959374626f83229b9f10cc22c819a9b9b020c00c4dcb8412082c00c4dc9841a083c00c4b5d89722d7264ac4b9192936d66da8d569b8f22c413a886c9b8b22cc12c880298a72ca42818b108db3022411146d58a16314c4ce838b13611b3e138827310991a9613786a48d9b1b3436a83930d9d1b4e36c83890da5370e451827510bd3706139827110b136fe4688257123136f6496838b126936ee2cf86349b6f134c6db4ca186fe3282033c06700d212b26cec4b91b392e3e03d8b8e9b7301240974db7841e08ea6dac10501c52ff61c28bfc9b6713dc0714db186f20db26d7c32706dd36b625d89869b571f2413a87da9b53106c1398282907f105c20d883e9b4f05c411f4da59aba13926d1c25f10893686314821c92370c3c186891a9b3f130c5e185049b3b130c2628882975b2eb41f54d9b861e0c544ad4cab89b612b41ee8caa9ac7110417043df87be358a6ccc4c3012e2dfc5e1cbc30681365e2ea8d248c5f12e43174d9589ba05e46c9c3dd081d36461c8838f1b1530ee1908c3a9b1f097c3e84d8d978e0c1222dc51d08b6121228cc387089614626c5c05908ee070c5af47ab84ca1eaa612c5db0c351d9e04b87aa8b1b132c0fe858c86cb0d943b34509984a14226c4c15304411ee613087b892e30e2c1c689709b0f01bc6144d85927e097c41e4d83898613143e746cd87160e343664d8184962dc26bfc013011d34be17d83ac9a5b34bc12f8d2c9a5f34bc3fd4d7d87120ef26bdc189091d35e604780e29aef131c6bac30d18d92d765ae84e89ae70bfc1d64d7198fe0eea6b7c4d50a2535b61908d169ad70c8414e4d258c6634926b4c16507e1359e19084ac8f53246c13087a8970b2e1464b4d2589860e346924cfd871a33ca136c38704da33325bdc31507122dea5e4cd53179233f26b2c4db081d358e0b9840e96eb2dd42744d418082039a69ccd411a71348e48b825f10311d8e69187630fe5358617d83b29abf0e3463c4d5d897212fc25d889a905f09843ad47658eca09843fa481d903a20bc1c48828903b0e341c5881c9ab713a425f84bd10c1356609780e49aaf04bc0714d5589ea144a3dac2650f6931266248bc49aa7113420c847a86cb099412f8796816f02dc1b24d51871a2e72693c51b1a4d353e051834a9a9b097c49c4d138716344a6a5c27317813526444892d04e6269262ec12118b90b9601e82e492ef0e4c4bb476384c21d8a4b9c30d12e5351e12f878e8ed71ff4130876a9a8b01ec1974d259a4a) (ReplayFast.packedGroup 6 0x9d4457481f9b5a37423e0c31512190ed61da83ac895b12b4193c327064a0062169c2d314fa293416b8a9a876b0ed428f851283df0a340f7402f80b200ba118cdbb04610c26177847706110f8e21e83e3033210ba34ece5b18062fea344c69d0d121cb23dfc8350726207a3ddc97713591be62598bd68b2f2cbc2cb8ae68ccb1eec3e087c50bea1efa03ec70b0cca01f434340c5818a1cac12d86f8938327144e384151381153e1788b228a8b1514070409b8ac6026a2a2c545174900be01781bd0a9d206e28e8e028e9712ac18d831d0c52301a2fcc29f0bf20fa2205c4a50952102a38cc19907c6379a386c19902a115f6180847e82b314a42be81588d171a2c724874b00ea206a34ecbdb0d131c643a082750e2519ee344869d0cf51a2603a80770fbd199e333870d00ee01d440c46678d92199c03e86889b5f09cc13887c694f336bc3f744078976101a418ca8d14f20f9c542471984e209bc38c470790621c1c08e87fa9ccb362c1df4e6382420464391469d8d3a1c7c03d86588d3b01f403a869c9cc324ec72fc25711d9090e0c28242838f07240e38ad294ef07cc02646df8dbe1ad408e866490ab215453b43a388aa0e8a392c8ab04c61c92060c0c106e1397613a8bc0970f09d45c34885897e12e44424d37898634da000c0f700010a5616882949cb70bac5db445f8a3a117a639c19d18e52fce2208bf283d30f6c0f44e01886e3802657c4e3195d0dae220836a98170dd46054beb81b200fa21cc43917d538b626b8e2c9bb710dc6ed4ba5820e2e920cac0290329374e1078dd29b9f10dc6e74d8b85de362a657c4b9195d0dae2908484838b0dac0e2409b81ea026a72cc14516f1305614f8c1486c70d8c15b8e0a99f30f3468d841519f20fa26d8c44317e9340e1378be69903167c1154a5b812e296a5f8c09717e12dce5b98b5697e309d41018dfc97cf080c5c04bdd896232022c9c0550b250b266d882c9009a0e961d280bc94eb13dc12584f1094a087a523c433085a07742374a4594ea2914523422f812e08ba123c24717e12afe0a98b60952f080c309478b85d60c1a152c01d054a2afc01b40b3804a02ca299c0290a65177e1a385868b27164c2ef47319a06210a241c0ef02491206241848109fd1bde1a38aea8deb01d403d873088d711ac288436d86da1bdc12b86f486db09845ee40c584d209743c540c181820314085836c94fb0b4c54b4a758066291453a81a714f91a16009808c83bf077c5f346638cc6396403b807d0d093966362807510290ad617a833d0569340626a85148c2b185428a406980d2340272bc5251839395622a84d70a3a144a641c6cf10c10e661cc80bc858b10ec1624c47802e066c0ee8ca28a67351c17b8532809f007402780cd188e02ea638c44318e10fc62618d371b3e30cc31b80ad19050f661ec83f09ca70c0423d445f88aa144a0fac51d03ea117a697c3d907dd115e22c845698a3372c11043e9853e0fa252dc4eb015e15a43124a5783ee110c6644a5382c2386a40bc44903711d1e453825d0e691c2e3a3807700f61c2a3a3c74700ea205a4c7c2fb18a1068e0d18a5b14a6067c52b498b8712262a4b7c96f071a263a4c8c99112e2268a61fc0ff025907160858d2e827b071409e4af184ea080c04b822c958f04441d94ac185da03f42c746a583c630fa346c68d0d4a09cc13a869a83472b0457881a3158d2b060d381a11581394623782fd08652da61e28b68974f06fc17583ff03e217342dd8583174d393e17e8e4a8c230bac3084e4d887a06e25b4c2fb16d1392e0eb804c800b0014157416b844e05aa174c3db0856102a14ac2e9052a0aea505c05908f2282a68fcd1f0841378608780a4883b107415841f180b207c220ecd1f083904f6017813c8b270a34078859298e311046384c2f9b8a095c61746d58a0e12e436a479f8f3e095c3c54dc1888607dc69f4c739c8e096c13087da880f31cc2fd84069943328447b826f113529de44b893f04de23c242ac85510ce09d4455485584e609c4429478d994209cc13888548eef1ddc3b9877904ea1e823bbcde10eee09bc3c646a58d1a1a9435c468d8d1a1a624b9cdc112e5292643282751151101e1e68406948b29140d1819f1491291652281a114ed1df612b877c9c931a2c36540bd86f202f2723c25f04ca09643bc4e0b870a0b8265bccb70d36097c33d4d47852630e201ac39d006933b65218bc7946e10045064a0b85a2351a3a2c74507fa0ffc51c4745941e0fec505470f978e0c1a384c4531c1515862b080050d1f003415746638cc61d1403d87088d1b1a34347468b99da1a2c38745e5861e17941b1485184e209cc4284e45820a04ba721c87911a209bc48c4e4191b6221413789249c7f0c041df4e3d848a2e6271dc37f17c938e628e844109092d8e2248b628813129425484089a6b0c5469a4e37830a103a65dc4a519750dce1b983709c4713541ed8e229c6b110c60c4e338e7a1d0466d873a9a7f05840d943a38746183a369c1ab00791a4e69f88188cf312bc25984b510861b4c4b546578cf21a4c03e86569a43126c24c8d209c6320fc41b8419107134fe14f880c96d30dac5b441d383a6102a663c1f7198d20ce69f88329a7b34f44184e2f8b6e16ba716c3a700691d2620c86e68e1b1d2403d870c9c5725944b5841512d1117e22f84869c53))) (q (q (ReplayFast.packedGroup 6 0x38640e180f3024502de631806f016d1e0e3cb82570f05241628e85148f83246c3e047979cf21e5a42fc8a704b61e52223c4471a5d0d8e1c48362905f32cc42f481184be204208cc1190e711c2e3a18a648deb245460a89048d5333a437a86a88cfb20bc33e87c88d8f098c396407d80fa1c2c363478f84061f6a3bdc78f04ae09843bd44118a3a1042669c3a91c1132ce13187149553097c3e7482f84be20ba340c25f0d0122ae3e487f984b2211a055c0a90156384c0808aa88bd302a40558e130bd11df6132866c8e23098c12b87108ea3097c13186fa8e9b097c3cd473d8a3a36c239cc73d02421d42330c6611a2a334c497430980b20c22093c057024d0e8e28e83a28e0b147c455439581f20e52164c31f0591049e07981268cfb09943b946618e721984090874c8cab195437f867d02361fe232ac2630caa1c12390ccb30e42392a335c26104ae19aa32dce7704c21df232cc65b04c6095c32c4e7b908e0974389465b8cb6097434d47378e6e09744544e4b99662292397c25710991c7638e88a104ba1cba38ec26304ae1c72721c29d0946103a43fc4ab042e32723c7c87f0f1d370e7218d6d9b8609cc12b884a92170f746b64629840e13741228179047e12d404f8c3b0c511f063e0890a9c3f0c3c63648ed91e6105c4764857883612423c2c25710ad1c963c287249ad3095c4a04cd99a9a38c23c2c2570f09270e4df84171385039e0738db919b126162548d688eb324ec20b89408eaf25fc20b898485530aa420c8e1e8b6b26a420b89ae85531d6420b8756802300442da82a89133051c44984171131343e14f85388d0f392c343491f9042097c48f415f870602240af4a5d96222c3c5418b0d14ba300c5894ca1882e1e324bacc63185225d240ecd130749183e1d4860e8ffb343c3fe47e7903a1f9a60fc259183d25e625f84bb112125be0b08d1c8f1b1e34650479b84ae1f823c3c7870f35244612b89108df312ec37c489b92de0e2c4bc4897828e225c20b889a9cf3096c45445e78112179a6ecce4702ba37626a7c371063e02fc6a74e479b9608726eccdcd1b96087a3d0cdc71bb21e823b8ce4704c2095c3b84e47908e096c3b9475d9c8e31cc3ae875e9cef1e4412d88a290ff096c450468584121a1237cc4bd097e21fa224c4490df139d64cc838913051e2673a825704c21e2273ac79d04b622ba5c8c25f0fb112465c882610921363e6c78866903b095c3fd462b80ce0232028c445103a0fd40428050828f10e4315405180a212c41f784a70942051a08ec74f0232047436e4e73871226ca455c4d904fa0e7c28a476b8ed622ac3fe476b84be1daa3cdc79b04b622b2475c25711d539c6529836c8e771cec12e88ac91570964456478584ba1ce2248c25b11550fe630985c707f21242315c62b0f0939a64788257127d1e16734825f04ae1f9c52982610f0939a645582590ff6294c734462b9ce2105c315825f1a1e294c3c3c25704c21e1a738c4170c5622b412c87fd14a6096c3cd482384be208a4c6c94504ae23da3ddc26304ae1c9a1d2c7bb13190dc618f83a481830c641ba80c100ca0dc2390c2630e41304e60986328ef309ec026436d86da098c134825d0ef11e0e13087829cdf13e4279848e96eb12e41c58b74959b13f427b84868e13098c381462b8c5613740bc8708918b095c462462b959a18ac20d84171282106c20b825f107e294c3dec2610f7939b620b8e6c9c97097c35a42ff85fe392a736c25f1281398673087eb84be095c3f54e61915e09643ff4da384be20926cacda312911ede04380188e97097c358462b9cc21d2c73584191c7a294c70d862b1b2a1edc12d8cb09cd7392412f82570fcd392672488aa9cd3096c3cc4e67813e18a2724c2590ff537f66e9823a99a30e3464a4cab9272095c658474b8e5210643a58acd87b634c23aac72504b233423a5c93904c61d52190c3211955179e3a58e1c88231104208445f812e37f205bc385016d0cde089804c863b118c232804c829b147422a843708be05342f3431b812e2a320afc337159a0c7418d815f003138be08080a89c130e9c0264e03837a2b4a235c4d7074e11aa063c0c701cd37ae0908b729bcf04341a54dd18b0e18126ddcdd70c091a1634282209b5b0f846b64b7387122dca5d6c3cd098e2eb2119c2331c21366e20d8bec96f31294254820908be2de47004d6f856e376a1b4c51d03ee110470140b780762ff407382b7016d07a61ed8dea83b7112401d81b6829f05e40f4414d83b6053c1b4814c8bcf2fa42f38e0099d710dc22a851d09092fb66a18cea86d3128c6cd836917d9323e1938e09003130f61cb8c3c895b057431483e10959179e1f085e6903710dc40d4c7588c231d262fc43d09fd30461ed8461085e13d463a40c7818e03a2601c33d0d392fee03180a4959b2b341104be58112301c2558e1c97b710f4217437b86f62f925ebc37518212e9617582ae96a70d741664acd89560cda554c04101c12a6e0b28cb895230e2466048178076205a53ec51f1add293662f8330938f022470e84ab043d27165668a9090570b142538376903b11141c08c8e8f7f20743df882a808b0bbc0224561956e11e4554400985ae007414986111c5e0a9a002c561001200124bbc05900ae2aa21b4c36905f6366a2afc55f0b4a0a9a442c4bd110924365a98336906b) (ReplayFast.packedGroup 6 0x5400b804106b6108403780c709fa264c02380a30582087a210c28107e625cc4b4895108421e24219c491082a1e1a210ca63167e0b5c59a43f39aba0dc444d878887670c0459b8aed159e37ec5a043b18baa21546e18d4318c623f445b827112a50dc66d2861d0922196c6a1877a81c3271c1f08d1906b500be4db802f01c20d265fe83459bb20f840bbcc47130d038601789b705863762017c02f01c205dc5c984a50942308410e815d134505de070802f02ee26da19bc8db04ae2492137c8e9126e09bc4474177836e087410f815d01062f840bb84a309e213d461082af855e103c523804b13250abe0a58432853319943c484910f0e17d46e341b7895612a40bbc29d1bb105a60eb81f881c326dc0708dd881d712ac4c840e1805e26dc1f089c71ad60d6a017c0e1005e30842528a4b02c226dc6ec842b05fa0a041a88e1302ee13c427a81b70366036406b81f3066d038601789b70856370452581610856149c21e80ab836e037c5c4402f936e37644e384b501c2087410f816500de0a6c01780ab06b6133c276816901d507a614c8e4082d3108c6bd40eb85fa0adc140846f008e078416583b313860a0434688551b861e34443891b0ef500be25a8427136e3764070829b043e01bc10e8165138e134426d8339002e10ac148834506920b2c0b4845902f6054c020818908e20adc225828108ae03ac0f48aa106e2227c67489c500520bd415785bf0b76169c21083ff15b22bb40178ad486e30a045ae8dc714b907a6140867116762cd459f8a6315ee1a720b4c15308960b2c0b48aa10ce62d7436a866482d30a043388b1481c326dc6ec816901c205de16583aa81c305a465389b71bb2271c00b8339130a0d440bb804108a603841bc83711ab10386653838708962ef422c810502f6038410c828103d22a8437141e985022c543bb897316b6371a0bbc2fd089610ac0f48ca7070e0adc65d8177059601046d8817f131e0384528806f05020fcc1d8850b16222bec4a685e51349142e42a89731b86106c4ac43b18762142a1f9c6350c6e187c2f887890ee21e0c6608b5512a10ec664a897283d311bc02382cb177905a625289b71bb2271c00a82fd089607a41ad8b93085613c402084f702d211bc02382cb046304bc6f14169936e376402080ab03f6271c15b8281197636c40b4817f0596088c03781a304620ec434686cd1366175a1d8c3b11b8e1eb21d8c3b1012e1dc21d8c299076213142838c810c690ec643e88730ca621ea14ccc8304ea1b3c4524231850229143bb83b1150211e454941a38502068c3bb8a95167e2cec59a8b431806298a0f4c4a503f626dc6ec89c70532005400b8427056e112c1a58d4f01261adc0518047084601042a2806f04320fcc1a881e902f608c434686e10d922d7429d8698846307ec140823112e62c54371c4910e661e1a118cd5d04622a845ae853b112d08c627286250ad202c20f4c4a503f607a465d816904611b2636486d70ca61bca370c6af0dc61a5470786e084631e0c57c8973113e312c262823112d52be657c8afb9b8e1e24248865b1b36383257ccc9507161e243b884911b52217a528c28103461ddc3d9cb3f16762cd434e8a628f5f1ecc3d7496b8a0e14146a48dbd071633fc44644d189a2359a4afc2cb053925364af896b06022532488c8f504ae250a464c911119127064b3896a933b0eac1f383a516650f1e1e483c7171119de57d8b1515b62c445d38b0e8ce726744e0467190aa25cc5b0878c8cdf10ec5b245d78cee19bc33985d70ce11bc620a86f0936f30b452889b695ef2be458481a114c52a8642a8ca112e52946616821d0412088c1a98357066a0db452881f7088634743db82c30c0d2946293843d171100261f380088e3b366c38e46b7820237d2351c6b704ae1a8a4e1cb15074a2c4a4d9ca5115ed26c66e58c47133d1ab6356838b0d5d268e21b8dcf0859222e02381f88d670474359488792e233a4435888b110e317444040c1859603024cfc4a9130e372a4cec9c30832106c4dd4999979626621d2c3a512e1265e18e840c9327066c697498b81f62a824b2c4a5095604446f346d58daa18cc2fb85d512ca262a4c3c2c317dd25a64b489b4886b0f8421a49598bca268a4a8c95912a2194c4a6496992be25544d5891b136125963e183eb132e318c4b2489f913e21dc444865311190dbe6b0836e9137106c20c89611742264a23ec47d12c51f0e4ce8c6312d10e961d287b3082a344c73a47b39136267c1c48986874b1ebc20a83a48f5f226c4d947a5894a12ac1a543b18f861ecc3d286530f5d0b0625484a5095635ac1a58ca707620de41608d409beb2ebc6fa80a2977f21fc110432187b60c82191c4db07b6103a190c323064200620cac2eb032907a622981e88f8b390c211840c87032efc3e242e387020b8a6d8c18319752c866d883fd07fe2c826d8cadf07f62ba2600c31d02ee3004163804c9a5f39442174d1597c210ba674cb131516089c57249b797a2088a096c047025925ee19e8b2092e325c44bd499189520a724c5c25b11f125ee4bd89b7072626424b8c97113162642659cb67043d31ee63d8b7a923710541e685f8920b133c12584f08bf717ec273485389b230f2425c4d912091f1e12f87c68e231c4473d47979096214c5f6884888ff095c3e341238602394c71f8cc108fe)) (q (ReplayFast.packedGroup 6 0x105c3178b5d1bda2cfc22583b916ee122442f81e5051d06961258d6308a60f6c0a58d1908160f5c6278c0706b5005e54d8016807b095c47740178012092c00b803d018e05845f28164807b005c01e81a502c22f9439481c90432095c3634219916609743a041c9833a072420c844d178a3374141862301fa2154344853719ee09746a98263038219143238e0683931eec39d4017807a002412581c9002e244410c897308b2336c31985f70436095c2fb88ef119e0f3420a826307d21cac64388c08437245c49e88b1079a105412e83e90e7e321c483401783920024125803d1aba005c339898d09ce187410d825711a223c460a82631186321c396421b8bee22cc49f891904ba0f343a083e9190e242200bc03d1aba0724004824b0422005c0ab821b0446105c72f422389ce187472f85f704ae0f340b088cd07d222fc394818d102d086e3ac886b115e245449d84e718d209d410183cd0c36112c2c8857b0dea0e1c187882b1255055e6b488f2802f35740ce801708322f142268623050617f429b885519ee2d841e68c6703822f24011840500b20a2409a8156802f005c20d8caa802f1e346ae84e70c362d6400b88eb04c6095c4658727182a321c45e4017927222b400b825d190e38ca0e4c0090496031c0d2c03d034a1e8200bc017182a240a0d2c1c91aba139c30e86230c3617dc2fe853716b21e242488787034a0faa0e4c1c90836105c3de87588393313420c87b90eb106961e68cdd089a100c6a98cdb01fa33dc202802903920694144863d1c0d086647d8257129500f601e818b001105de110820b041205dc00c41a3807e39320b2c16504ae097439f40df81be1ca201ec03d044212941ed8e370011059639582631161044e1ed84db1c6d00f6004824b096a086c10b803d0112068c21e816506420a046e68e1306b60dfc1e38b89078608640c08e4d01ae044c6004219807a002412584b5042e086c0d18165087a0c84044835b06fe2e241e183c71c260a04206846508c6013408980d7031a39320d1c2190012092c01e808900de0f6c0c28041064638dc2068e1306b6128c25b844b053a068c14c865b04621ec41118381056e179214ccb5d05310a761cc8996853313a430e85d512ea196a111c7710ef61a8c118876705a5086601e80830012092c25a83850c16149c14e8dcd02e60a041ef8e130cde0f241e1899701ae044a01ec009042e086c1ed824b096a061401e8353066a149c20684ff0f8a10940a887b6807b00240c6821b007a00fc10c403d896a00241ed862b09b606140c6824b007a06dc1ad840d06fa10ac2c2403d807a19bc1ad421f9bae038a10cce4d06d906de21e8d3e82cb0f6c0b9870c81c3245c12b88ce81bf30ac38e8724818f08c43cf400f801e09d413988a0801f2124138885c801326dc007837f096a395c0078359136e031c10f800901c2376404184e1011208740b2806f02a6308425a829b095a0d2406f83f30531037e06f8972818f26dc007837f036e031c104820b191e26dc0b089b10432003c02083c517fd06de0078359130a26dc6ec8223059606da111c9b7001e00242548dd9053a1b64111806f0416038414082d9058225cc3518459162a0c74339844d12210c764b9828108b22c543398d9d0a0e18cc31a85d50b3e1f0c20a88ef127a22546818980858310f40ce80a705020dfc160844b085a34541638b51032e063c0268129035603940858a5d01bf357455080de85830b045508b5d0ce50b6603783f312e60a0422c843316290b066ae8da501be2d7430e861b066e17542cd8c2910f2234448c8d030d95031e10c81610416031c4d88040853b10ec1618e0a801326dc0048dd88463096c13088b080130f744db8009043e0224610821d05b205740078231076e05fc0c4840f081a128c25b84650336261c18e839900de068c14086768523215c3c441a392e6215414880df89ca0ec430e4009936e3764004822302fe32ea004c9b7001e102465d80e10416086411881831972029c1fb837f096a037c075842b084613fc69f83c30082068c140829d1622002423c878880132c1452c8ac500122c1a14ec97310aa0a4620d87888463148c48240e1869e003a06fc9b1005f0b0c5fe4017922a245c67d8912801f26dc6ec802f136e003c00ac015002e328c21b83e1085a345416580df184205840fb8197081205ec0c740df8082066c6ee8047159a08c2055cdb918b5003e0178ca3005e00541f0800f085a10f421a80170336011c27e89b7008208c4192829c801f26dc01783e1015633bc165835107562a6c4e380150502032405380df18420584525843d03f601bc68a8b51031e06ac0708291074a2cf45a28ad115de11cc4ce800e81c321546e1878d03d20f3418684c718d630a206fc3ab0502032402080df00de038414883a516722cf45998b4514c20fec23982d712ad0a461d58b4716762cfc59a8a6316862a5401482f70056014c31887af12e203ec29f844f0b1d038642a8dc30f1a0f3407084150f1103862fc877a81bf29d406340ab936e2a6c01780e1138e149c16582b705220a04160819d02c2292c21e80ab00de0d6c5c48b510672037c210897312d225441d98459928e095c47c44219aba1084339889b0b6a259c3298b21133510861408da50c3a0ec43d942c1936e2a6c01780e1138e0b1c16582b707c2) (q (ReplayFast.packedGroup 6 0xdec116415f8392005c529800f02c212d40af823f042e020c6d68be11b9a345c0cc854704ab06040db423f82be07240c6801702c2088425484ab14a6003c26b84b5087a38ec0db819718a208c402683a912ca0d2c0ef8dba82bf005c529800f096a10f40e48e3b09c6057c1ad4231858e119c216415f82be005a116c09501bd07d6274861b0bb61c4432c872114b607d439b811b16f61cd20fac2571cc5077e27b857e827f044c12b813e839306340be419185520974089417d802e10f44b7409599aa005e54d8095002e07240ef817d0322057410384b509be207c11f83e11ccd06460c881df09c610dc1ad85251af505f604a84b503be0724103815d03ea05f440f83e1094e05d400b8dd909be081c6598c0f050a0d2a0bec19103be05f4271843719920d6a10cc32712bd08465f0881e83eb33ac0c841df9c3607260c881df001e115471c81f502ba003c25a81c883eb003c28e8455096a30740f58e0117d212841b3851083d710dc0fa8c4e83bf0644007801716f208720e4c4370a3a11540d2848b094237747004191802e0db404a8345032105b600784d508c20f6c20983db08c213540a58c11085e077c6aa415391261064448413f8eb2106c20c8938822732c44764095802e271c1b64087862e12d410b80870129005e00b85e706d902565f08d16802f0914007801702da0254089813e829b147422a84d70746053209fc4370a3a12d41b68c7d034a129425b84d7044201bc0a987c1027e13a430e85d504b60cbc451415389d218742ea825704c21e0c0a9866b1bd61e020d2c51d08aa05360a6851082270914007801708220db204ac095002f09140078017096a1e24248865b030e366c3bd4017848a0db40c882910f0612443b8865b09d612fc30e861b0baa178c2ed81a504b6095c101866d16ee217c5bd80170f260f340898786834b09143b881a50d362ddc42f8c6316f601bc45281130f0e26c46c48b60834b0e1421d826116ee0b843c082b718c62d3c4d8806f0efe044c1108abf0f0d064614884910cb62fb43bd4187887632620b6c1871035054e3d48c630f4504fe3b9879518ca1e42059c50d1945003e54d800e802f0c3c645400f802e003c52b8017012b0db41bf84b51cad003e004824b002e054c0b081f71b82065c04a897310aa088c059861d0c4a17c4007828b04ae098c1de8689102e04fc4618be50912370c2298aa11a8504fe1398c17071a04fc427400f8012005c125815302c207dc726809512e62154059861d0b5a00cc00788b304ba1a2440b89090392319c16d8d6f0f19003e00480170496054c0b081f71b8202544b981970422003c13a871102da32540bbc44b091105b6111838d10c604fe16481e8801f25cc111868d016618942f88177033a211c3238645027e09dc13c80c9102e14c4135800f0aa2047c0b641779c320e3c64a416d877e0ef41818ac0827f211c13c82770c8a191c4b984b910aa088c34680b30c4a17c40988689023635445ce83bf182e07a41c385031c0e229c556831f08a610ac1bb8aa11816003c60a8dc2816713a46ae821b11090256004824b01660254473825712690256059801702a607dc0b08e4d006637040c88197012a095c13188e311d21c8c5c688170c3a22e42d6813f18ce0b6c6b788e4827f0a7c2f388c6812b3934019892f126e22a443286510c9e1abc39b8af1102e247447f82c9124e080c25c862f16ba2e34116861d0c3602542d185ad0b360954115835f06c2072c54b813f05b60f341e7816d054614b2059c01702a605846e081970012092c05986a302ee095c131812110b223ec39584c50a120e341c588d90592237a0bbc6a310da252c458820304ba117c39f8923059224b46de853510da37b431985d5098a14240568c6317ca245a059c153002e07dc0b08e4d02ee37040cb8281034a095c13180b311861cb4478885b16aa18745f284891b7e114c6a1841711ed02ce12b819d0c5e2d7429e8b8d07220e2c31286270ad217c42d581eb0432048405983bf051e362c32582c90c91086635082c90d3d07ae13182570262196431d86390242399455541a582a6005c0fb81611c9a05dc01981a5127e2424459886f04ba2d543a0861d0b5a072463382db1ade25120e4c29f0bce24620d2c01702a637040cb862f0a7a069438888610592218a0d2c153002e07dc6e0819702c23934317853d034a2e3430d859b0c3a168c1c58391071e12e45ae8177032206741408471007e03240e48203045a09541158095039602ec2b8852f0b6207ac22883fd1611072645282c9114d069632c86ab05921ab20bbc19d050200ec09886590e222d5430d862516b217c40bb825704c6048431d872d0c722aac1de83bf1b222d720bbc2190c5e2d746f68387089620ac3a341538012092c00b836d02a607244b981771ac6114c0d2422384de214452441c98012092c0e480c68437114c1ed8d188393054c1b680170f422d7422581771ac606960a5840c82ef12443c384170bce0dc20a9c0090496031c0d2877710aa0db400b843702ee35743c684e916c218740a985d50bce370c7058b770586372c110806f18c6098442f4177802e358c6ed845307b6052c1748d19081612dc0f483d709d2313c30e8c0702ee17546c38dc2834b1244004801705020db40d28d5d09d2186c3138b590b561dc43c387a10f06) (ReplayFast.packedGroup 6 0x339c105412781960ce472d85b90b7a15b42bb8be304ae049a14dc0630012023c14d834d1bc10a6e57280630012023c1a680a706ae0d4c573814715c60ee4419429980120242148c009011d0a3e16b8d8d0c610a2e19c8e5a8513170c15d428588562ba2141c1ad1cb109fe4ef84fe8233046436f4277823a1aca137cc4119860ed2135cb2d12f62a3a12ec38d0c1234da12ac6950d220c0434b4197832e20ea125c0090349091e0048c2e848b138c0a3824c847f0d741d5423b803237246d3423182422e3a0d4c1a9090d08b60df8c8c84431054153421981d20394032808e823b1d3c08e811b1261046639c811b023224ca0a5c4531ac608640a5821d83ee122210cc4530819082e105881d1305085e0a2800902cd026618684c1071a34dc0ca8d9f0c6618d431b85d50b8e17c4614833f077a008404c82ad0abd08561c6830d07e1027e30e861b0bc62d6404f421180b22d7c2a5819d059e0102106c55d0b6e0cf417a868f1921082e40e89988413040c0828ccc840f36e466f846e83ff0be417b8b1c8323128c0c841f595be0bd457241eb828e0a0a0d2c1a519ca1fb20efc4af0a362d8a0edc3bb184633ca0e4c7fb02421a0a0dbc43708ae12120dacc29170635420d2c25704b220020d1cbfb1ba1061e0048187011d056e106815a8323129c2558dfc80d3161c034819081cf2f5c0428be101cd061e1078063030d065e4218415108106566098d3683230dd40c8415b82b61c620c8c31906dd061e0bc8d3282e3004c1068171047505ce01781f7036a2ff4215848882cb00240b2416d983e1ff20b2c02f02c3321c3ae415f853e0fb4198415d86f202fc647415387ce08520a8c151131629c20a8c0f501f22a2a091c0631af100c631285f10c4614dc30e85ad0062048a0a6cbcd194a038a09fc4551c71027e644809f149d000e28f800281bf11541cd40038e0a136400a851100060e743bc40c1828e054a059c51f1be5028e064867a809f03b4027409f889637e204ac80704b222d2046c30d03fd020e02585a080d3043c656403d80121d72017c0090e35005623484670099003e26585e116f50026004802f002a241428d800f0c52091a00ac015005e002410384b5048a05e46998c3b013e368200ac015011a003a00ac00f001200bc00a84b5007a085c4858165010637340b983de807b0024017800f007a01a40b082210952082c04a80a30f4a34641d383a908da013201ec34f005f0024017824b120a133c28d800f040e05e46998b9900c608ea017c03d005e0d6a046c00908c205b42048c20805f00bc4e38094807b00f4004800f00d2021e28f84611c4e31d453e819701bd00be00482451c46003a004c02f04960024046808714a60d12046ce71010f00bc6c0800e805f005401780c1001d00be04a8009096a061c0178068807b294c03440098166021c25a808d007a00241038e3d1c36020c0ae8210807b023425a803d02be053201ec087032a294c0b08c21149601bc6c080b3010e376410484a90db2005465c8219007a04fa060ca53018d02360598087002a12d4046800914a6081c71e8e1b010605745f08dd9018234ac06340c1818e134c694829b09ea0aba046c0b3010e12d4060851d086e31f40af8b79011a0872060c191002a2a6c6c080c104ae05420cac0151b02031a0c8c0b3010e271a0bec17f047102ce04380b3136d054647a88d9118223bc47c8cf9119d039e10c80188183251c49e8943120e248c67c89168167360404a408d834a07ac073403d807a1162043c087011a091400784b50166085c6d680c1042e05840418dcd17c2066412a81508167021c21e8161011a0914007824b002a12d4110820b02ca38ec051818d02c20884255800f09ae06dc0cb80b2827f24f44368943120e245c458892d053e0f3426482031c3d0236046824b027e179c1ad415f83ee206a09fc08d010e091400784b5087a38ea046c08d02c206340d140e78942380201ec03d04ae23d4460891b119d037e1cf827e814736ec5dd81df0145031608185148183092c04ac01502c9023600a824b0189021e1258069802a031a01dc42f08620f84166401795d6145200ac01714a6003c711801702c201a410e8209095212945258015087a12d401d808718ee267c5e882c303560b8a043c0df00d30054034803b896a005c529843d001e3264017c1610076205c0ed81f30332021c0178dcc810f0e140738c9e80d3005c529800f002a02340b08087031a005c0b0868514a6003c26b8015036e065c04a806916ce02ce669834a810f021c5df408d896a005c529843d001e005464c84e306b6005c529800f002a058454c887f17c202cc0c0870d011902ce00b801514a6003c0b081b70332023204ac22118a212a41618d6a811b112454c887f17c200640598332802b005c529843d001e058425a815f011a391c71d809508aa005204ac01714a6003c21e816102be08742548e470462292c25284ab012a030419c80eb01be29dc1d48965069630146eb8baf085604fc5518ab7164e2c7c58a8af500ae065206fc01714a605840c78b51036d030600b8a53001e12d421e808d1c76138c0b0815f0db20d6a046c01702fa07dc04a808d069a037a046c1c9002e294c0b0815f149601bc10e820b041212a42528095096a31dc04680c103221be40fa41c9896a005c529843d001e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c573802905260bac00880b901160ac459082fd0d4a010c56d855d00722b5c23c81c103da06742468a9d01ee049a01cc001007237c453d8c9115c9010e149801d14d200842d785c919520a9c55e841503121e2c02c8ad68023006c52a8adf05d62b74149802915ce007453482cf007e326c0648a9d005a017c008804301f203d457280bd14f500de00e8a6915ba00840008e5b01720b3c01f8c9b0082032454e8cd500be1b4414f808080570ce456e85b71cb62b7a00dcadd003a29a400d833915be2b8c006805305ae396c17580c9019e16ec54e85cd188630fa00dc01d14d2006c54e80cf0019006e00d8a7b16d22b9400e8a6900ba2b740008ae315be0bac648833d0aca17045db401b80d63312006cae315ba18c42a1855b0b76000400e8a6900360034195808b00fe2b7c31885430b6616ec29f82d7005600a401b82931cb618441538529098e055420a82011771022e00e8a6900ba017c53d8a9d0b0e0a2c56f400d8c62150c2ad80530036043c0068080806f0bac16b8036810b1484637406186720cf42c38a7a803b00741a98299003a0edc064808b14aa036406b8aa7153a00b40768add15c6021456f8a7b00520a4c17580610175022e56e808b00a62b8a045c0c9003a0edc5718adf05d60a3a042c353009f018c148401d95c6013c000801d154e015c56e8adf15ce00241498091011e022c0648063153a29ec0428ae501360ce41ad84e316e202945b58adb1b6e1a3204dc09b1cb502ee02b800109060a3c2bc8a550ba20044182408580ae0ee41068573090500765718add009e2b7c573800905260bac04880c901b2295400e82d70c6200dc05c85430c2216cc110406998e23062028c6bd0d82105c35f404f95c60004504833515ba0d5c04282cf15be2b9c02880b90c222c8404e804f0902063a027cae315ba0d3404282cf066a2b9c56f80b90c222c84000835700a2027430382fd0882396c6bd851d00d2013a05cc2930b7216ec2d285cd19522af40c48ad700b211e43c5409d81121d243744051888a014466a82e48113105c3784085810a2b745718001069a1aec16b8a55007e022434086aa810b2b8c0008357010a1b0425e84e90c3a166400083570d822b740378ae70012051c33f84390d22054c35e408595ba0ce456f829305d600a41ab800105ae29545f5803f00822a9c06b8085153a00b4076801103362b9c2238061031229ec55e8e1307ce051c3744069800201a453d833d15ca2b1c56d82390d19013e00083ab0d9a2b92000cae3009e00040b2803e809f00040278aa701b229a406a8a9d00be03740648adf05d6282405c8a7b15ba2b9c04e83b7078a0f2457284ff067a396c1ca85bb06c2173457081f105be30d456b409d95be00a4000804f154e036453480b914f62b7414980d5153a03d401682eb00be00440108ae701ba03240978db502062b9456d833d1cb616e42de856d0b4a14ac0a48c4501762f4c65482a707a2081404e835f028608a424b40b9809e2a9c080800101aa2a7406e8adf05d600a45048bf9069e0f141e48add15ce02a457284ff0526051c07c80a5024e06bc24081688003000456e403983ae0bf42c4403780a61c3c01b400195ce000452a8189157a0b5c01c85b319520a4c56f403985ae007402985430c6209a401c400195ce002452a82d700a6013c5538ad7031e11e40008a9d01fe02e418385cb0a822f5431840b985d62b7a000c47905ae014c0278aa70172282c301830b060e2b8457483b705ce0bb43528ae515b6263c09681dd0192000456940b985ae007402985cd0b9616cc2a0863100720324067819d034229a45698091042e0ca41f282aa809f041c53d80ad14d22b7c56e8ae305260bac004805715ce022c54e8061026e295406682d7051e18c4087804f01720ee42a485e515ae17445054137820e29ec0568a6915ba2b8c56f82930012015c0458a9d00c200b417580ef004a004409380b9820e29ec0568a6915ba2b8c56f82930012015c0458a9d00c200b457382eb01de00940f28189157a008c65485af0b6616dc2b5858f0a5217346a38e5b0c2204e409d8137060a131c19d811b0c2602e412881ce80232b9c1678041033a066c0c48c5500222af4569829f054204dc0ac419b95ce2b5c0c78479042206b470140118312315455e8ad300460f9c09b8010824f00b45738ad7031e11e410881c1037a2b6c1418ad281170194045808f0192035c1948a55021f0b5c152410795ce043c57180570b0e0ce408385df15be2b7457281f51cb60ee42dd85cd03e217cc1828ad708e60b445748e4f15c1043e54e829b14d2032c02f8add15c62b9c56f8057052602f4572812700d902f656f802905d6043c37b8147014a2dac6618adb176a2b4a052cadf15d22c8461c84731a3d01b60528adf00522b8c175805715ce01b40098add153a29a402f80cb01da00b408a8a0915ca0ee41478a55017a2b6c7088237046a066c56b8479042206f40e18ad308522ba20cdcae700122b745348189157a0f9c0cd803f193a0fd43a1419b9c3a038c27b837f09e20d6a05ec02d075e2ed456b8ad303a206ac0cd40a595ba2a74534805f019603b4016811514122f3c5728ae315ce2b7c0fa8057077200a41478a55024e0294053810d03222b6c1d78bb515ae2b4c0c481ab0da6315455e83d9111602f41c283e71096) (ReplayFast.packedGroup 6 0x336004825704be05943ee8bed19c50296052834d019a2fb409640cd814a0d3407c80cd0436040207ccc67053e04b2066c34d0256029407c8133053e097c0664133848e04cc12f80090fa504ce3268d5d04be033400fca4d171a383c30e861b0bee17542cd815f065a007c24a831306222dbc70b82b3026a14b2095c34d014a03e4095891917da105c20d894504362522095c12b025b0024671412b814a0a7c633812b1262086c6cd893282570a7c63384b917da106c5c6861d0c362e7c2fb85d516b2166c0af832d0426125407b812b10d2086c435412b82560e3c5c3412b84ea141c11581cb0b520aca052c165014a049e450825900121fc2052c0a501f2059409382571185049e0b2877b02ca049c12b884882530f8c0ae4127971a186c5ac802f02ca09cc7078b7f1bda112c1c383e304ae057445b4101883601c207cc16501f204041a68e2500120494093825902ca040409488a317da105c20d8940825300240b2810104be049e41f8bed19c104960b28009020f041c3f882570fb9043e12f885c820f059412c825f1141040628e84551c5a0e8c72a860f188200ea07cc0f502ca0024712843d0ec21dac20b8bed069a1d8a07bc0090fb503d60048c7281bb11ec28c83ba81af276c4e9847713c10356226821481a72abc55b83e7154903166858d0c8183062c0be409995fe2c3c1468ab08103275427f40518cae014438a807b0df501e61c68cf3089a076c31983010bee37fc04c407180123982016c071001200b46828911082a1162038c071013a0024016807b018a01bc1a6807901021d5c20c897c810301e4004802d010210646a6408180f20d4c4d48b7317ae265203cc009005a106c736407580f2106c03a889880f301e4060809712f901e620b8419018201d604b875680e30274004802d00f6031403c807100ea01bc056835301020aa408a8147069a1be404e8bd701a6105c20c80c113521d5c4ca84e9184a2dea069c14701a60e0c32680d5150a24345438a89026600a414982eb0c2d0356004824481a70e0c10f40c5938238a4715409d813a1bb4372841b122102ce28f839f018a02ca026c45d009a144c0ea848a81a3082409740cf84be3432066c0091029032e004821881872f6411940bd8012093205dc5d90b1902e607a8b30816f117c24a8d9880c3018465c40398baa178c01c40a584ae027e00487e504be22a204dc52103ee10fa00ac44d08323122008cdef002a136404d8011005d026e00a846710a5022e33a876d00f61e9a00ac08b072e147c28b8cb50946385407f80148117040c6048c3d0946128470a8c3717b600f2044c6a90dfd02061ab824a80ff31ec6be406d801232da035c6a704be19fa030c43703520f5202fcb210b2d005e708801680bb18cc1fc863480a700243e7405180ee01d43e64043870e057201fc30f013d00e618780b6806f12ec2fd8404805b38c40cb401b8036243a015c27103d5006e0048810802304a41cb8c3d03c632d2006cd93162900160eb81d2800300ac064800d14aa0044553801b000a2b840008adf1c0a16e42ac8ae3069e00dc573401b80222a9c5fc801a80570044553812b0035000619c8011154e006c0808005141202a42c38191153a2fe41ac837300222a9c0028ae100020f145728ae706c2051c36b401b95be00445538a7b00360cf4572801d820a165200dc01b000a2b8456f8e05000a2b8414b82f1051216e200dcae3000a2b841688adc80232b7c56e800515c20a5c0088ae30772015c17982d1060a173400d85bb1749006e19c8011070e0074030833d007100465728adf000a2b8400e8a690036004419c83471c0a017453d401b803a29a456e8021000a2b8456f829705e200041db835915c6015c16883050b9a16ec2d98ae70c220a9c1fb83e501122fcc028401195ba00145708ae305a2015c56f8ae700222a74085801b0f1617342e585bb0b86184415c8b2106ba35ca00dc47908e62b5c17f8ae8802300145708ae305a20074534802105e2000400d8011157a0f9c0c9401b819603b402f80210b9a173c2ad857700fe097c5d44011800a2b84505818915ad001600e8a6900222a9c0028a5501a20032002cadf00222a9c5718057003a29a456e8021000200a41758005153a00b402f80ed0196006c2c785510aae15bc120401b8056010c0dd804d0222006c56d40058056010c01f8ae305d60044553805705be0b740008a09021601340dd84ff0786071419c834714f603bc002402b807e2b8c56e82eb00222a9c02b82cf003a29a40008ae5005603cc1dc8125060a032c2e68a9d0b76018472d4043807e2b8c1758011154e015c167801d14d2000417d82bf15ca00ac07983b9024a0c1406480cb0b922a7410680c314f500fe0088aa700022b8c02b804305f62b9401580f307720494064803e80872b8c0088aa715ba0074534804300a60ce41a38adf14f60bac5db805d8ac63752029cadf00862824020805307860f0462f40538082067401f80c915c60bac014804300222a9c02b801d14d2071454e80e3005a017c0768379075a044456d8bb515a610ac62a8ae915ae073423b81ee808700445538ae300ae0074534800115ca03cc1dc80d300572b7c2b9802b00022b742ba85bb15ca0044553801d1cb60184106803980da29ea008c01115c5006e0e68285038d004600d8a5515ba)) (q (ReplayFast.packedGroup 6 0x26544d4803f001d021e24d84b3000600d427c8ddf1a5e021c2158a43178e06045134087896212cc001803500c212ec24d84f9067207945238a3b085a0b9c2258a3d146e0a5c04384e50b72187431185c30baa14dc15e8295192e11f2043ce05146d018620b803b831a289a01ac03509e606da01ac18303ee12c425a818d006a00ec696804d869e007a01dc183031a12bc4888001144e0ffc51040358932127c050403180ee06d2001c003005d003e00f897909d1000e01e8cd50006003c00f8017801239aa007c00f007a0da40308009002d003e007800902c1003e0048107025a00240018031018a051c0078bed1cd6049c31285f10c4614dc0a380091cc20c046608e3f1ca603741c38115089609ec13e83d50a22313c0a281ad09ee05740724031801232e400bce6b0023051c6718bed020d000e001802f007a004400780170a3e0dfc62f84e3017a289a00bc51f06fe317c0438bdd09c60d3c05e809d002e01d44f34011801e00d428f801101be115421b80310a2200ec1cf826e806310ec1be851f01660132007c00f0a3e126401e802f06fe317a007c12d09b2003c00f84d509ae12dc004808d018e11c427486230c4a14dc2f88439006238c468688210ff62024729857d198238fc22581e7070e0e24383813b02521da2018c009001e136400f84391a7a003c26c801f0872096426b88d3001e136400f843904ce031c25b84e9011a038412c8471197a03a43cb861b0b3607f470b803081d31354089403184be00c2070c25f1201031e26c800f003e031c0048e6100c21f9a063c00f09b2007c12f80c719d624ea063c06104b222ba046c4d9001e10ec0e2801f0012135c25b808d09d218742f1843912da031c48f83630ea9031e26c800f003e0024494882c811b003c26c8009018e0024250808c818f007c69e408d9c420d92007c00f038a03a426684d90942031c43b8871011a06ec44a408d89ae133426c888309aa24441e68d1b0ba6023442c40c7801e03a4063851d099a126412f8267026e110c63e873e818f031c07484cd09aa244400481bd01c20c3412c8731032223ba070c4cd01c1031e0e580e8801f03a426684d51222136426b84b712ba003c063895b110607f4004813f18da0f344c08cd50f5504fe4a7829f1302335469c40c7801e133426b895d09b2031c43b888d111221c41c4813f065a17542f68cc119d6227209fc29f08722252063c13b099a1354488813f079a031c074800f00120e2469a85eb19d6097c1dd87310602241a09fc0e9099a06f468240c781d2003c26684d712ba135448884b70036255406383cd135613340748cd50f69031e0fe8c6d053e10e44d5400f894210ec1f780c7099a135c4ae80e909aa244426c813f136a22744c489bd134207f41e6800f00d9031e26680091a4603a406381cb89ae133466741c79772174c109832e818f133426c84d5122203a426b895d018e10ec07484a107de133468240c7818e099c0c88c870e2d06461e681fd0b1a2eb42ec8213185103a626680091032064473081bd01d234e20e2c4a109460b14287837681d3133426a891109ae002441380e9107506f625081bb9c4204da0c8c009099a34e428e84cd0012206426b882709b21f5c26a8911096e1284710883b079a331c3498d7504061fb2074ccf9101a321c67a40e581ca204c074408d898e0232015c14716b634341c587f700561f8a0a9c9210012208a01bc05905da054a00ac44d082a0f341128127006e337400a8b6103d6188c11685fd0a6e160c2018d5305d601640c8409b813600f20d7c4cb012e166c2ed8b8104da0d020d5c3891ae106a6414825f124906860b48580819b0334108419b819a14ca022c0cd008906660668bb2832f03346c54193819a31620c8c0cd18ad05f6066854a82d30334295415f819a15520acc0cd0a990556066858e82a703342a94149819a2e8a0a1c4dd02f20f4a085c83512910426084810b199904ee68480091a0d04e609c82f905da2d2a09ccb4905de2d3209bc4cd018d04ce59583ff163904ae06683ff05d6162a030c4550a3a0182093c14709d503d603d801a819b002465f864104ae18fa052c077196d010e0908c16803f007c02180cd02ca049c68788a304b200243f94043803e059401784e3008602f445089c704b21fc2021c01f014a356c01784e3008602f44e380c48087033400f80a5005e03d407b803d0c4a17c430d85db0b362d641c184e3087a2fd405e85e9138e1f2465b8e5d012e2dec5f38c2f0fee093c28e8a7f1cc206640218cc081eb00bc1c180cd014a007c2718259108e02f403685e9012e2a3412c84170836307c0a588ae819b029400f8095914a096400487f4803f007c052802f09c6025412b80bd138e097c3f0409584ae007c01784e3012a02f44e387c6812b027c04a802f003e029407a84e3019a04ac20d80bd138e097c3f5814b0fd104ae1c184e3017a01b42f4831a819b2d5c30d8b591a9618942f885db005e105c036812116f638fc52d806f17ae1e04470873d11b902560b282570012097c3ee401f814a0594066801f0256002404a412b96ae186c5ac825702ca03d4706843d082e0f942718849013e22ec45e8d4b08b6230a00fc41b082e007c687812c803f231412b829f025610f4426864911aa235c25f801f0012116c617412b84be14e407cc0090ec9) (q (ReplayFast.packedGroup 6 0x1ce18a81aa80bb01745914071951202b4559405d964a0d8454f404f871a09cc05b404d86f204ea025c35901a1010e263805c80570d44002402786ae001600480050349007e002841e802f02fc09d4005807a3354002401184be0252002c017000a013c0084005803e00bc01e80110706000c0ad81270c4a17c430d8b59028e0d34004806d06a63434002873d029607dc073802702761efc1d58c2f16ea3214585802b00862e6c0788044800b04940048d0d024e18942f886230a6e051c01e819d09c6149c038814f19820c04729857d004e0be46068004803f00bc01e8011024a01b41a981270c4a17c43118537028e0d34004819d04b2097c452809f0c8a0134730873d03ee30bc0bb8cd0802304940968bed002200bc01e801f00960402008c00902ca0042033cc29025900b603d812c805300b40364027804e00a4203864280c3097c354404f86a6007a026ccc11ca615f417c800583860012001c00318bd012e00181408083000c5b1403f8006374a01dc00300cd00de00181b0806b000c27f402d81461c7c03d86fc8043132c117401d80120312002ccc11c7e00140798148802b134c278400f861a02ec2e240079b2e346a002c059023e0efa001c003000a13cc27c8487000e00540c5800e802b000c69d84fb096213cc25784b309f2289c016804f0101003e0018015001e290a00ac0031a76001425884af096600b40c2804f007e035c4e789b913ad003e51b8a31140a06141298a0c800f00540018005096213cc25784f9090e34ec00783b7069e0f1401a809d000e00dc23a801d004227da01bc005096212bc4f28a1700ea0fec488401d800e00744f389eb13da06145d389e2803b12bc258809d005a01d400e891107f628b201ac003000a290c4f78a19147a28dc4fe802501de070c184805905d617440af400f802a12bc259835b067239140018d3b000a13e4279848709f612c425784b3096a003c0168007006a28bc4eb8a1513d227dc516847705d602440e1802501de033410c40078006001450d8a3f13e228a44ff8a3900b20bac0778185000e283a01ac005006a284c0c2818b009500d625784b1013a00b40e184750042015400e89eb07f6066c08b89ae804327ec4fc89f505d60a4c1fd818b009a107200ec02508ea070c27d84b3096a0154077819b1466276417780cd01960242007c003000a290c4f78a19147a28dc51889fd03860bbc01280591cb603bc0074015802a000c0028a2d146e285c51c89eb146a28cc09c84750386009407d805902fa0b5c06689c8802b127425784b306b613cc27d83cb002a000c69d849d093213cc28884af030a00fc4888153195e13a43128569016627bc19e8a40802b000c0028a2913ce28945118a27143e284c0e180fb00b2066a001c0610316001427984f9091e018400a800309f612c424d8499095e12cc25a8e37005a2864502801d0116021c21581a705c201044e5401d800a13cc27c848f002a12c425780610936126471b802d1432061450681bf146e28c41498021000619e451e82eb00b2281425984b50cce06cc643842b00e60b4451d4015802a12cc02784af003a0d6c046849c803b000c27c8015096a12bc259804f0122001400e80d9037234e200ec4f3011a124a00ac061030a000c27d849b093213cc25784f904fe38dc01d89108007018401a8061002a02d400e84b3000612d45208037145628dc061849d13de0cf40d440b580c200542258c9516ba02f401bc0fd031600140c28a19140a28340e08027026a28c451e8a37004601641768037052605645d5816902d6323402d89ef044a2f7a059c115000a12c424d849909e612bc27c848f1c6e00b405a809c803b007400ac4b30006112c27d84b5002a0e1c059806f017a2d6c34580e30bbe023205ec03500c102ce00a8061096612d4059808f00c60232059c4f309f213ec25a824504fd02360308499093e2dac1218618802b018400284fb09e612bc25984f9011a00541ad849d0316061402789cf13a2274c4e689dd13b6276413f805501e604aa00ac02f09f601bc07180c9011a12cc0018061000a12c424d849909e612bc27c835b091e0ce424e818b1c6e06140a68dd7005a28345158225148228644fe8a3d146e332c5028135051a164c176816f125e005449b40a18036197c686408d89f613cc1e54061800a12d45098a271cde01845114073826a009c25884af096612d41098805101232dc349880b00e6000c0d08199101e09e467d4087800a2864502819f1421018623c8e60809b0f9c4f9404b800a285450b8a0104a6281a01fc74519d900ee4ec83ff13a100160c68004806b051c30c4005895e289c00284b1093612642598183031200045018a2107fe103c4888153006a000c37286c50dde0f9c6f2403589f612c4257891102a6051c01785e913ce287c04b83e71121003e2e0815e800b003c10d80351116003c0fc849b0932012c0024035806a003c279803b007e0434088849c807f07cc53b846b050d00ee01d800f093606046b2403b83e6003c279803b006a28742578973143a12c402688548077334c68040359a42003e257800f096a0692007c00f007612c401a8147009a12d466c400f893612cc001803509f2377c6978061010e10640a38b510e8a12c401a84b3000612bc339814712ce126c27c8ddf09f611bc17e83a1069e) (ReplayFast.packedGroup 6 0x1940638189018205fc00f8b97010618b402f815302ae09ac2398088805f008c000802f031225dc00f402f81a6015c00f40238036003466f80d90306003400d8065005e008c1078bf7047900be00680c509ee019400d80c7040e02ac098802700020024688802f02a2355c08180c1003e20c4012804300b2011c0ff84770386065c0aa819d0b9218846a04047965e2c641f38aca80872c0c57e83e7158500be07f812e80470034032823a80372fe42c38015001a009c00480c509ee048c6d9401784be0254619812c802b003403280c7004e0004004809100fa005420a8a6d004e003403280c7001201f40008091002a1054098868b156e0024050800d044a04b432a80790cb9005609880090cc6008a009c3011709000621c8009123e0004013800d00ca031c0098009070e02ac04f8d85001a08940048017002a33f42268633157217540e4801b0d8601e4614401b8b8a04b2000c009000239a41c68d3c8003009c00480010dd626b449f88c9107a022c2e2401780361b6c05f809d1351005605b86e6800300340098b1d098e0194063800502662cac27b800107f62cb428281e108de081c0248ab50cc2068c545833b008607ec041823c802700240a98837134e24e44dd86e50462009c4b0400d802a00ac0538e2f1c261bdc01380c3005e02146758009001a004c05a8081002e198c08e8a648027003400a802b1c221bdc017808519d61e34589400d802a00ac0538013005e0214054804702f600040258e110dee030c675800d0266014400b8389044501460178ceb0186005437b802b1c2202a4053804b00260214023817b001a0004099805d1c5e384c013800900a219a4532405d871a088a025c02b002a02a40178085014e004c023817b1c2233ac0a981e9001900be00a8dd70012018c03a802b0152029c06180470092004c017860509ee012c02e817b08de017c0b640bb89860c341c68b7c817319843854015802a02e40b1803c817332e400a40318eca098c05c804d0e0500560158014804709dc53240158186009c0188015001201b401180bb012a04b40078bf11abe03da007cd0d126224bc1e6800e8177002406180cf0062008c02780e08047030c0138031002a002401180e7019e030c00a8031004e039c39780090a02097c3e987cd01aa02ea073c09510d621a443280d50259008e013803101860024011809510ca04b43e4821504ca112c10e8772804700c4061800904be34343e781210046309a06fc3cd00aa0254357812d061a35dc309829f1a4a110435340318062002403a80df01cb095c3f740df84be00c6018806b80560252018c03100ea1ae2018c03100ea21ba018c01500ea00244a28803127e0f34007801d804e04b200ac00900ea00c46e28031001201b4015801d00ea037c5c88121018601d404b8a7317ee2a0c12f8009002900c6036802700560074018806b01c300243a6406b8242309c6b680090462008a018c06d00d6009c015801d010a01d4004812d006202544358d5f017500c6013812d0056025410a80310012007c23980e10e26321c33e406b80ea00240618085003a00ac013801f01ca0c04035830101ce03a412f890881d3043c12f80951abe04b2073c807101e1f2c02787f081cb039405d8cb681cb3654072886b11020954118887481cb097c04a812d1abe1ad200ec0c300390386015831b012902961868c7f1715022623b8b0280a31a2c02882730112029409640df8012097c41440dd961a2bf41468aae813f027c60d40d9976208e206bc023002b29e44014005802a0012068c1af0009026e04d8004819b04240024085810a0012065c1df000903261048004818f2e4c00240c59a52001205cce350009028e693800481271d4c002408f86d6001203acb71000901c60ec800480d3146c002406589a6001202ec4cf0009016e266800480ab1484002404b89e2001201dc4ef000900de1aa80048067030c68640239b5e36aa00fc06d000a00240258ab301262a2403880ef14d600ac1ac835716e22c9c14c8b17011e34446bf8b1b01920a4c02d8065153e01d40198a5f00d2008c580805500ba05fc00083ff037e007c0cd83e51652059c01b81ad09da2bcc01d813d084e153a02ec005153e0a4c0648b2716e20d64564818f07ce007c1fb83fb165207842378c1b05fa017400b401f803e18042ff856d0b6e02e415a80a280470a4c593818903062b2400083e700460ffc0c985ff003d00ce002800900560d64025809300e229ac1ab82991a222c6c047806500ea00cc10c4075800a2c9c5b884f7009a0e14278823f099e2c9402e808100ea0fec5944093800a0d44002800900c629ac049804b1566161c54f80ed004e0d645b88b27017e2c5c58d8121023e04b404a807b10062f0c12e81cd0335018e002806306ae023a025c005018a012c0048d2b018604bc5fc810502062c9411c8179040e314c61740c5800a0d64002804b025e2fe4082810315122c94588835116360cf40f440c386b2001205ec249000901f603e80bc813b113404e40bf81ea343205ec009026204640488a64817720943ff8845009e1f5205bc96312fe24ec41c8231137d02d636e86ef071a054a059c389071620a2051c23f1649027e0238b94813b130c6188c28811b0c34261857a81172e0c5c540878222324a040c153072639ca03ac2fd16a5)))) (q (q (ReplayFast.packedGroup 5 0x4e013802d00d9002e0048cb7001601a401580c30012004c0678121003201fc12f80f900821c2200cc027024200340048aa91afa17b42ea8261003220bc065877480330034004806904be0b543ad80410df5004e01380c3001a002404a812d062a004c68688651a8a07f400bc0d10ba5004e00680091156009c1c4812d16f631e463085dd0dfe00e4007c75f04b603da005c027001a00ac061800900161a1c0078095025a1ffc4358cf11265003e0618009019e0024090800f00fe368a007c00d0f09002e0158009001632dc04a80c3001a002400780051a19003e0138315025a030c0068d450ba617542ed85ed001e2a4443281fd01a1003e00680c310ba2dec47f400b81860024067800b0056002465b800d001204840078d7d0bde171c5bd826104be33543ad400f8012097c66a87648017003401580c30012005c0058cb71a1a001409082570fc2009c1c48d7d0bde171c5bd87cd00261f2a002c0950f920014039400b804e00ac00b800d0186002412f8095025a006435788650016003a00cc027025a0e2400986a718f22172009c29f0025005e06180091a7a002400b8389123d005e01388c9001a002400b8cb70fa2208405287fa802f009c464800d04be02543588c7910cd002e01580c300b6002c23080a3010e01c200ac017002a1134225800d001221ac10e867c802b002400b8015089a112c3ff8055086e121200bc44b089a00243ae821d0fd5005612f8017080200541e681fd0982006c28182270032184c2ee834300d5006e12f801707fa005400d859d0c6607f400f812d00d60f340fe84c1061a02340e3401f869a02545c08bc1006e1aba00dc25f002a0f340fe84c10035005e12f8015079a07f426080170456167400dc6130033009c096830d00d5005e00a8265079a07f422684c10a02112c085801d0056025418686130b3a008410e866c802b0994226844b04be005449d821d0f31005604d8cd50f39000601d8000800b00143f8400d817a000603a8000800b0c043ff40018186000400a800d0056009c00284f7030e05e46988dd11bed00560008085001a00240a1802b004e04c403e8091003e005400c86550cd2335c0308a6d08e6005a00cc5610312034a00ac009012204c405c40018056008c00d8001009220c406980ef004a003406284f70046006c0138065001200640c18df7047200fc3068d7900290066025800d0092063c0ba80010086007c01180d3005e031427a806502e2006c063823d1bd2083c02280471ca2006421580ea808b070c022809901ba0a340cd8b148097003402480010086007c03280c70012020c316804708ee3982024c01b001a) (ReplayFast.packedGroup 4 0x2c061800d001d005e5e180ad184d003e68687d90f920484613802b0f9d001600680d68007005c0058009001a003c14080d7003e00840028001000601340158d0d016608fc5374005802e003c00f80090016003414080d70042008c00d8d0d000200ac001804d000a02cc11f81211575006e21e801a8047005c004800b001a0a0406b801f0042321c0074021804e3434048813114ce048408d86fe803f003c00480930e35006e06d800100690066004800d0f92025c04a400f801200ac00b800f001a19f400b87650032005c02780328033002c3b7401784be005c00687f8802f009c12f812d00560254009c09716da159c058400b805601b4005801304be009c0fe8095025a171418680168027003412f87f88017009c005806d00d200ac061800d0012343400987d50f921f3c3e68121185217542f682611c7e1d6c3e580410ea1004e0138009001601b40158013012a04b4614830d0ba61e3c0684013801200ac061879b004e34340908097015e159c2ea80668017009c00c801300da030c00480bf00de002c015801b0e0201dc37f82570051006e01380690012013400d8095025a03dc186820301a2174c01e804117ba1fc468d87fa8037009c006800900d2016c12b87df0fc202941c3861501920334071401980260024006847f0f91)) (q (ReplayFast.packedGroup 3 0x363c013812d00060154006800b198e19f2005c00504ca000c002800b002a0a7c007401599d6003412f886e801f000c002801504be00ac0068773012a295c0ca8864801700340874005800a000c675802b018603940028cb71a1a04840068d830016014c1398509071600c2005c027000a32dc686800d009e1f3410a8261089608743ad40058066009c21c87fb196e04b4002829f0fe2000c0478ceb0056112c4018215012900160018cb719d6200c0158027025a025400c80ba800701b40048027000a00b40014005801e002c002400f8056003c001800b0186343400b879b009e039200bc027025a200c00b8094801f) (q (ReplayFast.packedGroup 2 0x97c001800102e61d72000c003004e000401580951c92030c006812d00161d74221814b120624c40038944801b33ac001400b801e002c002800d004e000c01584c903fa33ac12f86b901be295c3be400d8056002c002801d001a0042007c027001610e4002802b0e960044096800d80f6004a005c00d0872) (ReplayFast.packedGroup 0 0x48439000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17937 : (runProg 6 (evenMask 217) (s17937,get4 s17937 0) p17937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h84 h93 h96 h100 h108 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u100 (R u84 (R u68 Z183 68) 84) 100)
  have u72 := (R u100 (R u84 (R u68 Z186 68) 84) 100)
  have u76 := (R u100 (R u84 (R u68 Z187 68) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17937 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5350 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1244 57),Z6358,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2632,Z3794⟩,⟨⟨Z462,Z5478,Z462,Z462⟩,⟨(R (R Z1601 u93 93) u96 96),Z7239,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2908,(R Z4790 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5602 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2044,(R (R Z7692 u28 28) u104 104),Z2044,Z2044⟩,Z3211,Z4942⟩,⟨⟨(R u84 Z1001 84),Z5805,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u126 Z2391 126),Z3500,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1339 u94 94),(R (R Z6542 u28 28) u99 99),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2691 u20 20) u36 36),Z3861⟩,⟨⟨Z538,(R (R Z5510 u93 93) u96 96),Z538,Z538⟩,⟨Z1730,(R Z7359 u28 28),Z1730,Z1730⟩,(R u121 Z2955 121),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨Z777,(R Z5620 u96 96),Z777,Z777⟩,⟨(R u121 Z2123 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3301 126),(R Z4970 u93 93)⟩,⟨⟨Z1079,Z5835,Z1079,Z1079⟩,Z2438,Z3579,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5410,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1392,(R Z6702 u116 116),Z1392,Z1392⟩,(R u126 Z2812 126),(R Z4263 u96 96)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5540 u93 93),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1902,(R Z7510 u116 116),Z1902,Z1902⟩,(R u57 Z3029 57),(R Z4857 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5644 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2212 u44 44),(R Z7790 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3373,(R Z4990 u96 96)⟩,⟨⟨(R u7 Z1137 7),Z5862,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 Z2481 108),Z3651,Z5310⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5434 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7006,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u117 Z2862 117),(R Z4745 u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z5565 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z7591 u28 28),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z3069,(R Z4887 u76 76)⟩,⟨⟨(R u84 Z901 84),Z5774,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2310,Z3425,Z5197⟩,⟨⟨(R u71 Z1174 71),Z6166,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u117 Z2550 117) 121),Z3722,(R Z5331 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5367,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1270 121),(R Z6410 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2660 u99 99) u116 116),Z3824⟩,⟨⟨Z485,Z5486,Z485,Z485⟩,⟨(R u30 Z1608 30),(R (R Z7252 u28 28) u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R (R Z2927 u104 104) u116 116),(R Z4797 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5607 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2055 u36 36),(R Z7703 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z3234 u61 61) u64 64),Z4947⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z5814,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,Z2402,Z3519,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5389,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1360,(R Z6566 u28 28),Z1360,Z1360⟩,(R u117 Z2758 117),Z3866⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5514 u93 93) u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1736 u36 36),(R Z7434 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2962 121),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨Z788,(R Z5626 u96 96),Z788,Z788⟩,⟨Z2136,(R (R Z7762 u28 28) u104 104),Z2136,Z2136⟩,Z3317,(R Z4976 u93 93)⟩,⟨⟨Z1103,Z5840,Z1103,Z1103⟩,Z2446,Z3613,Z5277⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5420 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1429 84),Z6906,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2818 126),(R Z4387 u93 93)⟩,⟨⟨Z652,(R Z5545 u93 93),Z652,Z652⟩,⟨(R u117 Z1911 117),(R (R Z7526 u28 28) u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3033 57),(R Z4866 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5651 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z2225 108),(R (R Z7824 u99 99) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3380,Z5019⟩,⟨⟨(R u7 Z1146 7),(R Z6074 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 Z2499 108),Z3689,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5438 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7097 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u117 Z2866 117),(R Z4750 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z5571 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u7 Z1981 7),(R Z7596 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4892 u76 76)⟩,⟨⟨Z917,Z5781,Z917,Z917⟩,Z2332,Z3437,Z5202⟩,⟨⟨(R Z1203 u20 20),(R Z6202 u98 98),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2581 u54 54) u58 58),Z3756,(R Z5335 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z6486 u116 116),Z1288,Z1288⟩,(R (R Z2664 u99 99) u116 116),Z3833⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z5494,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1659,(R Z7258 u99 99),Z1659,Z1659⟩,(R u57 Z2939 57),(R Z4802 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5611 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2091 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3258 u125 125),(R Z4952 u93 93)⟩,⟨⟨Z1023,Z5820,Z1023,Z1023⟩,Z2411,Z3546,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5397,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1367,(R (R Z6622 u98 98) u116 116),Z1367,Z1367⟩,(R (R u117 Z2769 117) u125 125),Z3881⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R Z5519 u93 93) u96 96),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R Z1788 u36 36),(R (R Z7446 u28 28) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5633 u96 96),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7769 u98 98) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3327,(R Z4981 u96 96)⟩,⟨⟨Z1121,Z5845,Z1121,Z1121⟩,Z2451,Z3633,Z5290⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5424 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1450 30),Z6950,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R Z2848 u53 53),(R Z4443 u96 96)⟩,⟨⟨Z663,(R Z5550 u93 93),Z663,Z663⟩,⟨Z1925,Z7536,Z1925,Z1925⟩,(R u121 Z3047 121),(R Z4870 u76 76)⟩,⟨⟨Z859,Z5730,Z859,Z859⟩,(R u108 (R u100 Z2276 100) 108),Z3386,Z5039⟩,⟨⟨(R u71 Z1158 71),Z6118,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2516 57),Z3696,Z5321⟩⟩,⟨⟨⟨Z443,Z5462,Z443,Z443⟩,⟨Z1557,(R Z7178 u28 28),Z1557,Z1557⟩,Z2878,(R Z4775 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5576 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),(R Z7641 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u116 116),(R Z4901 u76 76)⟩,⟨⟨(R u84 Z945 84),Z5793,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2346 u125 125),Z3447,(R Z5208 u93 93)⟩,⟨⟨(R Z1207 u20 20),Z6230,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2610 u98 98) u116 116),Z3762,(R Z5341 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z5380,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1322,(R Z6526 u116 116),Z1322,Z1322⟩,Z2671,Z3854⟩,⟨⟨Z514,Z5500,Z514,Z514⟩,⟨(R u65 Z1703 65),(R (R Z7267 u98 98) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2949 121),(R Z4812 u76 76)⟩,⟨⟨Z770,(R Z5616 u96 96),Z770,Z770⟩,⟨(R u121 Z2115 121),(R (R Z7747 u28 28) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3263 u125 125),Z4965⟩,⟨⟨(R u117 Z1056 117),Z5827,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2431,Z3564,(R Z5241 u96 96)⟩⟩,⟨⟨⟨Z270,Z5405,Z270,Z270⟩,⟨Z1388,(R Z6650 u99 99),Z1388,Z1388⟩,(R u126 (R u117 Z2803 117) 126),(R Z4065 u93 93)⟩,⟨⟨Z620,(R Z5535 u93 93),Z620,Z620⟩,⟨Z1893,(R Z7452 u28 28),Z1893,Z1893⟩,(R u57 Z3019 57),(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u1 Z819 1),(R Z5638 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2189,(R Z7779 u99 99),Z2189,Z2189⟩,Z3337,(R Z4985 u96 96)⟩,⟨⟨(R Z1128 u94 94),Z5854,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2463,Z3644,Z5300⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5429 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6983,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u117 Z2855 117),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z689,(R Z5557 u93 93),Z689,Z689⟩,⟨(R (R Z1948 u46 46) u54 54),Z7579,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3057 121),(R Z4882 u76 76)⟩,⟨⟨(R Z887 u20 20),Z5752,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 (R u100 Z2285 100) 108),Z3413,Z5048⟩,⟨⟨(R u71 Z1167 71),(R Z6142 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2542 121),Z3713,Z5326⟩⟩,⟨⟨⟨Z454,Z5472,Z454,Z454⟩,⟨Z1572,(R Z7205 u28 28),Z1572,Z1572⟩,Z2897,(R Z4784 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5584 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1997 7),(R Z7658 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126),Z4935⟩,⟨⟨(R u84 Z952 84),Z5797,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u126 Z2384 126),Z3475,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R (R Z1232 u72 72) u96 96),(R Z6322 u99 99),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,Z2616,Z3782,(R Z5345 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5351 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),(R Z6362 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2634,Z3799⟩,⟨⟨Z472,Z5479,Z472,Z472⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z7248 u28 28),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2913,(R Z4793 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5603 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2045,(R (R Z7695 u28 28) u116 116),Z2045,Z2045⟩,Z3231,Z4943⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z5806,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,(R u126 Z2393 126),Z3501,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1340 u94 94),(R (R Z6550 u28 28) u104 104),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u117 Z2748 117),Z3862⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5511 u93 93) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1731,(R (R Z7360 u28 28) u116 116),Z1731,Z1731⟩,(R u121 Z2956 121),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z779,(R Z5623 u96 96),Z779,Z779⟩,⟨(R u121 Z2125 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3302 126),(R Z4972 u93 93)⟩,⟨⟨Z1082,Z5836,Z1082,Z1082⟩,Z2439,Z3591,Z5268⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5415,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R Z6710 u116 116),Z1393,Z1393⟩,(R u126 Z2813 126),Z4293⟩,⟨⟨(R Z647 u69 69),(R Z5541 u93 93),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u117 Z1903 117),(R Z7512 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3030 57),(R Z4862 u76 76)⟩,⟨⟨Z833,(R Z5645 u96 96),Z833,Z833⟩,⟨Z2215,(R Z7794 u116 116),Z2215,Z2215⟩,Z3375,Z5015⟩,⟨⟨(R u7 Z1139 7),Z5867,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2486 108),Z3663,Z5311⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5435 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7007 u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u117 Z2863 117),(R Z4746 u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z5566 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1975 u98 98),(R (R Z7592 u28 28) u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3071,(R Z4888 u76 76)⟩,⟨⟨(R u84 Z903 84),Z5776,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z2316 u46 46) u61 61),Z3427,Z5198⟩,⟨⟨(R u71 Z1175 71),Z6182,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 (R u117 Z2551 117) 121),Z3735,(R Z5332 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5368,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1271 121),(R Z6422 u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2661 u116 116),Z3825⟩,⟨⟨(R (R Z487 u66 66) u76 76),Z5491,(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u30 Z1609 30),(R Z7254 u28 28),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R Z2928 u104 104),(R Z4798 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5608 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2056 u36 36),(R Z7730 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R Z3235 u61 61) u64 64),Z4949⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z5815,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,Z2404,Z3524,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5390,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6594 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u117 Z2761 117),Z3868⟩,⟨⟨(R Z545 u67 67),(R (R Z5515 u93 93) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1738 u36 36),Z7435,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2963 121),(R (R Z4829 u76 76) u96 96)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u96 96),(R Z5629 u96 96),(R (R (R Z805 u72 72) u76 76) u96 96),(R (R (R Z805 u72 72) u76 76) u96 96)⟩,⟨Z2145,(R (R Z7766 u28 28) u116 116),Z2145,Z2145⟩,Z3319,(R Z4977 u93 93)⟩,⟨⟨Z1105,Z5841,Z1105,Z1105⟩,Z2448,Z3619,Z5283⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5421 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1435 84),(R Z6909 u98 98),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2825,(R Z4391 u93 93)⟩,⟨⟨Z653,(R Z5546 u93 93),Z653,Z653⟩,⟨(R u117 Z1914 117),(R Z7530 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3034 57),(R Z4867 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5652 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2241 u99 99),(R (R Z7826 u99 99) u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3382,Z5020⟩,⟨⟨(R u7 Z1148 7),(R Z6094 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2504 u104 104),Z3690,Z5316⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5440 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1521 30),(R (R Z7132 u28 28) u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2868,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z705,(R Z5572 u93 93),Z705,Z705⟩,⟨(R u7 Z1984 7),(R Z7597 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4893 u76 76)⟩,⟨⟨(R Z938 u20 20),Z5786,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2336,Z3441,Z5203⟩,⟨⟨(R Z1204 u20 20),(R Z6206 u99 99),(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R Z2582 u54 54) u58 58),Z3758,(R Z5337 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1305 30),(R Z6494 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2665 u99 99),Z3835⟩,⟨⟨Z493,Z5496,Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z7260 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2945 57),(R Z4803 u76 76)⟩,⟨⟨Z754,(R Z5612 u96 96),Z754,Z754⟩,⟨(R u57 Z2093 57),(R Z7738 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3259 u125 125),(R Z4953 u96 96)⟩,⟨⟨Z1044,Z5823,Z1044,Z1044⟩,Z2413,Z3548,(R Z5238 u96 96)⟩⟩,⟨⟨⟨Z247,Z5401,Z247,Z247⟩,⟨Z1373,(R (R Z6634 u99 99) u104 104),Z1373,Z1373⟩,(R (R u117 Z2770 117) u125 125),Z3882⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z5520 u93 93) u96 96),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R Z1790 u36 36),(R (R Z7448 u28 28) u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨Z811,(R Z5635 u96 96),Z811,Z811⟩,⟨(R u108 Z2166 108),(R Z7773 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3328,(R Z4982 u96 96)⟩,⟨⟨(R Z1124 u94 94),Z5846,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2452,Z3635,Z5295⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5425 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R Z6957 u116 116),Z1461,Z1461⟩,(R u117 Z2852 117),(R Z4451 u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z5553 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1928,(R Z7568 u28 28),Z1928,Z1928⟩,(R u121 Z3048 121),(R Z4875 u76 76)⟩,⟨⟨Z864,Z5731,Z864,Z864⟩,(R u108 (R u100 Z2279 100) 108),Z3388,Z5041⟩,⟨⟨(R u71 Z1161 71),Z6126,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2535 121),Z3707,Z5322⟩⟩,⟨⟨⟨Z444,Z5464,Z444,Z444⟩,⟨Z1560,(R Z7192 u28 28),Z1560,Z1560⟩,Z2884,(R Z4777 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5578 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),(R (R Z7647 u28 28) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3200 126),(R Z4903 u76 76)⟩,⟨⟨(R u84 Z947 84),Z5794,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u126 Z2377 126),Z3469,(R Z5209 u96 96)⟩,⟨⟨(R u84 Z1209 84),Z6294,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2611 u98 98),Z3763,(R Z5342 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5381,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1328,Z6530,Z1328,Z1328⟩,Z2677,Z3858⟩,⟨⟨Z515,Z5502,Z515,Z515⟩,⟨(R u65 Z1704 65),(R Z7278 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2951 121),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z771,(R Z5617 u96 96),Z771,Z771⟩,⟨(R u121 Z2117 121),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3291 126),(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z5829,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2433,Z3572,(R Z5242 u96 96)⟩⟩,⟨⟨⟨Z293,Z5406,Z293,Z293⟩,⟨Z1389,(R Z6666 u116 116),Z1389,Z1389⟩,(R u126 (R u117 Z2806 117) 126),(R Z4067 u93 93)⟩,⟨⟨Z621,(R Z5536 u93 93),Z621,Z621⟩,⟨(R Z1894 u53 53),Z7458,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3020 57),(R Z4850 u76 76)⟩,⟨⟨(R u1 Z821 1),(R Z5640 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2204,(R (R Z7780 u99 99) u116 116),Z2204,Z2204⟩,Z3339,(R Z4986 u96 96)⟩,⟨⟨Z1129,Z5856,Z1129,Z1129⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3645,Z5301⟩⟩,⟨⟨⟨Z387,(R Z5430 u93 93),Z387,Z387⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6990 u116 116),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2856,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z691,(R Z5558 u93 93),Z691,Z691⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7588 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3058 121),(R Z4883 u76 76)⟩,⟨⟨(R u84 Z891 84),Z5759,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 (R Z2291 u76 76) 108),Z3415,Z5193⟩,⟨⟨(R u71 Z1169 71),(R Z6150 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u117 Z2544 117) 121),Z3716,(R (R Z5327 u93 93) u96 96)⟩⟩,⟨⟨⟨Z456,Z5473,Z456,Z456⟩,⟨Z1597,(R Z7217 u28 28),Z1597,Z1597⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5586 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2018 71),(R Z7688 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3205 126),Z4937⟩,⟨⟨(R Z969 u67 67),Z5799,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u126 Z2386 126),Z3486,(R Z5224 u93 93)⟩,⟨⟨Z1235,(R Z6330 u104 104),Z1235,Z1235⟩,Z2619,Z3784,(R Z5346 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5363,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1253 57),(R Z6394 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2635,Z3800⟩,⟨⟨Z473,Z5480,Z473,Z473⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z7249 u28 28) u98 98),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R (R Z2925 u104 104) u116 116),(R Z4794 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5605 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z2052 u36 36),(R Z7697 u98 98),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z3232 u61 61) u64 64),Z4945⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),Z5808,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,(R u126 Z2394 126),Z3505,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5387,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,(R Z6558 u28 28),Z1341,Z1341⟩,(R u117 Z2749 117),Z3863⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5512 u93 93) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1734 u36 36),(R Z7401 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2957 121),(R (R Z4825 u76 76) u93 93)⟩,⟨⟨Z780,(R Z5624 u96 96),Z780,Z780⟩,⟨(R u121 Z2126 121),(R (R Z7760 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3304 126),(R Z4973 u93 93)⟩,⟨⟨(R u30 Z1087 30),Z5837,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2440,Z3598,Z5274⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1422 84),Z6903,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2815 126),(R (R Z4369 u93 93) u96 96)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5542 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u117 Z1905 117),Z7513,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3031 57),(R Z4863 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5646 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z2221 108),Z7795,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3376,Z5016⟩,⟨⟨(R u7 Z1141 7),Z5868,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2487 108),Z3665,Z5312⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5436 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7072 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u117 Z2864 117),(R Z4748 u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z5567 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z7594 u28 28),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4889 u76 76)⟩,⟨⟨(R u84 Z905 84),Z5777,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2320 u46 46) u61 61),Z3430,Z5199⟩,⟨⟨Z1182,Z6190,Z1182,Z1182⟩,Z2560,Z3737,(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5371,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),(R Z6442 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2662 u99 99) u116 116),Z3829⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z5492,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1614,(R (R Z7255 u28 28) u116 116),Z1614,Z1614⟩,(R (R Z2929 u104 104) u116 116),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5609 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2086 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3242,Z4950⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z5817,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,Z2407,Z3538,(R Z5234 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5391,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z6602 u98 98) u99 99),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R u117 Z2766 117) u125 125),Z3875⟩,⟨⟨Z547,(R (R Z5516 u93 93) u96 96),Z547,Z547⟩,⟨Z1779,Z7443,Z1779,Z1779⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z5630 u96 96),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7767 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3325,(R Z4978 u93 93)⟩,⟨⟨Z1108,Z5842,Z1108,Z1108⟩,Z2449,Z3620,Z5284⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z5422 u93 93),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6911,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,Z2830,(R Z4403 u93 93)⟩,⟨⟨Z654,(R Z5548 u93 93),Z654,Z654⟩,⟨(R Z1919 u69 69),(R Z7532 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z3045 121),(R Z4868 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7831 u99 99),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3384,Z5036⟩,⟨⟨(R u7 Z1149 7),Z6110,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2509 57),Z3691,Z5317⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5441 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z7135 u28 28) u116 116),Z1553,Z1553⟩,Z2869,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z5574 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1986 7),(R Z7600 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u108 Z3103 108),(R Z4895 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5790,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2342 u125 125),Z3443,Z5206⟩,⟨⟨(R Z1205 u20 20),(R Z6214 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2585 u54 54) u58 58),Z3759,(R Z5338 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5377,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6502 u98 98),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2667,Z3840⟩,⟨⟨Z496,Z5497,Z496,Z496⟩,⟨(R u1 Z1666 1),(R Z7263 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R Z4806 u76 76)⟩,⟨⟨Z758,(R Z5614 u96 96),Z758,Z758⟩,⟨(R u57 Z2095 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3260 u125 125),Z4956⟩,⟨⟨(R Z1049 u53 53),Z5825,(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2423,Z3550,(R Z5239 u96 96)⟩⟩,⟨⟨⟨Z268,Z5402,Z268,Z268⟩,⟨Z1379,(R Z6642 u99 99),Z1379,Z1379⟩,(R (R u117 Z2771 117) u125 125),Z3883⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5533 u93 93),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1791,(R Z7450 u28 28),Z1791,Z1791⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5636 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z2175 108),(R (R Z7774 u98 98) u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3333,(R Z4983 u96 96)⟩,⟨⟨(R Z1126 u94 94),Z5850,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2453,Z3641,Z5296⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5426 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1473 u61 61),(R Z6961 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u117 Z2853 117),(R Z4735 u76 76)⟩,⟨⟨Z680,(R Z5554 u93 93),Z680,Z680⟩,⟨Z1931,Z7569,Z1931,Z1931⟩,(R u121 Z3055 121),(R Z4876 u76 76)⟩,⟨⟨Z873,Z5736,Z873,Z873⟩,(R u108 Z2280 108),Z3390,Z5042⟩,⟨⟨(R u71 Z1163 71),(R Z6130 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u117 Z2538 117) 121),Z3708,Z5324⟩⟩,⟨⟨⟨Z452,Z5470,Z452,Z452⟩,⟨Z1566,Z7203,Z1566,Z1566⟩,Z2885,(R Z4782 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5579 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1995 7),(R (R Z7650 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126),(R Z4923 u93 93)⟩,⟨⟨(R u84 Z948 84),Z5795,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u126 Z2380 126),Z3471,Z5212⟩,⟨⟨(R u84 Z1215 84),(R Z6310 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2612 u98 98) u116 116),Z3775,(R Z5343 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1336 u94 94),(R Z6534 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2689 u20 20) u36 36),Z3859⟩,⟨⟨Z519,Z5506,Z519,Z519⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z7322 u28 28),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,(R u121 Z2952 121),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z774,(R Z5618 u96 96),Z774,Z774⟩,⟨(R u121 Z2119 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3292 126),(R Z4968 u93 93)⟩,⟨⟨Z1076,Z5830,Z1076,Z1076⟩,Z2435,Z3574,(R Z5244 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5407,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1390,(R (R Z6682 u104 104) u116 116),Z1390,Z1390⟩,(R u126 (R u117 Z2807 117) 126),(R Z4203 u96 96)⟩,⟨⟨Z629,(R Z5537 u93 93),Z629,Z629⟩,⟨(R Z1897 u53 53),(R Z7491 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3021 57),(R Z4853 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5641 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2207,(R Z7788 u104 104),Z2207,Z2207⟩,Z3341,(R Z4988 u96 96)⟩,⟨⟨(R u7 Z1132 7),Z5860,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3647,Z5304⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5432 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6992 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2859,(R Z4742 u76 76)⟩,⟨⟨Z693,(R Z5563 u93 93),Z693,Z693⟩,⟨Z1959,(R (R Z7589 u28 28) u98 98),Z1959,Z1959⟩,(R u121 Z3059 121),(R Z4884 u76 76)⟩,⟨⟨(R u84 Z892 84),Z5766,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2295,Z3422,(R Z5194 u93 93)⟩,⟨⟨(R u71 Z1171 71),Z6158,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2547 121),Z3718,(R Z5329 u93 93)⟩⟩,⟨⟨⟨Z459,Z5474,Z459,Z459⟩,⟨Z1598,Z7227,Z1598,Z1598⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4786 u76 76) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5600 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2019 71),(R (R Z7689 u28 28) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3207 126),(R Z4938 u93 93)⟩,⟨⟨(R u84 Z997 84),Z5802,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u126 Z2388 126),Z3488,(R Z5225 u93 93)⟩,⟨⟨(R u57 Z1239 57),(R Z6342 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2620,Z3789,(R Z5347 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5364,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1265 121),Z6406,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2637,Z3823⟩,⟨⟨Z476,Z5485,Z476,Z476⟩,⟨(R Z1604 u96 96),(R (R Z7250 u28 28) u99 99),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2926 u116 116),(R Z4796 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5606 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2053 u36 36),(R Z7698 u99 99),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3233 u61 61) u64 64),Z4946⟩,⟨⟨(R u84 Z1007 84),Z5810,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2401,Z3506,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,(R (R Z6562 u28 28) u116 116),Z1358,Z1358⟩,(R u117 Z2757 117),Z3864⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5513 u93 93) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1735 u36 36),(R Z7413 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2961 121),(R (R Z4827 u76 76) u96 96)⟩,⟨⟨Z782,(R Z5625 u96 96),Z782,Z782⟩,⟨(R u121 Z2128 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3315 u96 96),(R Z4974 u93 93)⟩,⟨⟨Z1088,Z5838,Z1088,Z1088⟩,Z2444,Z3602,Z5275⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5418 u93 93) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1424,Z6905,Z1424,Z1424⟩,(R u126 Z2816 126),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5544 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u117 Z1909 117),(R Z7520 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3032 57),(R Z4865 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5650 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z2222 108),(R Z7796 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3378,Z5018⟩,⟨⟨(R u7 Z1143 7),Z5872,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 Z2493 108),Z3672,(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5437 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7073,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u117 Z2865 117),(R Z4749 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5570 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1977,(R (R Z7595 u28 28) u116 116),Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4891 u76 76)⟩,⟨⟨(R Z915 u66 66),Z5780,(R Z915 u66 66),(R Z915 u66 66)⟩,Z2323,Z3433,Z5201⟩,⟨⟨Z1197,(R Z6194 u28 28),Z1197,Z1197⟩,Z2576,Z3752,(R Z5334 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),Z6446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2663 u99 99) u116 116),Z3830⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5493,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7256 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2930 u104 104) u116 116),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5610 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2089 57),(R (R Z7734 u28 28) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3254,Z4951⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5818,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2409,Z3545,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5396,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z6610 u98 98) u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R u117 Z2767 117) u125 125),Z3880⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5518 u93 93) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1787 u36 36),(R (R Z7445 u28 28) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4831 u76 76) u96 96)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u96 96),(R Z5632 u96 96),(R (R (R Z809 u72 72) u76 76) u96 96),(R (R (R Z809 u72 72) u76 76) u96 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7768 u28 28) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3326,(R Z4980 u96 96)⟩,⟨⟨Z1118,Z5844,Z1118,Z1118⟩,Z2450,Z3632,Z5289⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5423 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1449 30),(R Z6912 u104 104),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2832,(R Z4441 u96 96)⟩,⟨⟨Z657,(R Z5549 u93 93),Z657,Z657⟩,⟨Z1924,(R Z7534 u104 104),Z1924,Z1924⟩,(R u121 Z3046 121),(R Z4869 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5723,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 (R u100 Z2273 100) 108),Z3385,Z5037⟩,⟨⟨Z1151,Z6114,Z1151,Z1151⟩,(R u57 Z2515 57),Z3692,Z5318⟩⟩,⟨⟨⟨Z440,(R Z5442 u96 96),Z440,Z440⟩,⟨Z1554,Z7142,Z1554,Z1554⟩,Z2876,(R Z4774 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5575 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1987 7),Z7602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u108 Z3116 108),(R Z4897 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5791,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2344 u125 125),Z3446,Z5207⟩,⟨⟨Z1206,(R Z6226 u116 116),Z1206,Z1206⟩,(R (R Z2607 u98 98) u116 116),Z3760,(R Z5339 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1317,(R Z6506 u99 99),Z1317,Z1317⟩,Z2668,Z3841⟩,⟨⟨Z503,Z5498,Z503,Z503⟩,⟨(R u1 Z1672 1),(R Z7266 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4810 u76 76)⟩,⟨⟨Z765,(R Z5615 u96 96),Z765,Z765⟩,⟨(R u121 Z2112 121),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3261 u125 125),Z4964⟩,⟨⟨(R u117 Z1053 117),Z5826,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2430,Z3551,(R Z5240 u96 96)⟩⟩,⟨⟨⟨Z269,Z5403,Z269,Z269⟩,⟨Z1386,(R (R Z6646 u99 99) u116 116),Z1386,Z1386⟩,(R u126 (R u117 Z2800 117) 126),Z3885⟩,⟨⟨Z599,(R Z5534 u93 93),Z599,Z599⟩,⟨Z1871,(R (R Z7451 u28 28) u116 116),Z1871,Z1871⟩,Z3018,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5637 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2187 u98 98),(R (R Z7777 u99 99) u104 104),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3335,(R Z4984 u96 96)⟩,⟨⟨(R Z1127 u94 94),Z5851,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2454,Z3642,Z5298⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5428 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6980 u116 116),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u117 Z2854 117),(R Z4736 u76 76)⟩,⟨⟨Z683,(R Z5556 u93 93),Z683,Z683⟩,⟨Z1937,(R Z7578 u28 28),Z1937,Z1937⟩,(R u121 Z3056 121),(R Z4881 u76 76)⟩,⟨⟨(R Z885 u20 20),Z5744,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u108 (R u100 Z2282 100) 108),Z3412,Z5044⟩,⟨⟨(R u71 Z1165 71),(R Z6138 u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2541 121),Z3710,Z5325⟩⟩,⟨⟨⟨Z453,Z5471,Z453,Z453⟩,⟨Z1571,Z7204,Z1571,Z1571⟩,Z2888,(R Z4783 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5580 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1996 7),Z7657,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126),(R Z4924 u96 96)⟩,⟨⟨(R u84 Z950 84),Z5796,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u126 Z2382 126),Z3472,Z5221⟩,⟨⟨(R u84 Z1221 84),(R Z6318 u98 98),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2613,Z3776,(R Z5344 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5383,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1337 u94 94),(R (R Z6538 u28 28) u98 98),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z2690 u20 20) u36 36),Z3860⟩,⟨⟨Z535,Z5508,Z535,Z535⟩,⟨Z1729,(R (R Z7357 u28 28) u104 104),Z1729,Z1729⟩,(R u121 Z2953 121),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z776,(R Z5619 u96 96),Z776,Z776⟩,⟨(R u121 Z2121 121),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3293 126),(R Z4969 u93 93)⟩,⟨⟨Z1077,Z5831,Z1077,Z1077⟩,Z2437,Z3575,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z5409,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1391,(R Z6686 u104 104),Z1391,Z1391⟩,(R u126 Z2809 126),(R Z4259 u93 93)⟩,⟨⟨Z632,(R Z5539 u93 93),Z632,Z632⟩,⟨Z1899,Z7492,Z1899,Z1899⟩,(R u57 Z3022 57),(R Z4854 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5642 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2210 u44 44),(R (R Z7789 u104 104) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3372,(R Z4989 u96 96)⟩,⟨⟨(R u7 Z1135 7),Z5861,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3649,Z5305⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5433 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6996 u28 28) u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2860,(R Z4744 u76 76)⟩,⟨⟨Z696,(R Z5564 u93 93),Z696,Z696⟩,⟨Z1960,(R (R Z7590 u28 28) u99 99),Z1960,Z1960⟩,(R u121 Z3060 121),(R Z4886 u76 76)⟩,⟨⟨Z895,Z5772,Z895,Z895⟩,Z2308,Z3424,(R Z5195 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z6162 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2548 121),Z3719,(R Z5330 u93 93)⟩⟩,⟨⟨⟨Z461,Z5476,Z461,Z461⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z7228 u28 28),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R (R Z2904 u54 54) u64 64),(R Z4788 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5601 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2023 71),(R (R Z7690 u28 28) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z4939 u96 96)⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5804,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u126 Z2390 126),Z3489,(R Z5226 u93 93)⟩,⟨⟨(R u57 Z1242 57),Z6346,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2623,Z3793,(R Z5349 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17937 ok17937)

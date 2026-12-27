import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s13062 : Store4 := (node (node (node (node (node (lf 155653) (lf 14698602707) (lf 3547567) (lf 765699900402040840)) (node (lf 2214797333) (lf 1826911) (lf 117658213859356) (lf 882798990016725014)) (node (lf 1400875) (lf 925803) (lf 128657491050586) (lf 1400875)) (node (lf 1564833) (lf 1153058410315284696) (lf 1130514567479771162) (lf 1564833))) (node (node (lf 145137145610249) (lf 103367511432038939215151174) (lf 3490135) (lf 1044939574134423560)) (node (lf 85232590957989897410068490) (lf 12986944728738332016672) (lf 112162266251316) (lf 999917870841004054)) (node (lf 1466419) (lf 16040935654) (lf 15704391786) (lf 1466419)) (node (lf 1468229559387799623) (lf 140203773386943) (lf 138002265882662) (lf 1468229559387799623))) (node (node (lf 5435957261) (lf 66526963769369) (lf 3408249) (lf 972858889278242836)) (node (lf 2214846491) (lf 1099004218327990436) (lf 126456051843126) (lf 1044939574134423590)) (node (lf 3691307031) (lf 2056403) (lf 9150639002936354357302) (lf 3691307031)) (node (lf 99740291233317385788735498) (lf 3260681) (lf 138002265882694) (lf 99740291233317385788735498))) (node (node (lf 98966516727957) (lf 52232909840411) (lf 98966247473176) (lf 87965628104726)) (node (lf 2617548835) (lf 66528037642343) (lf 117661971955796) (lf 999917870841004102)) (node (lf 1531963) (lf 7986667575) (lf 138002265882632) (lf 1531963)) (node (lf 5302214727) (lf 3244321) (lf 720657306387382280) (lf 5302214727)))) (node (node (node (lf 548883) (lf 121510599237781) (lf 3227975) (lf 972865486348091400)) (node (lf 48930482233353) (lf 69825498701911) (lf 136349911810076) (lf 104458302767126)) (node (lf 90068884532267570048622602) (lf 925773) (lf 15033303136) (lf 90068884532267570048622602)) (node (lf 17181425824) (lf 2056411) (lf 1130534358689366042) (lf 17181425824))) (node (node (lf 24740957888517) (lf 135254427492562) (lf 3408225) (lf 999917870841004040)) (node (lf 14631256219) (lf 123710025179297) (lf 125356405981236) (lf 1071978764487606294)) (node (lf 3691405347) (lf 811091) (lf 139654620758136) (lf 3691405347)) (node (lf 15638143173) (lf 17249067257) (lf 1130507971483648042) (lf 15638143173))) (node (node (lf 1543675923) (lf 15101272279) (lf 3187075) (lf 7674611227969055965204)) (node (lf 4228112411) (lf 61029942616103) (lf 139650191573046) (lf 999917870841004070)) (node (lf 93696104730988573316399126) (lf 1728691) (lf 9371927876426256826426) (lf 93696104730988573316399126)) (node (lf 15705145547) (lf 3211535) (lf 138004682096710) (lf 15705145547))) (node (node (lf 47832447000599) (lf 9224371956933029675210) (lf 117657945423896) (lf 1044923081459761174)) (node (lf 1351717) (lf 16712016101) (lf 126458065109076) (lf 8781650092559614853200)) (node (lf 1414162721943142426) (lf 16712130743) (lf 1130507969470382092) (lf 1414162721943142426)) (node (lf 7449862223) (lf 3260711) (lf 84664140349448) (lf 7449862223)))) (node (node (node (lf 1409359877) (lf 9003002017000365523092) (lf 3375445) (lf 93461307244552)) (node (lf 10738671764) (lf 139653010940122) (lf 14227767340) (lf 1044939574134423574)) (node (lf 15704998059) (lf 630829) (lf 128658162139236) (lf 15704998059)) (node (lf 11953868503918561476612) (lf 140754267570396) (lf 137999447277600) (lf 11953868503918561476612))) (node (node (lf 13691486349) (lf 53332287348821) (lf 3285391) (lf 1044912086343401484)) (node (lf 1279039888305586188) (lf 9445746396616225063072) (lf 139650057355316) (lf 7674611234566125731872)) (node (lf 3557072917) (lf 2007267) (lf 1053944574500093996) (lf 3557072917)) (node (lf 15571026116) (lf 2105593) (lf 1130525563669954602) (lf 15571026116))) (node (node (lf 29139004497941) (lf 15101272277) (lf 3383707) (lf 8191327227616722354196)) (node (lf 53328528777241) (lf 61029808136231) (lf 126456320278586) (lf 7674728333653995716650)) (node (lf 16510337207) (lf 2007221) (lf 9371999934020294885434) (lf 16510337207)) (node (lf 44535388921925) (lf 3162391) (lf 1130534361910591562) (lf 44535388921925))) (node (node (lf 1253401) (lf 14832853197) (lf 126454038577176) (lf 104457765699606)) (node (lf 56628540203047) (lf 7449960491) (lf 119861129461846) (lf 56628540203047)) (node (lf 69823216705591) (lf 16577781975) (lf 1130488178797658132) (lf 69823216705591)) (node (lf 12396716473473078771728) (lf 3522869) (lf 107756703105032) (lf 12396716473473078771728)))) (node (node (node (lf 1188963496839159812) (lf 48934106488855) (lf 3539285) (lf 114354578309128)) (node (lf 1269787) (lf 53332689952801) (lf 15435874348) (lf 118753161953302)) (node (lf 7449468971) (lf 62129856897071) (lf 128658296356966) (lf 7449468971)) (node (lf 125358554316997) (lf 1720444884563509310) (lf 1130534359092019232) (lf 125358554316997))) (node (node (lf 385055) (lf 53332287348761) (lf 3506547) (lf 8191327223218675843084)) (node (lf 121506840682645) (lf 6913024035) (lf 117659958689846) (lf 936842186350477350)) (node (lf 134152566636692) (lf 2023651) (lf 8633913996089433210934) (lf 134152566636692)) (node (lf 58829979639883) (lf 3547567) (lf 1130517868430622782) (lf 58829979639883))) (node (node (lf 99516339658901) (lf 16711950553) (lf 12080021515) (lf 936833390257324054)) (node (lf 10805813401) (lf 135255904018658) (lf 117661435084876) (lf 8191291210914331230250)) (node (lf 8120623129) (lf 8121147479) (lf 137999044263944) (lf 8120623129)) (node (lf 121510062301381) (lf 3293463) (lf 1130534363252768862) (lf 121510062301381))) (node (node (lf 18143619768329) (lf 15101304989) (lf 98966515908636) (lf 118753161691158)) (node (lf 1324114369164197927) (lf 1126030764498763946) (lf 14362214486) (lf 1324114369164197927)) (node (lf 12819325111) (lf 2039929) (lf 137999044362266) (lf 12819325111)) (node (lf 6107603027) (lf 3391803) (lf 122052099096584) (lf 6107603027))))) (node (node (node (node (lf 286725) (lf 1744981) (lf 3195205) (lf 882793492458504200)) (node (lf 1677893641) (lf 53332690034775) (lf 125354795368476) (lf 93463186325526)) (node (lf 32438747504683) (lf 876645) (lf 136354072559706) (lf 32438747504683)) (node (lf 2105535) (lf 1153058410180968664) (lf 1130522264061280282) (lf 2105535))) (node (node (lf 106507) (lf 103367511432038939215151126) (lf 3391835) (lf 122052099489800)) (node (lf 120409073885339) (lf 1585320401054597152) (lf 116560312827956) (lf 1044953867785797654)) (node (lf 3691421747) (lf 17047609578) (lf 136355146301546) (lf 3691421747)) (node (lf 12027736550504854511682) (lf 9445881521099734106334) (lf 138002668584998) (lf 12027736550504854511682))) (node (node (lf 2214731785) (lf 123709622509781) (lf 3424633) (lf 999880487445118996)) (node (lf 2214846487) (lf 1892455) (lf 128655075131446) (lf 118753161953318)) (node (lf 34638307680295) (lf 2056371) (lf 9371999931821271629878) (lf 34638307680295)) (node (lf 129207314784459) (lf 3293449) (lf 138002668585030) (lf 129207314784459))) (node (node (lf 116558702772373) (lf 1558297154224275530) (lf 100065759117336) (lf 936836688792256534)) (node (lf 2886000675) (lf 66528037642341) (lf 119860995244116) (lf 1044957166320730182)) (node (lf 34638576050203) (lf 17114800375) (lf 138003608223752) (lf 34638576050203)) (node (lf 7449731147) (lf 3277089) (lf 936830091722391560) (lf 7449731147)))) (node (node (node (lf 548899) (lf 119311307415701) (lf 3293511) (lf 999887084514967560)) (node (lf 5972959257) (lf 53332690001951) (lf 139648446742556) (lf 936853181466918934)) (node (lf 90068884532267569981440010) (lf 925741) (lf 136354475212896) (lf 90068884532267569981440010)) (node (lf 4765294659) (lf 2056379) (lf 137999447015456) (lf 4765294659))) (node (node (lf 42334217805837) (lf 135254830153943) (lf 3440993) (lf 1044957166320730120)) (node (lf 1286173) (lf 141302345490641) (lf 126455917625396) (lf 1071984262045827094)) (node (lf 12282405043) (lf 1666396739890462770) (lf 8633895965198249279512) (lf 12282405043)) (node (lf 15638143185) (lf 17249067233) (lf 138000118366250) (lf 15638143185))) (node (node (lf 1812127763) (lf 123709622509721) (lf 3219847) (lf 8560145015501272629268)) (node (lf 6375596059) (lf 57731273252903) (lf 116560715481146) (lf 1044957166320730150)) (node (lf 12752183474) (lf 2040053) (lf 8634112156672061128762) (lf 12752183474)) (node (lf 128657491853515) (lf 3244303) (lf 1130517869235929162) (lf 128657491853515))) (node (node (lf 47832446984211) (lf 9224371956933029675162) (lf 119856968712216) (lf 90162503909398)) (node (lf 55528894341157) (lf 16712016101) (lf 14227996756) (lf 8781695136252470034526)) (node (lf 1126004372998078618) (lf 17114783975) (lf 137998105100300) (lf 1126004372998078618)) (node (lf 1712209) (lf 3309863) (lf 87963077885960) (lf 1712209)))) (node (node (node (lf 4630585349) (lf 1761367) (lf 3391829) (lf 104457765699592)) (node (lf 118757994471572) (lf 139653010940118) (lf 14362001452) (lf 1071961172301299734)) (node (lf 24741897609229) (lf 1957999) (lf 15301738596) (lf 24741897609229)) (node (lf 14295867589) (lf 69826438225983) (lf 1130514567882424352) (lf 14295867589))) (node (node (lf 1671309) (lf 66526426882133) (lf 3359091) (lf 76970511876108)) (node (lf 88521223397525) (lf 6913040483) (lf 102266795671606) (lf 8560145022098342395936)) (node (lf 1387137825643986964) (lf 2007251) (lf 1144042956669141036) (lf 1387137825643986964)) (node (lf 15571026128) (lf 2105569) (lf 1130534359763107882) (lf 15571026128))) (node (node (lf 46731190542357) (lf 16711885013) (lf 3408255) (lf 720660604922314774)) (node (lf 10625473221738958618640) (lf 130857454854370) (lf 128655343566906) (lf 936842186350706730)) (node (lf 135252682399922) (lf 2023543) (lf 8634112174264247173210) (lf 135252682399922)) (node (lf 44535388872717) (lf 3211543) (lf 1130525566220091472) (lf 44535388872717))) (node (node (lf 18143619768341) (lf 14832853149) (lf 10201464856) (lf 107756703236118)) (node (lf 1324087980348203042) (lf 61030076604459) (lf 123159664394326) (lf 1324087980348203042)) (node (lf 69823216705567) (lf 16577781943) (lf 137999044263958) (lf 69823216705567)) (node (lf 15101206733) (lf 3522871) (lf 4697800712) (lf 15101206733)))) (node (node (node (lf 1188963496839159812) (lf 52232641470535) (lf 3359063) (lf 122052099227656)) (node (lf 50031738724379) (lf 1585320401457315920) (lf 16643981356) (lf 122052099489814)) (node (lf 4228243495) (lf 69826438324327) (lf 15435956326) (lf 4228243495)) (node (lf 56630687883331) (lf 140204310388959) (lf 138000118136870) (lf 56630687883331))) (node (node (lf 647215) (lf 66526426882073) (lf 3539315) (lf 720657306387398676)) (node (lf 121506572181645) (lf 15504023779) (lf 119858981978166) (lf 104458302767142)) (node (lf 1499191) (lf 2023635) (lf 837769593765707830) (lf 1499191)) (node (lf 58829979607107) (lf 3178761) (lf 1130525565012131902) (lf 58829979607107))) (node (node (lf 117108525703317) (lf 15101272217) (lf 16643981323) (lf 999883785980035094)) (node (lf 15100813469) (lf 1908841) (lf 125358016593996) (lf 8560226092389193351210)) (node (lf 8120606745) (lf 8121147447) (lf 16844636168) (lf 8120606745)) (node (lf 990906280989769924) (lf 3195163) (lf 1130534363923857512) (lf 990906280989769924))) (node (node (lf 2214797335) (lf 14832804045) (lf 100066027552796) (lf 122052099227670)) (node (lf 10847144912193109418018) (lf 1126030764498567338) (lf 136353804124246) (lf 10847144912193109418018)) (node (lf 17114325179) (lf 8121032793) (lf 1130496975293464602) (lf 17114325179)) (node (lf 6107619411) (lf 3440955) (lf 127550328324104) (lf 6107619411))))) (node (node (node (node (lf 548869) (lf 1531272257522516036) (lf 3162439) (lf 87965628104712)) (node (lf 5972893717) (lf 69825498701915) (lf 126454307012636) (lf 936842186350477334)) (node (lf 58827831877675) (lf 876589) (lf 139652607492186) (lf 58827831877675)) (node (lf 17248542881) (lf 2089211) (lf 1130525562596212762) (lf 17248542881))) (node (node (lf 221195) (lf 103367511405016791359471638) (lf 3318163) (lf 130849266253832)) (node (lf 12483526811) (lf 123710025212113) (lf 117659824472116) (lf 1071975465952673814)) (node (lf 3959857203) (lf 17047609574) (lf 16643981424) (lf 3959857203)) (node (lf 14564335813) (lf 9445881521099733975230) (lf 138003608223782) (lf 14564335813))) (node (node (lf 5435957257) (lf 14564384981) (lf 3449251) (lf 81368558387220)) (node (lf 4228128799) (lf 57731273482311) (lf 12214730806) (lf 122052099489830)) (node (lf 30239992635415) (lf 1859795) (lf 8486484160886587736122) (lf 30239992635415)) (node (lf 128657491853515) (lf 3195149) (lf 138003205521478) (lf 128657491853515))) (node (node (lf 116560313385109) (lf 1558297154224275482) (lf 102264782405656) (lf 972865486348091414)) (node (lf 3422871587) (lf 16712016103) (lf 123159530176596) (lf 1071978764487606342)) (node (lf 1414164371814629418) (lf 16712130791) (lf 1130488178260787212) (lf 1414164371814629418)) (node (lf 6375989319) (lf 3162407) (lf 972858889278226440) (lf 6375989319)))) (node (node (node (lf 9518817198302440800260) (lf 9003002018649834406084) (lf 3195211) (lf 1044923081459761160)) (node (lf 5972893705) (lf 140202833862871) (lf 12080021548) (lf 972881979022753814)) (node (lf 1523883) (lf 827469) (lf 139653010145376) (lf 1523883)) (node (lf 5033746499) (lf 2105595) (lf 1130496975696117792) (lf 5033746499))) (node (node (lf 81000834017446539126980612) (lf 135254830145746) (lf 3490145) (lf 720652908340887564)) (node (lf 18143888236557) (lf 123710025113761) (lf 12080513076) (lf 8191327230915257237530)) (node (lf 12550840499) (lf 2023669) (lf 1053942375476805676) (lf 12550840499)) (node (lf 14497218756) (lf 2105599) (lf 1130514568553513002) (lf 14497218756))) (node (node (lf 1220629) (lf 16711885015) (lf 3416479) (lf 8191237155624174780436)) (node (lf 4228112407) (lf 61029808365639) (lf 117660227125306) (lf 1071978764487606310)) (node (lf 135252682399922) (lf 2007269) (lf 1035930176393625658) (lf 135252682399922)) (node (lf 15705260235) (lf 3260687) (lf 1130522267282505802) (lf 15705260235))) (node (node (lf 10256632915856673923090) (lf 9224371956382669815962) (lf 123155503644696) (lf 855774093314916374)) (node (lf 15369412773) (lf 1908965) (lf 136353669906516) (lf 15369412773)) (node (lf 1126002723126591642) (lf 17114783959) (lf 1130517865075179532) (lf 1126002723126591642)) (node (lf 62128917192781) (lf 3195179) (lf 2550317064) (lf 62128917192781)))) (node (node (node (lf 4630618117) (lf 52232775721031) (lf 3424597) (lf 107756703236104)) (node (lf 14496768148) (lf 139652943790294) (lf 15033172012) (lf 972885277557686294)) (node (lf 3154468903) (lf 69826572574827) (lf 136354743648356) (lf 3154468903)) (node (lf 15369609413) (lf 1720444884563640414) (lf 1130517866417356832) (lf 15369609413))) (node (node (lf 253969) (lf 48934106603545) (lf 3391859) (lf 7674611223571009454092)) (node (lf 86322065875085) (lf 7181492323) (lf 112162400469046) (lf 8191327234213792120864)) (node (lf 134152566751396) (lf 2007219) (lf 8633895980591412068404) (lf 134152566751396)) (node (lf 1663051) (lf 3195139) (lf 138001460543550) (lf 1663051))) (node (node (lf 46732801155093) (lf 14564368537) (lf 3441023) (lf 882790193923571734)) (node (lf 87046200935750735069642768) (lf 135255501365474) (lf 136351925076026) (lf 999892582073417770)) (node (lf 3691421721) (lf 8523817079) (lf 9371981937213971415130) (lf 3691421721)) (node (lf 114912724082829) (lf 3227927) (lf 1130534362313244752) (lf 114912724082829))) (node (node (lf 13745439023113) (lf 15101305045) (lf 136349643374616) (lf 4697931798)) (node (lf 1324114368627269666) (lf 58830516477995) (lf 125358687682646) (lf 1324114368627269666)) (node (lf 11732412989545260630046) (lf 16577650871) (lf 138002668584982) (lf 11732412989545260630046)) (node (lf 15034097868) (lf 3178809) (lf 114354578178056) (lf 15034097868)))) (node (node (node (lf 145136608681988) (lf 47834326425623) (lf 3408215) (lf 130849265991688)) (node (lf 50031738740763) (lf 1585320401457315872) (lf 100067638165556) (lf 130849266253846)) (node (lf 7449468967) (lf 140203773485287) (lf 136354877866086) (lf 7449468967)) (node (lf 1468220762757849154) (lf 140204310388927) (lf 138001460477990) (lf 1468220762757849154))) (node (node (lf 9961593105864873607178) (lf 66526963769429) (lf 3252619) (lf 855765297221779476)) (node (lf 990879889489084556) (lf 15772475619) (lf 123157516910646) (lf 972881979022753830)) (node (lf 4228309031) (lf 2023603) (lf 8634103147273783115830) (lf 4228309031)) (node (lf 99739700883462732043010058) (lf 3211529) (lf 1130534361105285182) (lf 99739700883462732043010058))) (node (node (lf 117110136316053) (lf 16711884953) (lf 85772107743256) (lf 87963480621078)) (node (lf 15100813465) (lf 62129454243941) (lf 126457528238156) (lf 8781587021274110623786)) (node (lf 171527438237720) (lf 8523800663) (lf 138000118136840) (lf 171527438237720)) (node (lf 5436465223) (lf 3391773) (lf 76968364179464) (lf 5436465223))) (node (node (lf 1677910025) (lf 14832803997) (lf 112160655638556) (lf 127550328455190)) (node (lf 1908901) (lf 1126029114627145898) (lf 139652339056726) (lf 1908901)) (node (lf 17114325175) (lf 1693419988264484952) (lf 1130507970409906202) (lf 17114325175)) (node (lf 14430150867) (lf 3244351) (lf 130849265860616) (lf 14430150867))))) (node (node (node (node (lf 286739) (lf 1531272257522515988) (lf 3211591) (lf 936836688792256520)) (node (lf 2214797321) (lf 53332690001999) (lf 10469900316) (lf 882809985133166614)) (node (lf 90067113590792198824411146) (lf 925797) (lf 126458870415456) (lf 90067113590792198824411146)) (node (lf 2105505) (lf 2056427) (lf 1130531060154433562) (lf 2105505))) (node (node (lf 614411) (lf 122060287959250) (lf 3375457) (lf 999913472794427400)) (node (lf 14631010459) (lf 123710025179345) (lf 119858847760436) (lf 1044957166320730134)) (node (lf 3959873587) (lf 974947) (lf 17046683760) (lf 3959873587)) (node (lf 15638077637) (lf 9445881521099197104318) (lf 138004682096678) (lf 15638077637))) (node (node (lf 5436088337) (lf 119311441764505) (lf 3506553) (lf 1071938082556919828)) (node (lf 2080595991) (lf 61029942616135) (lf 136351656640566) (lf 130849266253862)) (node (lf 34638307581975) (lf 1859763) (lf 8634058113476532584506) (lf 34638307581975)) (node (lf 14631403723) (lf 3162383) (lf 138003608223814) (lf 14631403723))) (node (node (lf 116560313417877) (lf 121510733373595) (lf 116558433779736) (lf 999887084514967574)) (node (lf 6644097059) (lf 1908967) (lf 125358553464916) (lf 8191327257303536304202)) (node (lf 1414164371814629402) (lf 16712130775) (lf 1130491476795719692) (lf 1414164371814629402)) (node (lf 7449731143) (lf 3227943) (lf 999880487445102600) (lf 7449731143)))) (node (node (node (lf 872488965) (lf 9003002018649834406036) (lf 3178833) (lf 90162503909384)) (node (lf 119307817394325) (lf 123160269373654) (lf 12214255660) (lf 999903577189629974)) (node (lf 15704998059) (lf 827437) (lf 126459138850916) (lf 15704998059)) (node (lf 1613893) (lf 2105565) (lf 1130507970812559392) (lf 1613893))) (node (node (lf 1278093) (lf 1777753) (lf 3514795) (lf 76968364261388)) (node (lf 1279039888305635348) (lf 9445746397716005191840) (lf 136351522422836) (lf 1044923081459810336)) (node (lf 12550856883) (lf 2056437) (lf 100063074762796) (lf 12550856883)) (node (lf 15570960580) (lf 17249018081) (lf 1130517867088445482) (lf 15570960580))) (node (node (lf 46731190509587) (lf 14564384921) (lf 3359103) (lf 999880487445512212)) (node (lf 1318945) (lf 56631493189671) (lf 119859250413626) (lf 7674701312056231444522)) (node (lf 16510279858) (lf 2007253) (lf 9371981919621785370682) (lf 16510279858)) (node (lf 1679437) (lf 3293455) (lf 1130525565817438282) (lf 1679437))) (node (node (lf 10256777044239291965458) (lf 14832853205) (lf 125354526933016) (lf 93461307244566)) (node (lf 15302295717) (lf 2040041) (lf 139652204838996) (lf 15302295717)) (node (lf 1564735) (lf 17114783927) (lf 1130525561656688652) (lf 1564735)) (node (lf 12396644407632502292496) (lf 3391797) (lf 104457765568520) (lf 12396644407632502292496)))) (node (node (node (lf 4630814725) (lf 52232775720983) (lf 3490133) (lf 4697931784)) (node (lf 14496825497) (lf 1843297) (lf 15301640236) (lf 114354578571286)) (node (lf 4228243499) (lf 69826572574823) (lf 139653278580836) (lf 4228243499)) (node (lf 15369674949) (lf 1720444884563640382) (lf 1130525562998865952) (lf 15369674949))) (node (node (lf 385041) (lf 66526963769431) (lf 3424627) (lf 8191264172823892541452)) (node (lf 88521223348365) (lf 6913024067) (lf 116560447045686) (lf 855774093314932772)) (node (lf 134152566751380) (lf 2056439) (lf 8043618185729653817398) (lf 134152566751380)) (node (lf 58829979623499) (lf 3318163) (lf 1130514569895690302) (lf 58829979623499))) (node (node (lf 46732801187861) (lf 136903762026649) (lf 3506559) (lf 84667093172246)) (node (lf 10625756950164884619280) (lf 135255904026855) (lf 139650460008506) (lf 7969930282029413957674)) (node (lf 8120623157) (lf 8121147495) (lf 16844505096) (lf 8120623157)) (node (lf 112713566560397) (lf 3277079) (lf 1130534362850115672) (lf 112713566560397))) (node (node (lf 1677910037) (lf 15101305037) (lf 139648178307096) (lf 114354578309142)) (node (lf 1324114369164140578) (lf 131407411765419) (lf 126458199326806) (lf 1324114369164140578)) (node (lf 11732696719070832476190) (lf 9372063017957162926262) (lf 1130493676758532122) (lf 11732696719070832476190)) (node (lf 5839167571) (lf 3277113) (lf 118753161560072) (lf 5839167571)))) (node (node (node (lf 145137145552900) (lf 52232641372183) (lf 3424599) (lf 936842186350477320)) (node (lf 85231410240267290920763402) (lf 1585320401457250336) (lf 102266661453876) (lf 999913472794427414)) (node (lf 7449600047) (lf 139654017663206) (lf 139653412798566) (lf 7449600047)) (node (lf 1468229558850871362) (lf 140204310257855) (lf 16844898342) (lf 1468229558850871362))) (node (node (lf 1140957193) (lf 66526426865689) (lf 3375481) (lf 936830091722407956)) (node (lf 990879889489035404) (lf 1099005867797004484) (lf 125356540198966) (lf 999903577189629990)) (node (lf 4228309015) (lf 2056419) (lf 1053942375879884854) (lf 4228309015)) (node (lf 99740291179273090748661770) (lf 3227913) (lf 1130534361507938372) (lf 99740291179273090748661770))) (node (node (lf 117110136348821) (lf 9150593986187843240088) (lf 10200907800) (lf 882793492458504214)) (node (lf 123156108116120) (lf 66527500755045) (lf 136353133035596) (lf 8191327239711350259754)) (node (lf 171531867439128) (lf 8523800631) (lf 138001460477960) (lf 171531867439128)) (node (lf 7449747535) (lf 3178785) (lf 81365337014280) (lf 7449747535))) (node (node (lf 5972893719) (lf 14832738461) (lf 116558702215196) (lf 130849265991702)) (node (lf 1900708) (lf 9224444022773874507946) (lf 126458467762266) (lf 1900708)) (node (lf 139650796044470) (lf 1153058410315284712) (lf 137999044624410) (lf 139650796044470)) (node (lf 14698586323) (lf 3277119) (lf 87963480621064) (lf 14698586323))))))
set_option maxRecDepth 524288 in
private def p13062 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf2c0f881ef036e045c04e809b007a05de08e8442822f0e141c3838b0aa20c5c1c5854f0a99002608c8389070a00240218045022e170c37a8590822f04640048043007e011408b810b02c60e241c283870522035c0ea81cb0b2a075c15481ac822f0e241c2856d0dea159a06bc389067e0cdc1c283870716070416c80d70dea164c2cc858b05e6078a06bc5cb0baa0bcc06b410b87120e1408386f5021e1632083c10f0b5d035e19f8337070e0e2c29585a281430c140834021839607cc2ea40098712098408c8009004217040bb800902c606e41c3838b09a500861c4838505220a5c06481e103ba172c37a82a70b2617340448021077e035a004c177022e0324012803d0792112c1ed83ed081a002408580a10b81042e004838502ee045c01280c9070e167c07185c9037e0c7a037c0c9004a01ba004c177022e0094064803d079610f420483c90896058c08c8389070a002414a8213033a0fb4012800b05e2042a002c005003902860b18117019200940504009870a0e1c00483230ba100260bb8117004a032401e83cb087a10241e4844b07da0f6c08c8009027505de1c48387039a070421a81770232043c08f8025019200f41e5843d081216b42cd85ab07120e140c682d10a7e068a0bbc1190382174421a816f08460324012803d079610f420485c9031a04ee1c483850a7e0672037c04b028e01ba08cc1c102ee04ec2e3852d037613442dd8119018206042cb41198bb2169408c81e7004a038c168842089a3058c26841bb807e01140dd44d18bb2171c19f83370716169416c82d109a114b60bb810f0b6104ee0e081770bb20e1c1c585cf0276010c2cb81810b76043c2d882f302c6134a295c2d903c70b442a5413b838205dc2ec85cf03c614ac2dd85a5038205dc2ec810f0b6204640128385071606040bf859702760304398452b838205dc2ec81e3004a032408f803d0792112c1f685a5021e16c4179816301c6042a221c59d0302162c04380d287ff1c4c2de417782ee0f9e1c48261870e07320bbc1c104c217440f480cb004a043c2d6811907ce16dc0bb80430302164a1f3c5ad070a0e2c0b1839309ad05de01e83cb079a10f421883e707fe04641c2838b0b4205dc2db817f02761c6a0bbc119019605da0e0c385070e0c8a0dfc2c3084106ee2b781d50ba5028617980090141040e08185610b11042617981c08143042418881be8013045c0b18009001602840dd810a871b01e41c644358e6a17240f085d0884b0f1c01e44238846047408f859c8847169c08d85bc82ef0e4c0b1817688431c7407a4413889a10d4195417582c605d21fcc10f0b650fae009801a800f0f0c21283eb01e6001c001872687870f0c1ec852e83d307a438b43e1877e034a132c1fb050609921eac44d07f10e3602180c301a601b41ea83e086f7033c0c4432f889a108a0b9c445088504d6210842f08ad04c622684128207040c38987150afa04c41a18337070a0e1c2998171029a14b2098c387071614c2081c343066e1c440814111887a0f9c38d410382061c542be8581070e0e2c1a18337029a14e2081c713020504161ae82890731040e08187150af9040e0818389071602a41c3838b022215ea081c16f02061c5439c854302e604c41978343066e0e341c3810501fa05342bc837f0b0e1c6c2a0818907d6056c1bd84250a56160c1ec808f0e6615ca082c32f06860cdc1c6838701fa05341bf85870a6a1504076810505c614f2098c32f06860cdc2bb81130aca04d40a6838d070e14d40c481310e5e15c22a1c16f070a0e1c2a18343066e053239cc7150b0304f42bc444f88a2113c38545618af60bcc2c045598ac21562399c06d009601242b84731807a1cc438d43bf87c210f41df406f807a1ccc03747378b420b442e043c588960f12398c73107cd153e1c58387070a153c18a854a8e6b078c0f385c08e330fac212840a8a7f084c14a41d587120e1c0ea453b801e00fc03e87188a5f0064000806c820b0e2c1c3853b0a5e041429f43d5887a0f52399c3d50e6310f41e5472f816e00ba1e8c44907a11c6600c803d0e320eea391c71f07bd0f9639183e48e5b031c036472b88920f92394c44b07b51c7e2248404879f00f438f83ce8e23053c38843d787ae10c41f4472780da0064392c3d10e4711241dd41d583aa072a390c14f02fd1c7e07983b7876e0faa38ec3eb007a0edc1e7410f87160e1c087471b81c603ca38cc449078d1c5e0f285c8872f0d541cb86ef8dde0df238ac38b071202a2389c71106860cdc0a7471187160e140bf43f3869e064c13d820c87730ee41f9470f86c60d2c17786fe8e1b026c057470b86aa0e621f7c44d07dd1c261a8812b026d1c1e1b4870486bf0d7c1cc470587620e061a58380886f10dc1954415888a1052158c0db05611c0e208841b88a2106a1b0c361047201a41114331867e0cc437941db84e2070c0ed47018886111421542bf869a0afa37fc3a906fd1bf60bd816a875f0d4409a4383875e0e0a0b6c38b02d91bee1c283ad0721193e147864f04511be621883d68def04b409a464f851e0db414846438ca2190c10c864e8ac70ec41c142ab86960d8c1c0422b880a1124207422784560cec11342a585560a941c845618ac209842b146f5855a0a42379c27f07211bc613b83908ddf10fc376c451089d098e14181fb04c5) (ReplayFast.packedGroup 6 0x199c04385f8860b0bbc0604243849a0caa11ac27504860c12103c1f7046a081a193c327065208821c1c263046e0a0c197842905390aa6154829286ff113c21f42ab85560672006c00d07790dee0fb8231040d05d607e8174868707dc1188105040e0d0620a8454867f078c214433783fe0422198c3b10721042e1a3810a86570d9c1c0431f84de07fc08c431b81da032a182c1fd02310bfe1d9835107210bf61d980db0311043e13881c3021d0bee13980a3022d0be602d811882d304940b442f385060994197842905e30dec14e42c1878a101a004c19f0012007215fc279017d0aae004801a81930af41914041825a0292016c0b301490056020801503a600b2012c025023603241e742a782560eba14bc36d07560a3409b4295830e0e4200cc03f001e00620c1c183072109b612281fd07e509ae0c5819c84d30af416a4261828206841eb80f882bb057403741c187420c920b2c12502c905761f481c102b908ae0ca8331057d06ee1dc81ba8423020c00d420f80361c940d0420d87520aaa04ec0b70139052e0a5833d02a107ce38c819e8047008c29d41f187161bf204fc025013d00b6011802c83df111421b41e9888a107a0f1c44d07b907562248424839f10041f841cb885e10b20e2c42f082d06de22881b6838310c41fb41bf88620f8a006c44b001906f62258402837710ec19541b988720caa0dbc433065500361da800c8347010c00c41a180961cb20bbc34b0dfd05d61a5838282d70d2c2b14163870e0be20a9c385074d04ee1c5816a82730e141d14137870a0e9208cc34f041d045e1c4826a82230e1c17e410f871209a2085c34d058104261a7820c820f0d3c1084103870e0bea06bc38705fd03561a8813681970d4409c40c186960dfa054c38904d902861a886f680330f8400c409d8062027406f4021827a008204ec3b30de1008608d80c9004205d2044c141000d001638a8004807b0f3401e4005821e02740e08103000a0e2419b838506820222002c343066e054c00283890716156c2ab855f0ab2028204ec0050ab9008608883fc800b1c4c002838907160084054857c804300841c4838b015200142bf402187120e14010829505220cdc1a081768043070438a8337067e0b6400283850b1215e42c2839305a2147a004c71f0775001638980210012001401f8045038203041c48387013a15a41ff81d50b6e0bcc280409d87160e24004802102c6133a010c09d000a068c0218045021607041fc800900420682060c389067e0cdc1c28387071616e42ea810702c6151c2a4831b05b21512050c163028e14da044c29502ee0a42002c343066e0e141c58721000901be08a871a800b001400481c10b6a0ffc2ce802187120cfc19b82d105b213fa002c005001201bc04481c100420e241c28291070e10d406b85c280430e241c28291070e079c0108434811307040f485d903ce0682037c0c9004a02840e08423007a0f2c21e8409018204ec2cf80a1000a032401281c1084600f41e5843d0812030409d83c708920f7c1c4838505220a5c14a821300de15d437a82a70b22171404480d5015602b4017856a81830e241c28295042603042e440a180120e241c281c10142169408c85a68143032401281c1084600f4211800907120cfc19b82d90342028416884fe81430f2422583ed001200941c4838707160fe40b180e30142151a002c109000a1674065800907120e1414a82910382084c14b83ff0b6a0e2419f8337070a0e1c06082d105b210142aa855308920c5408b4005800a04260ee81df03821722002c0cb0382108c1c48385052a084c0e08025019200f41e5843d081203041e4844b081a0f1c224840f07760a4414b83870b9207bc0e7800503961702002c009004a0014084810f0b55032e06585b5019600240e081a187120e142e385c902330e4c28240cb801200941c4833f066e0e141c381dd0382108c16c81190b7616741ff80cb05a200f42aa8553078e0f2c18a8449087a103c20481f10512030208cc1c1084607740128389070e032401e83cb087a102406081cd079610f420483c90896103419b833f05b2077400480250232067c0d0873705a204240d1c10f0b3506861e5843d081207740048337067e0b6408c819f0792112c20680250bb217442d38215037a0b2c2eb81d10bb606a42df411987120e140c6819b0b9e17441c98554818306740d0818d07ce1cdc2e8409d821e16a2004c1190012027402180450e2603020bbc24904510276389809c822f103c0f8409d813a00242da40c187120e1406040d783e6072a060c5b90dea163a04ec009023200940e083ff03ce045c0bb813b081210f41e5803d0182027406b83e70b25035e1c483850dea06042dc409d801207041ff81e7004a045c0bb81190276102421e83cb007a027406081b501ae042a09dc1e707120e1414a8213027606341f38737034105de38984228277079c09d4117801207041ff8117037204641c48385052a084c1488297001207041ff81170346079c19b833f05b200940d081b7080a027404d8449007a0f7c0bb41b987120e1c0e68736836f079c2a781a1045607c20d1c1e707120e1c1e383cb089210f4207840903de06840e781c50e6d045e00481c107fe079c19b833f05b20e2408c838505220a5c14a8213004a06340ce84050812112421e83df081e)) (q (ReplayFast.packedGroup 6 0xf0e07680fe868f0d1c19c814e84371424185849482871aac1ce839b0d221a9c0a1821b08250f060c080908757036403343a98302052a1d0c00d00390e5e1268226866f0dcc095418f831e07ac0d7423184260f7427682310a1507ce137833681e704f407940f585a207cc07a438b809a02421bfc37f07690afe06d82be87130f8404180770bed0e1e1a480d486cb1434282828309f90d560cc81b0868b0cf41c042f3814604ea09ac135044501ce220843f088e04c420d81cb00e507c60f883ad02f60264179420d86260b4a103c25d041901ce103822300e60a7209bc281026d0cc61b982d4863f055c231431583ea06ba036c06d06290c5e1d6817b03110c561d6817b026d0c460ab84c883fb055423a403983fa00e2180c25302d50996144823704ca0d7a021c17900850b9617283aa82730ea409c42c787161bca15dc25d02d50aae0978373029d04e61b18138852f04bc0bc813a851b0a74380837c84eb149c284828909f108d61b582d884230b841dc41e5862e0b841cb41d786960cc20e6c05706f5054613886fa829b0b2c1aa411b89520c1c256411182960dda084c4ed01f3055c25b40cd819a0c041818512819b1444047c3070a41022611a831e800b0e1c1c481cd0e260012036c33d03e1010e097814c807701541034039848a0422004c24f044d001e00386d30d72002416886dd05861a1430f832500fa05040be8462800f00ec01c8345044e06b403886d30d72002416586db05a21b7416186850c3e070419283210d9e0a5c164811b028e03341e68007022200fc0eb8634807700e436986850dae086435c800905961b6c27c82ed060e13d201cc0710da61ae400482cb0db6187c11781a904b6093c3688013031600e401d84f30772111c0e582a30536010c0f282aa807700e4127825b04aa08bc36986b900120b4436e82cb0d0a087c36c829307420e6c367814702a212dc25e82c7088e0ee201cc24f04b6097436986b900120b4436e868509f6087c36c829307421b3c0a380358296131a004c009006a00e436986850c3e01f423a824d04b211a410f80c0806b01b400480350db60b8c342861f00fa11ca004c0390da61ae4342861f00e205040088649011e1ac402180c301120f0c01d83b7001203da036c06d006a1ae4342814101f212fc1b9814f02c70d1c16a40f9807200d40d7861f0d0a1ae400886490416050407f86d305760f1c076836506d60dcc03284b904b6087c14986d880db00d40d7806d0a1e065426e8311093101b601a86db00930b8c28d403580721b4c35c8685006a187a01cc6d30d721a1436b81b307ae0864173851d0a3613dc1138345007213a411e8507051a147c19286dd062a058c28c4039878a0dd40a084c0806b06a4368818b0026050400f83bb0e3e1cac0cf803b01f100460a0807d00920044108806d007200d407c83e50035084600883d90df20edc1e080f9006e084207dc349029d007e03e801e81c7038c07d411984ea0462042c0850bbd0fa623b839708e903ce070811b01e50d561aa86ef07290f9e06c83e3875a06221f0c5e500fa19021eec3dd09ca08dc27043dd847a08cc27943cd85da06640fa81ac879711b4118823d08d211d41138281018103d616880f4863f089c18f82c905210d961b882d4845b0d2419e822c81cf0d441a7806481cb039c07281b6868b0d1419c822885af0d4437942d385ae0ce4169435f86aa0e52164c36d0789002e24d84af01d61452004c00b000600220bbc36302ed0b1e0e2819d839603261bd829d009a033c04840c181920ec41ee82ef01820d941b1835f058e0974238417187761c7c0ce40c985de0ec41ee80c903d60f341268253035e063c1ee822f01820d4c1b2835f07be0b240b883cb059601f435343cb898213a427b81f700d20f2a0b8c5f90c5605040b843df8c4601f434d43dd819207ac1eb43db83ee08121ebc2ef03650f3e1b4812a84030a4c1008290878b07f4114435f86ce0d7a1d3c6290bf2086431140c9819205ae177816a84030804114435f86c60a4a194c07f0bd50206194835f010201ec2ef435f865217ac03b85e08653021c041807d0c7505c616584c0819305c4387824d05260d7c129822f058e0f3406484c10a0e13a427b832903ee033c1e242c98c3601f433d42c785860c9416486cb0d8a0b1c36642c9874e1b8c16486e4874f0b2c16886ea86bf06ac34f807d0c4d05c6387817106be0b0c12681ab04ba0c94239829308ee0c5c374435f82e20974172847082e309740b840c986ca0b5406482d685431a6c0a086c482e31c3c117846d08ee0f3423183b1074e0cf41b38469052605c40b7835f04cb115c0e5829a82e311b41c9817108ca04ec0c48099019e037c15080a3085211ac1978264879b0da41d343c585420f141b04053828e1aca028c05100a50f2e11187030409042e08583ae825704ac0a743c9879217d403d86068793021c03e8662878f0aec16a43c58836109a0bec17d029504760fb81150e060d8208ac05506f5022603e808881eb047407a40fb822a03ea029c45d08ce015c230405180a211e402a847e80a3014c02884a2877f0e2c1c843b986ae0df21dac35506f90eae1b283a78762030212bc3b104ae0e021d2c13f0d6d0e8e349813d0cfd02e605c829487271a3c0a086be870b0ec40c4432b8ca6021c2f4432980d2) (ReplayFast.packedGroup 6 0x8c19d821b09fa055c25c815b02960c040bc80bb005b025404b80d9005a019c13781168177052c0b781fd06e613dc011822f03ca13e2058c157097101ae26281ed0969013e1bd804d00ae024406c847a803f08440ab84c48027055c25d400d843607f419684a501620eb40648283094e00340fb84a304de0db2006c1fd094a086c06480b100460dbc24e836b095608dc22c8353028a110421f813108360034112819b003e17b433c815908c2095425184ad07b60dec1708013009a19f404882ed03560364254867708f20acc022804f036e04a41d0401f88360d4c11b822506de12741b584ab05a20b3c165814305da046a006c35306d612ac1b7849d043e0504034846100d608dc0a2843f088204c422c86c30c2e095425183db002602ec0bd849f024e06dc15c82b7001a007a064c0b106de1274011821b03fa043c06486c5029219d2064c21b03fa008c058810f06de12742528237019207dc10e84a300aa19e2064c023043607f4252823701620dac255836f093a051422381cb087e106c220813106c211840a680c9094505360fe84a506a6008c10d823701620dac255836f093a051421f841b06c21184111810f04aa1b241cf813f0d79051610884ac821f0dbc24e836b0956129411b8353021e0b44165837d087e05140a086a9073a04f4347414586d612ac167836f093a0d4c0a6821d028a06da0a6c39f07360dac25582d106de0e8c24e410f86de1274150839f028204f434440b1843607f4252829309620a24058810f07be1182087c0710d8a1a6c0a0849d02ba052c36a8179021902c610d81fd094a12c41448293004608dc05886c90c3619ec087837f026b05bc136814b0939043e252821d046e0de416d810f023b01f4230410f894a12c41448255031e128a058c353007a12ac1b9849d007607dc10e84a30d42015612a831e807b0b440a6403b84da1c2c0a08134804707f410d8023095e12940608363051212c2011c1fd043602c40eb84fb00760dbc26380550046043c1cd839f007a050408e403d86d614741b784c702460d4c27681f7023e0f9c1bd80670822191c16681b6804707f405881d700760dbc263805509f608c42768353043600f433a802302930e7c05dc13f0d75015627d823109da11d4032825f00d20154320403d83ee047c1bd8411083605041124023821e02c40eb81fd09f6086c01e82830a060a1c145803b06de131c1b5851d046213b419d86c30cea185c12f813f0d760e7429286c70632008c319811f0c8a019c05a80bb022d043e05881d703fa13ec10d803d0506140c01d836f098e048c1b5851d075a13b40fb823106a60cec10f810f04be04740a4839d02a60b1415a867d0a4606ac0d481db0cee067610b852482a7048c0fb81b708220dec02b83e7091105260a9867f02de0b340dd8148823b0dac28e836f098e0b441658525023a0e7435582ed028f0c1c28a411d89da0f9c244806700ae04f431e410f8a3a19e416882cb0d4a1a8c1e6810f064100f60fe80b103ae13ec118821b00760dbc26384ed03ee0d4c1b5851d007a107411182210852048c14e80cf023a10440a083ad06a606dc0c482cd073a1b3208ec0cf023a11d41c5837a807b04740df84748077086c05881d70a5207f40b4829309da13ec118803d0d921a84370814708a60674098803b08e9051e1a98399072a051c16884c706e6147201ec21b0162075c29481fd02d20a4c27d84ed03ee08c422d835304be01c40c781a9033a0e641ca803d085206fe098837b023f013402b848901b2024201ec11f05360a740ef8047018a00f40ea81bf0776034c055805700ce179c1f5864c833b114c22b81310339063e088845308ae04c40e58205031e0a6a088c35307320e540b7831305a604420ebc1fd04360014060836306d20d9412e80650602020406f827303ad0d9610d836505120a14278436986c60da41b3815507da0c0623b828908d10a7e1f981f50365085e0f684de842b1a4c33882d10d1102c60fe833b04360c041b1836f09f6131c0aa847504aa025c04a83f3019e036402684df09120e44058842903ea0a7c1518217042a1a5a058c1e3016200ac24d439183da1492180c3530676086c1498301018214a427d8391098e052c0b78179020a1354229845508ae04941ea81e90396059c04c83f109be0fcc13d822f04aa045c23a850303f6088c03d829c87e30c24292439182aa09b423a839304aa060404b4301860205a6294828909f5057e14483df05120a8434d86c5098e052c0af816f02f20fd408284d507a21cac22981a100de0f540b4436d800a0e421b3c4b905121322136c13f027a19ea0fec33b06ce0dd40fe836d095e131c0aa8475048e089c32781f304da0c360cb84df061a14521b6c1fd06da0dd419d83f102ae056c2318247044e193c0f9826d032e12d418684be87e30fc41238227052207cc136819709420c3425443f1893a0c7e0ac846083fb0d9c10d83f103fa12bc251823d07da1184032838883fb0fc40fe83f9063d0ff60ab84c0863f0dd41fe8097063d0ff61ba83ab063d0fe60ad81fd87e20dd41b384c707ee02540fe43f780ce019406c809687e30dd41b383f1095e131c0aa824f08e90fc61ba83f1093a0564127846087e30dd40ab815b049e118a1f6c09707570eac04a43e5848a0f121f0c37502550f5e1a382e70661))) (q (q (ReplayFast.packedGroup 6 0x254001846904820e22001c095046e0e2423b8301074e1b8436486a10c8600f4008400187ee000427e800d0436000c11b82390a52095c23b400387ee000427e84b10526003410d8013074e1b243508003028211dc264805b029e010c036848b069200b426b86ad01361412009c21b00260c040ad81550a521c1c1b3401386ca09bc14981ff022e086c02d80a504ae010c294815706cd00061fb800d00260d940608001094a13ec278804d02ae056c25c84690296010c02d809702de133424080cf0e161c340f184528003004c1b280c10526003410d83a700320004281800308ea016c24480a702be006c10c86c90d5a050404d84c70086135200dc3a7000611d404b834f0cb6026c26a82970a4a131c13683930612061426f827b077d000e11c807d0d4100061d3835d043608dc37086c90d4200f410e803b000202ac03080a700e21ab40d083d9076e098407b80370006083a000c35d043608dc36486a10dc2087401d803d0032000403080a700e21ab4063804b03420f4c1ec8729076e027c0718161021a1b7a000c35d043608dc36486a10dc2087401d83a700b6006c03c80c3071a00040d1401b86ba086c11b86c90d421b8410e803b074e1ad405980b70d5a18e401f801b02b611aa00dc23706ba0e0c14e81e1084e1bb40728025073100661d3835d0182086c25784a7046e07ec36486a10076127400c847900b6047200cc4a70156029c356809b052e127a009c2930026006c0ff81f30436006406083f3061900661d3835d03fe09bc08b8099009a08dc37086c90d42087401d80190156018404b80cf015e0cfc14e40198d921b8401e81ff04de045c00c8057014a1214155847a80331a8403080b3016a1ad431c80790186006200dc0c103fe129427d801b0902015c023401b83fe12941378117015601cc030401383fe0a4c13781170436003414484a5002602ac030825700e613ea009c1ff0512120402b830102b61c140b4400d80460034009801b0126006c03a800d0062008a023c15b08d100c60ad811b06e611c40a5816f004f0794239401b80ea01440fe80130176003410d802300360fb40188157004d00c61bc801b04360d4c1b9814b02de05e4018837f05b602a40c7804703f213c2054c4e903ca13aa023c1f7031d00c61bc84fd09de147c26b81f70192049420881c50372106c2238327058a0df2013c4c9096e011c25c401b80e20a4c19d825507e61b2435086290dc2015c0e38031014e1b9c31c86ad004e06340f0800f007e031c00d83bb0e3e0f440ea819f01e2068203ac21b004607f419d822f046e0f741f984d9061213e202bc27d05f10146006821b004607f40288057046e09041ee846900e701b4058405780a2004c006802300ae01cc03a809382b611da03ac06d062101ce02b81fd0026008c1bc833b00e60ddc03a825505ce0a7a03ac02300e6046c006407380ae014404c80bb001a008c1a9806d029605bc0bc839902b6114c23283d5021d01b60a581790125015e028809903fa004c14980bb001a086c011835300da015c1b98073029605bc0bc8399014a114c06c83d50122043c02684cd0686132a039c37900ca097c36486a10c521b843288075007a11c202bc379021202c4023c37906ee0b0c1a9804706fa055c0ad82db08c6013c1a08110808f07dc220843f088e01cc09886ed0836072c1bd83db0e160d7c110829b053a015c0c580c503ce011a036c4fd09de01b40a58310808f011c0698723033d01b60fb835302de0c441b981790a3e135c092810f07f605cc0f481ef06fa0b14110405183fa004c14980bb001a086c011837906a60cf419d8117015209bc139827103920f74028813b02da0a5c0b782f706ee0b4c16d837d06fe110427e84ef091604c40e6405183fa008c1bc80bb00260a4c19d811704de09cc1ee805100ce09c41c7800d043601b40b78091005a033c14e8429084e04c4376870b019213f2036c21b06f2052c1bb806d0626055c25c84c900d60992036c3dd04360d4c16982db01f20df2028c06700a2097c32840138176003401181fd043604a4009828f06d60dbc1968151003e111c0e5829b02ae01aa009c023043600340fe8129075a02ec196806d0026035c139836c81af004c1b5836f003e111c0e5833b014a045c137829d00ce033c0ab815b0122118a009c36b06de007c220812702de0e740098157065e0f541a98339097212cc0fd8263024a059420981b505ea040406b84c2824f0eb41b5836f024d04a61b7821b046e02c2093c01f01f3111c0e582f080db0eb41b7836b0176003401181fd065a0cf410d806d01f2029c09383bf04fa0f7427181f109c1049e11e801f088e072c14e80cf062d03e6036836f06d602ec006821b004607f419d814305f609bc138826707ba007c22084470262072c14d80f9016200c41bd83db00ae11f40e981d10c6d02ee006821b004607f414080bb06d60dbc0938129046e0a0c00f84410262055c25d804f096e09bc0a1833b04de045c049c0a501b2016c12a809282870eb419683be82530dbc058412786de046e0ab815b08c5043e0928166803f007c1fe40bb83fa02ec0fe83650502003401183790676086c11b828902ae056c264830106e6052c28f8179005a095406481c504ea111c10840c98436097c277837b009a015c04880d9091502ee1b28281001a) (ReplayFast.packedGroup 6 0x600d80fd01b2002400c82db000201640084001843608f401d8447039611040988203009201340658067000101261bd84f90616124a01dc0f7076a0df40be835909f9002606480890012009e275830b0921002610d801900360b6c11e80d3004e024c00480cf00e9009e1f080fa8037006c00cc0190a49006e00d802700920d4401d8097000a06cc0d8835503b20a52024c01b01b9009e00d83c301b9006e07880d90436093c04a822f01fe03b4013804d01220cdc00d80490881006e11780f7014e028c00d82e3013d006e149821b098a13ac13a801b09f1029e05480cc8147145c1718526812303b402080490882028a024c131018e0dec062404181da0124087804901c5009e07f80ed012a016406c821b049e08bc384809101aa029c0678349067a013c0208107004e0a8c14e82a903d60d940d7811704e20662083c0ed0856041c0b980490a1e0844087404985be0122087c0ed0a25009e1d6802680cf0eb4006821b004e019a06ec0dd07da02240084107885605cc083837c8217001413b82fe82130d4c09580fa820f08f40634105890e0c1c24140fb86b60d5c17384c081e3036400880d381a603c407d40c384aa030a081c1470a4904060ac815708c1032612580dc8113091c064808881f7093c1d5809281f311d4239847703ca11c207bc0a706f9019e03380910025010e118804281b3096c06e405981b2016207ac1590989037606e8096817702ec234823308cd03c612282c881cb086c0608281072e0c02045c08b0025038e170850e81c30b8c16e851c81af0c1c18484da81a70034000824f04020022064c05d0115031e273830709d50316249830f09e9016602c8090818709141288012817b04b417940bb847e08ec270403d80be0e1c01e40b780fa198205ac25d049a096400940b18c2605042f740af8156026202bc0570be201ec30140ab827e04f433e409981321b02054c2bd063a08d2047c303011d029e1ac835b0971028e1dc837d06b213da04fc30b092d025612a803b80ba025200ac03b0582005204dc141074902660a086908127093c04b40538992149c294851705c6014a045c00d07890216076810a808f0ecc023403b83ba09aa007c00f007501fe17583c280f308bc1e54077867603ea039c3b100e501d6140828c808f09e40234073868a0eba00ec01d03ba05c2038c0a3006602f2036c06d0c7e020c2fa406d80ee01f42f1405b80b6199c03e860a80b7021c03d85f8806300c402d4045871201fc0468084803b011400e405b80b6182403e866480b702341944057810e01f432f4055865a0cd40a740538cd2014c35740518386040a027c33d02c5012e03d8604808f036c157404387ba13ea01fc32d066608a201ec27d020d00ee01f801c806f0c8c1348324806b079c070818b01e900c603d8087011617da016c13d0cd5007e07682a6802300b40088525005a004400cc30b093500460008019005a00c40088013001a086c0ab8359046e05f412a8097098a033c00f844703960a8c0f5806b032606b2018c4fb02ae05f425c4011805a00640098001001a086c118817d00220d640ab84b7009e071422384c5003f0df400f82db05c60f1c25f401182fa13b408f84c706f6048c20c81cf002100b600982070001009e0678181026e0a7200cc4ad06161232009c001002600640be849c80330004009846102b21c3c257401382fa046c00981550e1e11d2009c70f098d000e11583148003004c0018001045e0a4c006821b003200b40ad8359043608bc018814b068e009c1e08476804f05bc10d822f05120dfc16d82d50782009c238403182ae0d9c08d84c90122033c14e842b084e05cc376837d003e0e5416d820c805b12c41448135005a0d1c24e815907260f0423040198026000c0008293001a086c00c84b1051204d402684b10686128c117802d068e015424e402d85120dfc16d82d509560794256401982b6055c026835904360de4117801908ee13240a78121005a0954064402d883207140e7844702660df407482db01fd00660ad815700320096262830b091d0066144804d045e052c1a3816f06860dfc16d82d5003202a412a8472803308bc0f2847104aa13a2009c003000208bc27e84a502ae12e40a584f902de07941eb84f68007000400184fb0026094c12e80648027000c27d80010026097423440138006129400981550971004e1d480808007086c00184af09620a24060400380060554012800300020a4c006821b002605a400c8077010617e2009c293043603041b283670436030414480710102037c139801307f6105408a825309dd009600180710002086c032802504a605a2012c003009a003410d80c1003312bc00c802382aa131a00cc4af0a52052c0a7816f0242041422983ef002304cc07480ff05da002a001c0010526003410d80030022013400c80c10a5212bc01184c70296053c0b78349025e04141a184d508a613b403683d500b6082408b810f0912026c2814023809a008c12a84ec804714a400dc26d068500660018001043609740b440138296053c0b78349025e045c26b8099021d00460018001045e0a4c10d8091019e00442948169053a109c376810502de09b401a401184ba0002001c01904350006149800d0436000404a80030022004c00cc47506020302009c2390711004638284fa8007)) (q (ReplayFast.packedGroup 6 0xebc19e83048007000c0008005016a00041d8824300fe0312001c00102d6000c1298000800700040018007816a05aa001c213000e00041d8834b079e000c060800500120e14005808100c6003c1b2817f04e60b1c038400f8e1e0002005c21b00020304141828105ca0394235813902ee0c840d481ab05d2076c0144009843600040608289000e002c004870f01c9002e00083cf0e1e1322004c00104360304144821300d21c3c00080c105ca147c177807f04ea0c9428b818105ba02ac10a400380020964001400785760002002c16b0001000e0ba8001800a000c01c800b0332000400380650012006417e8015001e02f40868051011d003e0008039000e019400880fd0296003c0098003006206941e4800905fa086c0c483ad00160a4402d829900a60a1428181590975001600480030072002c0cc827f0002001c07380050306005c009801101fa000401c800700ca052c0c4800f075a00c4192803706e2097a00cc009000600e4005819904fe000400380e7000a060a00bc0030072002c0cc8001000e042c0324015800200e400380650026002c23780310a2a097c1f08159097d004e00480030072002c0cc827f0002001c07380050529004600480030072002c0cc827f0002001c073800501fe006c0d482950061002e0008039000e019407682ed01fd001e008800b000e000c01c800900020014040847508c2004c0cc827f0236060c0a5401380720004005808108ce00440018009032a00cc15f8079003d00460058007000600e400480050e120c6c0658081033203f413f8183001d002e0018039001200140c3800b06360b5c0cc400b8012036c10d81810296001c001800b05da06540fa81b3045e008c00f400b8012000c01c8005033209fc14a4007800600240008351069a03bc00380db01fe004c0d4803e800f0d44000808100aa009c23a40038036001c005800301fa183c03e866a8007006c005803b0012036c0c38003000a0b5c18a400b801600440ac80188023000c042801102960a9c19b818101fa040c02085fb010e19a2008c003010a00aa005c0030282002c01c800108ea118c0be834707c202ec017400b8282000c042800b005603fc0a583370302040c0208024801703f4153802a800f000c1a880390012000400280e901fe0ebc06580a1054e0b6c1a4833d021a006c0058011035600f410d825f042608b4140802d019e060404e80b3002a001c0a084c702120a32003c01d000e005c34486830042195a003c68b000e008432c401d8d0e1a040108654802f077400b818b04d6007420585ef076e03ca00ac03500fa19dc33a862f0cde005433940358c32177430a86170c2200560898014805b000c07483af00720044000803d04be08b410980ff0356006c050810d00ae0f24021803b006a00b404380b6807700ec043807d0cb9010e07480ff05ce011400b80470316010c00e861c808f1a7403e86248087005c0c581dd04d6007420583b70085011619281c107c5010e07980430bfa07042f74043828201ec0378600807b000c004800504f20bfa01dc5ed00f617fa016c04b0be5004600180e9003600240658351000a02e4018400b8072002411782290062036c0214003802208bc00f800305da03f4000803900ca02040c0814b005a002c080849d097e03ac247402d800200e403280810302052c01684c702b61272016c09b005a19b2001c011045e000401c8065001203fc077801f0102061c06d8002803f000400f84748023000401c8065008a004201cc009000200141a7827d007600e401e80c3002606b415280468077064c0cb800904fa000401d80c301de03fc0d3808b07660ac201dc033001209f402f8709019602fc15f80fd0302086c0fa800f004701b403581590339003e0008475001e02bc231401f8202118c0be8347005d00260008011003e0024000803b00c609141f2822700620cf406f82ad075e03f40d9401f80020184011801e80770114040824901bd008e00480010046118408d817d00ee0d1c1ba802f045e08a2011c00100c2056c000810101020ea424e40098012008c01d80490616056c2464049804600040048061007602040c0814b01e900ee011800100120184009802702fa01dc1a3802f045e046405d402f829605bc00080f906e60b64198831305b60fa2013c11b08c1008e000800900c2007e257800108ea02040c0814b0045002600080090e120c6c06580d501fa013c00f84750a4a13ec2638515010201a4070818101561a4200fc009019603f406a804f06361c240008041004e060400f80ab0057131418384be804f00040408010803f0264310864b0106118a004c009003e040c004814b02f2029415380fd030205bc03b833702fa007c00080630082009c117803107e600a606b8472804f00bc00080f9020a00941958669015a18c2012c07d00f61832004c00900370004008c4730616117a007c00108e60b6c17180ff01da11ba004c00902b20092004c00108ea126c24484fb098e01a40008063040600bc0088087011a006c01d80310c5a082c015800f004e0ef40de8029001100ee000818101be0944346813d0cf1006e34c801b0cc1009e02b86950037094406f40118bda04f40588181006217ac12880d1043500260c5819080030364004801b01fa000401380cb0021009e013805d0021) (ReplayFast.packedGroup 1 0x40018005000e09640394007800e0002002c0010762001400680b50701001600080030762))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13062 : (runProg 5 (evenMask 217) (s13062,get4 s13062 0) p13062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h88 h94 h96 h100 h103
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R (R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87) u103 103)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have good : Claims4 f s13062 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2121 121),Z3620,(R Z6781 u68 68)⟩,⟨(R u28 Z558 28),Z2401,(R u67 Z4086 67),(R Z7230 u75 75)⟩,⟨Z1023,(R u62 (R u54 Z2774 54) 62),(R u67 Z4634 67),Z1023⟩,⟨(R u96 (R u88 Z1640 88) 96),(R Z3120 u92 92),Z6272,(R u96 (R u88 Z1640 88) 96)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z2210,Z3722,(R Z6854 u68 68)⟩,⟨Z625,(R Z2479 u64 64),(R u67 Z4270 67),(R Z7287 u75 75)⟩,⟨Z1235,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R u67 Z4710 67) u120 120),Z1235⟩,⟨(R (R Z1790 u3 3) u36 36),Z3257,(R Z6428 u83 83),(R (R Z1790 u3 3) u36 36)⟩⟩,⟨⟨(R u7 Z338 7),Z2261,Z3859,(R Z7049 u75 75)⟩,⟨(R u7 Z707 7),(R Z2611 u118 118),(R u67 Z4350 67),(R Z7603 u83 83)⟩,⟨(R u28 Z1349 28),(R u121 Z2959 121),Z5504,(R u28 Z1349 28)⟩,⟨Z1897,Z3355,(R Z6632 u99 99),Z1897⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z2310,(R u67 Z3986 67),(R (R Z7195 u75 75) u99 99)⟩,⟨(R u1 Z814 1),Z2671,(R u67 Z4554 67),(R Z7827 u99 99)⟩,⟨Z1447,(R u57 Z3034 57),(R Z6008 u68 68),Z1447⟩,⟨(R u7 Z1990 7),Z3471,(R Z6733 u68 68),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2175,Z3645,(R Z6789 u68 68)⟩,⟨Z564,Z2407,(R u67 Z4114 67),(R (R Z7258 u75 75) u99 99)⟩,⟨Z1047,(R u62 (R u54 Z2786 54) 62),(R (R u67 Z4662 67) u120 120),Z1047⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u126 (R u121 Z3156 121) 126),Z6292,(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩⟩,⟨⟨Z264,(R (R Z2239 u75 75) u99 99),Z3759,(R Z6878 u68 68)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2487,(R u67 Z4290 67),(R Z7291 u75 75)⟩,⟨(R u57 Z1250 57),(R u57 Z2945 57),(R u67 Z4730 67),(R u57 Z1250 57)⟩,⟨(R u100 Z1858 100),(R u126 Z3291 126),Z6460,(R u100 Z1858 100)⟩⟩,⟨⟨(R u1 Z389 1),(R u100 Z2273 100),Z3866,Z7113⟩,⟨(R u7 Z719 7),Z2620,(R u67 Z4366 67),(R Z7627 u83 83)⟩,⟨Z1367,(R u121 Z2963 121),Z5565,Z1367⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3384,(R Z6652 u99 99),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩⟩,⟨⟨Z503,Z2342,(R u67 Z4014 67),(R Z7200 u75 75)⟩,⟨Z864,(R u100 Z2706 100),(R u67 Z4570 67),Z7847⟩,⟨(R (R Z1472 u30 30) u61 61),(R u121 Z3048 121),Z6068,(R (R Z1472 u30 30) u61 61)⟩,⟨(R u7 Z1997 7),Z3503,(R (R Z6748 u68 68) u75 75),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2187,Z3707,(R (R Z6806 u68 68) u83 83)⟩,⟨(R (R (R Z593 u68 68) u75 75) u92 92),(R (R Z2451 u79 79) u103 103),(R (R u67 Z4214 67) u86 86),(R Z7263 u75 75)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u62 (R u54 Z2792 54) 62),(R u67 Z4678 67),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R Z1734 u36 36),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z6324 u99 99),(R Z1734 u36 36)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z2243,Z3823,(R Z6915 u75 75)⟩,⟨(R (R Z678 u30 30) u46 46),Z2506,(R u67 Z4310 67),Z7429⟩,⟨(R u28 Z1302 28),(R u121 Z2951 121),(R Z5231 u86 86),(R u28 Z1302 28)⟩,⟨(R u100 (R (R Z1868 u68 68) u99 99) 100),(R u126 (R u96 Z3303 96) 126),Z6484,(R u100 (R (R Z1868 u68 68) u99 99) 100)⟩⟩,⟨⟨Z452,(R u100 Z2279 100),Z3881,Z7167⟩,⟨Z771,Z2632,(R u67 Z4402 67),Z7662⟩,⟨(R (R (R Z1392 u75 75) u83 83) u92 92),(R u126 (R u121 Z2998 121) 126),Z5583,(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,⟨Z1925,Z3422,Z6672,Z1925⟩⟩,⟨⟨Z546,(R u126 Z2382 126),(R u67 Z4030 67),(R (R Z7218 u75 75) u83 83)⟩,⟨Z935,(R u54 Z2723 54),(R u67 Z4590 67),Z935⟩,⟨Z1566,(R u121 Z3058 121),Z6108,Z1566⟩,⟨(R Z2055 u36 36),Z3570,(R (R Z6756 u68 68) u75 75),(R Z2055 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z2198,Z3715,(R (R Z6813 u68 68) u83 83)⟩,⟨Z599,Z2463,(R (R u67 Z4234 67) u86 86),(R (R Z7274 u75 75) u99 99)⟩,⟨(R u7 Z1145 7),Z2832,(R u67 Z4694 67),(R u7 Z1145 7)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z3234 u61 61) u64 64),Z6348,(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u7 Z314 7),Z2249,Z3840,Z7031⟩,⟨Z691,(R u57 Z2522 57),(R u67 Z4334 67),(R Z7573 u83 83)⟩,⟨(R (R Z1340 u92 92) u94 94),(R u121 Z2955 121),Z5427,(R (R Z1340 u92 92) u94 94)⟩,⟨Z1885,Z3339,Z6584,Z1885⟩⟩,⟨⟨Z478,(R u100 Z2285 100),(R u67 Z3911 67),(R Z7183 u75 75)⟩,⟨(R u96 Z796 96),(R (R Z2665 u83 83) u99 99),(R u67 Z4518 67),Z7679⟩,⟨(R u28 Z1404 28),(R u57 Z3021 57),(R Z5968 u68 68),(R u28 Z1404 28)⟩,⟨Z1961,Z3428,Z6708,Z1961⟩⟩,⟨⟨Z551,(R u126 Z2390 126),(R u67 Z4058 67),(R (R Z7223 u75 75) u83 83)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z2767 u118 118),(R (R u67 Z4610 67) u120 120),(R (R Z942 u3 3) u20 20)⟩,⟨(R u96 Z1580 96),Z3071,(R Z6244 u83 83),(R u96 Z1580 96)⟩,⟨(R u57 Z2089 57),Z3591,(R (R Z6761 u68 68) u75 75),(R u57 Z2089 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2136,Z3633,(R Z6785 u68 68)⟩,⟨(R u28 Z560 28),Z2402,(R u67 Z4098 67),(R (R Z7231 u75 75) u99 99)⟩,⟨Z1025,(R u62 (R u54 Z2777 54) 62),(R u67 Z4642 67),Z1025⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z3123 u92 92),Z6280,(R u96 (R u88 Z1641 88) 96)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2212,Z3735,(R (R Z6866 u68 68) u99 99)⟩,⟨Z635,(R (R Z2480 u46 46) u64 64),(R u67 Z4274 67),(R Z7288 u75 75)⟩,⟨(R u57 Z1239 57),(R (R (R Z2875 u87 87) u103 103) u120 120),(R u67 Z4714 67),(R u57 Z1239 57)⟩,⟨(R Z1791 u3 3),Z3258,(R Z6432 u83 83),(R Z1791 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),Z2269,Z3860,(R Z7050 u75 75)⟩,⟨(R u7 Z710 7),Z2613,(R u67 Z4354 67),(R (R Z7614 u83 83) u99 99)⟩,⟨Z1352,(R u121 Z2960 121),Z5505,Z1352⟩,⟨Z1905,Z3357,(R Z6636 u99 99),Z1905⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z2316 u46 46) u61 61),(R u67 Z3990 67),(R Z7197 u75 75)⟩,⟨(R u1 Z823 1),Z2677,(R u67 Z4558 67),(R Z7830 u99 99)⟩,⟨Z1461,(R u121 Z3045 121),(R Z6020 u68 68),Z1461⟩,⟨(R u7 Z1993 7),Z3472,(R Z6743 u68 68),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2177,Z3649,(R Z6790 u68 68)⟩,⟨(R u28 Z565 28),Z2408,(R u67 Z4118 67),(R Z7260 u75 75)⟩,⟨Z1049,(R u62 (R u54 Z2787 54) 62),(R u67 Z4666 67),Z1049⟩,⟨(R u1 Z1663 1),(R u126 (R u121 Z3157 121) 126),(R Z6300 u83 83),(R u1 Z1663 1)⟩⟩,⟨⟨Z267,(R (R Z2240 u75 75) u99 99),Z3760,(R Z6881 u68 68)⟩,⟨Z652,Z2488,(R u67 Z4294 67),(R Z7292 u75 75)⟩,⟨(R u121 Z1265 121),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4809,(R u121 Z1265 121)⟩,⟨(R u100 Z1861 100),(R u126 Z3293 126),(R Z6468 u99 99),(R u100 Z1861 100)⟩⟩,⟨⟨(R u1 Z398 1),Z2275,Z3868,Z7143⟩,⟨(R u7 Z720 7),Z2623,(R u67 Z4382 67),(R Z7630 u83 83)⟩,⟨(R (R (R Z1388 u75 75) u83 83) u92 92),(R u126 (R u121 Z2992 121) 126),Z5577,(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,⟨(R (R Z1921 u69 69) u103 103),Z3385,Z6656,(R (R Z1921 u69 69) u103 103)⟩⟩,⟨⟨Z509,Z2344,(R u67 Z4018 67),(R (R Z7202 u75 75) u83 83)⟩,⟨Z882,(R u84 Z2707 84),(R (R u67 Z4578 67) u120 120),Z7852⟩,⟨(R Z1496 u94 94),(R u121 Z3055 121),(R Z6076 u99 99),(R Z1496 u94 94)⟩,⟨Z2030,Z3505,(R (R Z6749 u68 68) u75 75),Z2030⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2189,Z3708,(R (R Z6809 u68 68) u83 83)⟩,⟨(R (R Z594 u68 68) u75 75),(R (R Z2452 u79 79) u103 103),(R (R u67 Z4218 67) u86 86),(R Z7264 u75 75)⟩,⟨Z1082,Z2825,(R (R u67 Z4682 67) u120 120),Z1082⟩,⟨(R u100 Z1749 100),Z3231,Z6328,(R u100 Z1749 100)⟩⟩,⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z2245,Z3833,(R (R Z6964 u83 83) u99 99)⟩,⟨Z679,(R u57 Z2509 57),(R u67 Z4314 67),Z7459⟩,⟨(R (R Z1313 u30 30) u58 58),(R u121 Z2952 121),(R Z5309 u86 86),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u100 (R (R Z1869 u68 68) u99 99) 100),(R u126 (R u96 Z3306 96) 126),Z6492,(R u100 (R (R Z1869 u68 68) u99 99) 100)⟩⟩,⟨⟨Z453,(R u100 Z2282 100),Z3882,(R Z7173 u75 75)⟩,⟨(R Z779 u32 32),(R (R Z2662 u83 83) u99 99),(R u67 Z4406 67),(R Z7668 u99 99)⟩,⟨(R (R Z1393 u75 75) u83 83),Z3018,Z5828,(R (R Z1393 u75 75) u83 83)⟩,⟨Z1937,Z3424,Z6680,Z1937⟩⟩,⟨⟨Z547,(R u126 Z2384 126),(R (R u67 Z4038 67) u120 120),(R (R Z7219 u75 75) u83 83)⟩,⟨(R (R Z938 u3 3) u20 20),Z2735,(R u67 Z4594 67),(R (R Z938 u3 3) u20 20)⟩,⟨Z1569,(R u121 Z3059 121),(R Z6172 u75 75),Z1569⟩,⟨(R u100 Z2067 100),Z3579,(R (R (R Z6757 u68 68) u75 75) u99 99),(R u100 Z2067 100)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z2200,Z3716,(R (R Z6815 u68 68) u83 83)⟩,⟨Z609,(R (R Z2475 u46 46) u64 64),(R (R u67 Z4246 67) u86 86),(R (R Z7275 u75 75) u99 99)⟩,⟨(R u7 Z1146 7),Z2836,(R (R u67 Z4698 67) u120 120),(R u7 Z1146 7)⟩,⟨Z1779,Z3254,(R Z6404 u83 83),Z1779⟩⟩,⟨⟨(R u7 Z316 7),Z2252,Z3841,(R Z7038 u75 75)⟩,⟨Z696,(R u121 Z2535 121),(R u67 Z4338 67),(R (R Z7598 u83 83) u99 99)⟩,⟨Z1341,(R u121 Z2956 121),(R Z5428 u120 120),Z1341⟩,⟨Z1888,Z3351,Z6592,Z1888⟩⟩,⟨⟨Z479,(R u100 Z2286 100),(R u67 Z3967 67),(R Z7185 u75 75)⟩,⟨(R u96 Z800 96),Z2666,(R u67 Z4530 67),Z7680⟩,⟨(R u28 Z1410 28),(R u57 Z3022 57),(R (R Z5980 u68 68) u83 83),(R u28 Z1410 28)⟩,⟨(R Z1971 u118 118),Z3443,Z6712,(R Z1971 u118 118)⟩⟩,⟨⟨(R u28 Z552 28),(R u126 Z2391 126),(R u67 Z4062 67),(R (R Z7224 u75 75) u83 83)⟩,⟨(R Z943 u3 3),(R Z2769 u118 118),(R u67 Z4614 67),(R Z943 u3 3)⟩,⟨(R u96 Z1583 96),(R u28 Z3091 28),Z6248,(R u96 Z1583 96)⟩,⟨(R u57 Z2095 57),Z3593,(R (R Z6762 u68 68) u75 75),(R u57 Z2095 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2157 u46 46) u58 58),Z3642,(R (R Z6786 u68 68) u99 99)⟩,⟨(R u28 Z562 28),Z2404,(R u67 Z4102 67),(R Z7233 u75 75)⟩,⟨Z1032,(R u62 (R u54 Z2781 54) 62),(R u67 Z4646 67),Z1032⟩,⟨(R u96 Z1642 96),(R u126 (R u121 Z3151 121) 126),Z6284,(R u96 Z1642 96)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2213,Z3756,(R (R Z6868 u68 68) u99 99)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z2482,(R u67 Z4278 67),(R Z7289 u75 75)⟩,⟨(R u57 Z1242 57),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R u67 Z4722 67) u120 120),(R u57 Z1242 57)⟩,⟨(R u100 Z1855 100),Z3260,(R Z6440 u83 83),(R u100 Z1855 100)⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z2270 100),Z3861,(R (R Z7100 u83 83) u99 99)⟩,⟨(R u7 Z713 7),Z2616,(R (R u67 Z4358 67) u120 120),(R (R Z7615 u83 83) u99 99)⟩,⟨Z1355,(R u121 Z2961 121),Z5561,Z1355⟩,⟨(R (R Z1918 u97 97) u103 103),Z3373,(R Z6640 u99 99),(R (R Z1918 u97 97) u103 103)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z2318 u46 46) u61 61),(R u67 Z3994 67),(R Z7198 u75 75)⟩,⟨(R u1 Z825 1),(R u100 Z2700 100),(R u67 Z4562 67),(R Z7831 u99 99)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u121 Z3046 121),Z6040,(R (R Z1469 u30 30) u61 61)⟩,⟨(R u7 Z1995 7),Z3498,(R Z6744 u68 68),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u3 3),Z2183,Z3663,(R Z6791 u68 68)⟩,⟨(R u28 Z566 28),Z2433,(R (R u67 Z4190 67) u86 86),(R Z7261 u75 75)⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u87 87),(R u62 (R u54 Z2789 54) 62),(R u67 Z4670 67),(R (R (R (R Z1070 u69 69) u81 81) u86 86) u87 87)⟩,⟨(R u1 Z1672 1),(R u126 Z3195 126),Z6304,(R u1 Z1672 1)⟩⟩,⟨⟨Z270,(R (R Z2241 u75 75) u99 99),Z3762,(R Z6902 u75 75)⟩,⟨Z654,Z2489,(R (R u67 Z4302 67) u120 120),Z7392⟩,⟨(R u121 Z1268 121),(R u121 Z2949 121),(R Z5218 u86 86),(R u121 Z1268 121)⟩,⟨(R u100 (R (R Z1866 u68 68) u99 99) 100),(R u126 (R u96 Z3294 96) 126),Z6472,(R u100 (R (R Z1866 u68 68) u99 99) 100)⟩⟩,⟨⟨Z440,(R u100 Z2276 100),Z3875,Z7149⟩,⟨(R u7 Z722 7),Z2625,(R u67 Z4386 67),(R Z7631 u83 83)⟩,⟨(R (R Z1389 u83 83) u92 92),(R u126 (R u121 Z2996 121) 126),(R Z5578 u120 120),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),Z3386,Z6660,(R (R (R Z1923 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R Z514 u3 3),Z2347,(R u67 Z4022 67),(R Z7206 u75 75)⟩,⟨(R u84 Z905 84),(R u100 (R u84 Z2708 84) 100),(R u67 Z4582 67),(R u84 Z905 84)⟩,⟨(R Z1498 u94 94),(R u121 Z3056 121),Z6084,(R Z1498 u94 94)⟩,⟨Z2044,Z3519,(R (R (R Z6751 u68 68) u75 75) u83 83),Z2044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2194,Z3710,(R (R Z6810 u68 68) u83 83)⟩,⟨(R (R (R Z596 u68 68) u75 75) u92 92),(R (R Z2453 u79 79) u103 103),(R (R u67 Z4226 67) u86 86),(R Z7268 u75 75)⟩,⟨(R u7 Z1141 7),Z2827,(R u67 Z4686 67),(R u7 Z1141 7)⟩,⟨(R u100 Z1750 100),(R (R Z3232 u61 61) u64 64),Z6332,(R u100 Z1750 100)⟩⟩,⟨⟨(R u7 Z304 7),Z2246,Z3835,Z6977⟩,⟨Z683,(R u57 Z2518 57),(R u67 Z4326 67),Z7483⟩,⟨(R (R Z1336 u92 92) u94 94),(R u121 Z2953 121),Z5323,(R (R Z1336 u92 92) u94 94)⟩,⟨Z1871,Z3319,(R Z6576 u99 99),Z1871⟩⟩,⟨⟨Z456,(R u100 Z2283 100),Z3883,(R Z7180 u75 75)⟩,⟨Z780,(R (R Z2663 u83 83) u99 99),(R u67 Z4414 67),(R Z7670 u99 99)⟩,⟨(R u28 Z1397 28),(R u57 Z3019 57),Z5831,(R u28 Z1397 28)⟩,⟨Z1954,Z3425,Z6688,Z1954⟩⟩,⟨⟨Z548,(R u126 Z2386 126),(R u67 Z4042 67),(R (R (R Z7220 u75 75) u83 83) u99 99)⟩,⟨(R (R Z940 u3 3) u20 20),Z2738,(R u67 Z4598 67),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1574 u32 32),(R u121 Z3060 121),(R Z6216 u75 75),(R Z1574 u32 32)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z3581,(R (R Z6759 u68 68) u75 75),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z2204,Z3718,(R (R Z6817 u68 68) u83 83)⟩,⟨Z615,(R (R Z2477 u46 46) u64 64),(R u67 Z4254 67),(R (R Z7277 u75 75) u99 99)⟩,⟨(R u7 Z1148 7),Z2862,(R u67 Z4702 67),(R u7 Z1148 7)⟩,⟨(R (R Z1787 u3 3) u36 36),Z3255,(R Z6416 u83 83),(R (R Z1787 u3 3) u36 36)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z2254,Z3854,(R Z7044 u75 75)⟩,⟨(R Z702 u94 94),(R u121 Z2544 121),(R u67 Z4342 67),(R Z7601 u83 83)⟩,⟨(R u28 Z1346 28),(R u121 Z2957 121),Z5495,(R u28 Z1346 28)⟩,⟨Z1893,Z3352,Z6600,Z1893⟩⟩,⟨⟨Z482,(R u100 Z2288 100),(R u67 Z3974 67),(R (R Z7189 u75 75) u83 83)⟩,⟨(R u96 Z803 96),Z2667,(R u67 Z4534 67),Z7681⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R u57 Z3030 57),(R Z5984 u68 68),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u7 Z1984 7),Z3452,(R (R Z6718 u68 68) u83 83),(R u7 Z1984 7)⟩⟩,⟨⟨(R u28 Z554 28),(R u126 Z2393 126),(R u67 Z4078 67),(R (R Z7225 u75 75) u83 83)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z2770 u118 118),(R u67 Z4618 67),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u96 Z1586 96),(R (R Z3092 u58 58) u64 64),Z6260,(R u96 Z1586 96)⟩,⟨(R u121 Z2112 121),Z3609,(R (R Z6763 u68 68) u75 75),(R u121 Z2112 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2159 u46 46) u58 58),Z3644,(R Z6788 u68 68)⟩,⟨(R u28 Z563 28),Z2406,(R (R u67 Z4110 67) u120 120),(R Z7257 u75 75)⟩,⟨Z1044,(R u62 (R u54 Z2783 54) 62),(R u67 Z4654 67),Z1044⟩,⟨(R u96 (R u88 Z1652 88) 96),(R u126 (R u121 Z3155 121) 126),Z6288,(R u96 (R u88 Z1652 88) 96)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2237 u75 75) u99 99),Z3758,(R Z6875 u68 68)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2485,(R u67 Z4282 67),(R Z7290 u75 75)⟩,⟨(R u57 Z1248 57),(R u57 Z2939 57),(R (R u67 Z4726 67) u120 120),(R u57 Z1248 57)⟩,⟨(R u100 Z1856 100),Z3261,(R Z6448 u83 83),(R u100 Z1856 100)⟩⟩,⟨⟨(R u7 Z343 7),Z2272,Z3863,(R Z7106 u83 83)⟩,⟨(R u7 Z716 7),Z2619,(R u67 Z4362 67),(R (R Z7617 u83 83) u99 99)⟩,⟨Z1358,(R u121 Z2962 121),Z5562,Z1358⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3382,(R Z6644 u99 99),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z2330,(R u67 Z4010 67),(R Z7199 u75 75)⟩,⟨(R u1 Z827 1),(R u100 (R u84 Z2702 84) 100),(R u67 Z4566 67),Z7837⟩,⟨(R (R Z1470 u30 30) u61 61),(R u121 Z3047 121),Z6044,(R (R Z1470 u30 30) u61 61)⟩,⟨(R u7 Z1996 7),Z3501,(R Z6745 u68 68),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2185,Z3689,(R (R Z6793 u68 68) u83 83)⟩,⟨Z585,(R (R Z2449 u79 79) u103 103),(R (R u67 Z4194 67) u86 86),(R Z7262 u75 75)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),(R u62 (R u54 Z2790 54) 62),(R u67 Z4674 67),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨Z1712,(R u126 Z3202 126),Z6316,Z1712⟩⟩,⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z2242,Z3763,(R (R Z6904 u75 75) u83 83)⟩,⟨(R (R Z675 u30 30) u46 46),Z2503,(R u67 Z4306 67),(R Z7421 u83 83)⟩,⟨(R u121 Z1274 121),(R u121 Z2950 121),(R (R Z5219 u86 86) u120 120),(R u121 Z1274 121)⟩,⟨(R u100 (R (R Z1867 u68 68) u99 99) 100),(R u126 Z3302 126),Z6476,(R u100 (R (R Z1867 u68 68) u99 99) 100)⟩⟩,⟨⟨Z447,(R u100 Z2277 100),Z3880,(R Z7155 u99 99)⟩,⟨Z758,Z2629,(R u67 Z4390 67),Z7655⟩,⟨(R (R (R Z1391 u75 75) u83 83) u92 92),(R u126 (R u121 Z2997 121) 126),Z5580,(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,⟨Z1924,Z3388,Z6664,Z1924⟩⟩,⟨⟨(R Z519 u3 3),(R u126 Z2380 126),(R u67 Z4026 67),(R (R Z7215 u75 75) u83 83)⟩,⟨(R (R (R Z915 u66 66) u81 81) u86 86),(R u100 (R u84 Z2712 84) 100),(R u67 Z4586 67),(R (R (R Z915 u66 66) u81 81) u86 86)⟩,⟨Z1553,(R u121 Z3057 121),Z6092,Z1553⟩,⟨(R Z2052 u36 36),Z3564,(R (R Z6755 u68 68) u75 75),(R Z2052 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2196,Z3713,(R (R (R Z6811 u68 68) u83 83) u99 99)⟩,⟨(R (R (R Z597 u68 68) u75 75) u92 92),Z2454,(R (R u67 Z4230 67) u86 86),(R (R Z7273 u75 75) u99 99)⟩,⟨(R u7 Z1143 7),Z2830,(R u67 Z4690 67),(R u7 Z1143 7)⟩,⟨(R u100 Z1752 100),(R (R Z3233 u61 61) u64 64),Z6340,(R u100 Z1752 100)⟩⟩,⟨⟨(R u7 Z305 7),Z2248,Z3837,Z7024⟩,⟨Z689,(R u57 Z2521 57),(R u67 Z4330 67),(R Z7492 u83 83)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u121 Z2954 121),Z5423,(R (R Z1337 u92 92) u94 94)⟩,⟨Z1879,Z3326,Z6580,Z1879⟩⟩,⟨⟨Z459,Z2284,Z3885,(R (R Z7181 u75 75) u99 99)⟩,⟨(R Z783 u32 32),(R (R Z2664 u83 83) u99 99),(R u67 Z4418 67),Z7678⟩,⟨(R u28 Z1398 28),(R u57 Z3020 57),(R (R Z5964 u68 68) u75 75),(R u28 Z1398 28)⟩,⟨Z1957,Z3427,Z6700,Z1957⟩⟩,⟨⟨(R u28 Z549 28),(R u126 Z2388 126),(R u67 Z4046 67),(R (R Z7222 u75 75) u83 83)⟩,⟨(R (R Z941 u3 3) u20 20),Z2761,(R u67 Z4602 67),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1577 u32 32),Z3069,Z6240,(R Z1577 u32 32)⟩,⟨(R u57 Z2086 57),Z3585,(R (R Z6760 u68 68) u75 75),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z2207,Z3719,(R Z6824 u68 68)⟩,⟨Z620,(R (R Z2478 u46 46) u64 64),(R u67 Z4258 67),(R Z7284 u75 75)⟩,⟨(R u7 Z1149 7),(R (R Z2872 u103 103) u120 120),(R u67 Z4706 67),(R u7 Z1149 7)⟩,⟨(R (R Z1788 u3 3) u36 36),Z3256,(R (R Z6424 u83 83) u99 99),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨(R u7 Z335 7),Z2258,Z3858,(R Z7048 u75 75)⟩,⟨(R Z704 u94 94),(R Z2607 u118 118),(R u67 Z4346 67),(R Z7602 u83 83)⟩,⟨(R u28 Z1347 28),(R u121 Z2958 121),(R Z5503 u120 120),(R u28 Z1347 28)⟩,⟨Z1894,Z3353,Z6628,Z1894⟩⟩,⟨⟨Z485,Z2291,(R (R u67 Z3982 67) u86 86),(R Z7194 u75 75)⟩,⟨(R (R Z806 u72 72) u79 79),Z2668,(R u67 Z4546 67),Z7682⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R u57 Z3031 57),(R Z5996 u68 68),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u7 Z1987 7),Z3469,(R (R Z6731 u68 68) u75 75),(R u7 Z1987 7)⟩⟩,⟨⟨(R u28 Z556 28),(R u126 Z2394 126),(R u67 Z4082 67),(R (R Z7226 u75 75) u83 83)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u83 83) 84) u92 92),Z2771,(R u67 Z4630 67),(R (R u84 (R (R Z1020 u68 68) u83 83) 84) u92 92)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z3119 u92 92),(R Z6268 u99 99),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u121 Z2115 121),Z3610,(R (R Z6780 u68 68) u83 83),(R u121 Z2115 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13062 ok13062)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s31116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 8633886957998994522136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819292319) (lf 1053947873035190336) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 1071957875511640072) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1138699) (lf 83571944325144) (lf 1138699) (lf 1138699)) (node (lf 1515697) (lf 810742496564248620) (lf 1515697) (lf 1515697)) (node (lf 14564237449) (lf 1008923971792142422) (lf 14564237449) (lf 14564237449)) (node (lf 679987) (lf 972859988789952534) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 100064618741814) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 7084387492795500675124) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712335) (lf 1103473178103300116) (lf 1712335) (lf 1712335)) (node (lf 3383707) (lf 855785095276511268) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454868) (lf 1008926172358901850) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505322647) (lf 8043744286519220420662) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 1103500669249847366) (lf 53332287332377) (lf 53332287332377)) (lf 3211569))) (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 837753101091291160) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620096901296) (lf 8634085138372831739968) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 195719848542244) (lf 7453151215494289850380) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 981879286095626284) (lf 11611021453) (lf 11611021453)) (node (lf 129205167055019) (lf 837764094328520748) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698504387) (lf 119854284439642) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 7969786155846221561878) (lf 8121147479) (lf 8121147479))) (node (node (lf 29138736029715) (lf 102263910432826) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 98962758074420) (lf 3691421747) (lf 3691421747)) (node (lf 102157552558725185994768402) (lf 134702523695130) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3260687) (lf 855785095679164458) (lf 3260687) (lf 3260687))) (node (node (lf 972878684850667656) (lf 123152013983751) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 1008906380142968886) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 8191020976244990836744) (lf 122610245001371) (lf 122610245001371)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 1053925882802634776) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 117655261069396) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 936825693675978764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 98965106884660) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 94564711563308) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766885004) (lf 7517028452) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007229) (lf 747687700647411744) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 105562176798784) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1008905279289163828) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 134702523777060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522841) (lf 936859785516154954) (lf 3522841) (lf 3522841))) (node (node (lf 12684845205) (lf 9329115236) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 1008908577555513402) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 101164196823048) (lf 123710025195727) (lf 123710025195727)) (lf 3342661))) (node (node (node (lf 73735) (lf 810731499300257799) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 1008889886126374936) (lf 11879637157) (lf 11879637157)) (node (lf 14430036163) (lf 8053882964) (lf 14430036163) (lf 14430036163)) (node (lf 62129856897103) (lf 882786895388737556) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957261) (lf 837769595577647158) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1008900881242652716) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 1103486371437723656) (lf 14027448519) (lf 14027448519)) (node (lf 2105569) (lf 972874282441244704) (lf 2105569) (lf 2105569))) (node (node (lf 6715326495144419672198) (lf 9060614228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 864791189650931766) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1103496269726875696) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 4228112407) (lf 774702704428941336) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 8634085135074296856634) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338081) (lf 7453232278088559411208) (lf 6510338081) (lf 6510338081)) (lf 3293521)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 7896026202248525037592) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8265105220901695832128) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 8781623031379431981064) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 819749699241558060) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 810742497772208172) (lf 1400875) (lf 1400875)) (node (lf 1712265) (lf 117655261184086) (lf 1712265) (lf 1712265)) (node (lf 2007251) (lf 7305649325995941199894) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 102263641767994) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 837768493582991412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712273) (lf 1103472078725873686) (lf 1712273) (lf 1712273)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 119853479051275) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 963870383332311094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1103503968992739416) (lf 15101272279) (lf 15101272279)) (lf 3375413))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8043645190834743672856) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 1053947873035321408) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 8781316788803793485836) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 94567328956460) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 837764095402262572) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 119854821326938) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986667575) (lf 972878684648833046) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074117) (lf 105558753935371) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691405347) (lf 98964100251700) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 134701985955872) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 123152148201483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414164371814629418) (lf 100063612010550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 6051207670890045292552) (lf 120410617757850) (lf 120410617757850)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 810742502000967812) (lf 8265105198911463276568) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1459221259480481796) (lf 119853613269076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1071986469458690250) (lf 855785093665898508) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695883) (lf 981883683873701940) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 94566053740588) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 8053981284) (lf 1695823) (lf 1695823)) (node (lf 17248936159) (lf 936838887815544864) (lf 17248936159) (lf 17248936159))) (node (node (lf 47830836387863) (lf 105562445381696) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 1008905280631341108) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1103512761596231716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 1071971072872398928) (lf 3277083) (lf 3277083))) (node (node (lf 12617728148) (lf 9060679782) (lf 12617728148) (lf 12617728148)) (node (lf 1581245) (lf 102262098264122) (lf 1581245) (lf 1581245)) (node (lf 123710025162911) (lf 936823494652723208) (lf 123710025162911) (lf 123710025162911)) (lf 3260743))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 1008889887468552216) (lf 11879637129) (lf 11879637129)) (node (lf 14564253893) (lf 128650377510996) (lf 14564253893) (lf 14564253893)) (node (lf 13503521126143666798638) (lf 828753600833699860) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1008900882584829996) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1103496267042521096) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 114361557975072) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 9329115220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 864791190724673590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 134703463465030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326247)) (node (node (lf 12819095707) (lf 774702705502683160) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1053944574500438074) (lf 12953575611) (lf 12953575611)) (node (lf 6510288977) (lf 8781397851398063046664) (lf 6510288977) (lf 6510288977)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 8633895965198249279512) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 963875880890449984) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 6051198665889813790732) (lf 6913024067) (lf 6913024067))) (node (node (lf 1663115) (lf 94563637493767) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 819749695819005996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175256455500754599946) (lf 117655798153302) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 981886979388424203) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 7896071253637961613364) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1103486372377247766) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 119856096395354) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 981884781170737206) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687640) (lf 6272523563778688778248) (lf 123159866687640) (lf 123159866687640)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8633941001194523066392) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 105560633294912) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 7305586270103599759372) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 94567060602924) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906463941) (lf 123152148234336) (lf 15906463941) (lf 15906463941)) (node (lf 206716307161176) (lf 7969885235038023893014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645083369476) (lf 963875879145439243) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 8634040095779488186420) (lf 12550840499) (lf 12550840499)) (node (lf 5704933397) (lf 134703462531104) (lf 5704933397) (lf 5704933397)) (node (lf 3162391) (lf 909831590682116158) (lf 3162391) (lf 3162391))) (node (node (lf 14698143899) (lf 123154362990688) (lf 14698143899) (lf 14698143899)) (node (lf 105015911211163) (lf 864793388674187322) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 100064618266635) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 963853890657894424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 123152013983828) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071985919098699946) (lf 6124994653782087483412) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 98965107032116) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 963864885774172204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 1103463281693196296) (lf 7449747535) (lf 7449747535)) (node (lf 16577847487) (lf 891803990382395424) (lf 16577847487) (lf 16577847487))) (node (node (lf 84023517438318590189256710) (lf 9060515924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 98964100399156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1103492970520854566) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211553) (lf 8781560015069509140550) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 128650377510923) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8634040099078023069754) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 6493992579054663139336) (lf 14967070935) (lf 14967070935)) (lf 3195211))) (node (node (node (lf 1122313) (lf 963853892201398296) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 1053925882802782232) (lf 1368201) (lf 1368201)) (node (lf 1712327) (lf 981902373222563926) (lf 1712327) (lf 1712327)) (node (lf 131407344681134) (lf 738672804677025814) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 94566053888044) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 891820483057057824) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 117656804704342) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 963870381587464246) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 134706147819630) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 14966841503) (lf 6862999526919656341528) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 102262098411578) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738332016672) (lf 7969786148149640167432) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 8264979098121896673304) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695665) (lf 8634058116775067467840) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887652990688889487364) (lf 963864887317676076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 819749696892747820) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1008926170815397978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108019663920054450) (lf 8191102048734865047574) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 102263641915450) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 864790092555223092) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 1103500666028621846) (lf 5839151171) (lf 5839151171)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 828746454143238280) (lf 119856096477274) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 1008906378800791606) (lf 12416639129) (lf 12416639129)) (node (lf 6107586587) (lf 828743704423596040) (lf 6107586587) (lf 6107586587)) (lf 3522871))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 981868287690965016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1008923970718318676) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 747674506507845644) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 819754097288069172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 864785694508711980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027366541) (lf 123153356210272) (lf 14027366541) (lf 14027366541)) (node (lf 2105589) (lf 828753601236353050) (lf 2105589) (lf 2105589))) (node (node (lf 12147957909) (lf 1008911878707740736) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 981883681659109428) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 134705073340448) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 909835988728627270) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 128649974808587) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 8633941019886220738618) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393756454942) (lf 7969669054559328321544) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 9060532235) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 981868288496320536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 123153356161108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 98965375549492) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 981879283612598316) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 140753999085758) (lf 101166478606368) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 100615985504407) (lf 6845792267) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7896044233139708969014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1103512761730449446) (lf 135804250415255) (lf 135804250415255)) (lf 3178789)) (node (node (lf 6375612447) (lf 9060679792) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 981886980865081402) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967038159) (lf 6494001586253917896712) (lf 14967038159) (lf 14967038159)) (lf 3178833))) (node (node (node (lf 1188963496369373188) (lf 83572212662296) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 1053925883742339096) (lf 12416491657) (lf 12416491657)) (node (lf 1630345) (lf 981902374564741206) (lf 1630345) (lf 1630345)) (node (lf 202317723467824) (lf 882787994900365334) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027202705) (lf 100062269456395) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 8043600170231632674868) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099088) (lf 134702523580428) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3449251) (lf 972886377069330464) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1053959967663112203) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 100062403919926) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 1103503967650562116) (lf 66526963769431) (lf 66526963769431)) (lf 3440941)) (node (node (lf 53330676293657) (lf 8043591147639215128600) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325111) (lf 981890277923520576) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441489) (lf 909828288926007304) (lf 141302345441489) (lf 141302345441489)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 810731503327019032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7084410014100092207262) (lf 105560633147456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589619408) (lf 7305766411889671651336) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 106507) (lf 83571944390680) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 7896017206044386557996) (lf 1450121) (lf 1450121)) (node (lf 1613961) (lf 1008923972329013334) (lf 1613961) (lf 1613961)) (node (lf 1666396739890462770) (lf 999881586956828694) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570207763) (lf 100064618807350) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 837768492375031860) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 1103478675661520916) (lf 15101206735) (lf 15101206735)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 10330573011789929414664) (lf 1008926169741606923) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 8265105215404137693238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1103496271471706186) (lf 66526426865689) (lf 66526426865689)) (lf 3244337))) (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 837753101628162072) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1008911877164236864) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155205) (lf 94567060504620) (lf 1155205) (lf 1155205)) (node (lf 129205167022243) (lf 7896044227642150830124) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772246211) (lf 119854821310554) (lf 15772246211) (lf 15772246211)) (node (lf 8121147447) (lf 882806692101259286) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 102263642062906) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959857203) (lf 98962892292148) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 134701180551200) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 891813892698193962) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850651272) (lf 123154362826848) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 100062404050998) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122060489244874) (lf 8781316786604770230280) (lf 122060489244874) (lf 122060489244874)) (lf 3211583))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 83570400591896) (lf 11611185285) (lf 11611185285)) (node (lf 55531042021443) (lf 117655797940308) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962027) (lf 1071933684510359564) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 98961684070411) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 94564845781036) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376204) (lf 8053899364) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941693) (lf 101166075904032) (lf 1941693) (lf 1941693))) (node (node (lf 30238247673875) (lf 1053947874981527616) (lf 30238247673875) (lf 30238247673875)) (node (lf 29140480991253) (lf 1008905279423381556) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 1103489671851704356) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 972888582535184458) (lf 3162395) (lf 3162395))) (node (node (lf 12684845197) (lf 128651921014886) (lf 12684845197) (lf 12684845197)) (node (lf 1548475) (lf 102261292957754) (lf 1548475) (lf 1548475)) (node (lf 15101321435) (lf 855758700152094728) (lf 15101321435) (lf 15101321435)) (lf 3162439))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 1008889886260592664) (lf 12416508069) (lf 12416508069)) (node (lf 14430101703) (lf 128649974825044) (lf 14430101703) (lf 14430101703)) (node (lf 62129856897071) (lf 891794094777696276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 864791193073483830) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1008900881376870444) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 2105537) (lf 107764488110112) (lf 2105537) (lf 2105537))) (node (node (lf 7895918115861830975622) (lf 7516880907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 7896071254737473241142) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1103500667773452336) (lf 135804116066455) (lf 135804116066455)) (lf 3227943)) (node (node (lf 6375596055) (lf 7895981166252251250712) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 1008908578629353530) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 7674593206973476683784) (lf 53332690018385) (lf 53332690018385)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8043600154838469885976) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 963875880085143616) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 5534689831825006821388) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 837764097751072812) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 810742498443296812) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777801) (lf 1053959967663243350) (lf 1777801) (lf 1777801)) (node (lf 2007219) (lf 7674584207470803320854) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 102260219002891) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8633913994989921583156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206673) (lf 1103473178237517846) (lf 15101206673) (lf 15101206673)) (node (lf 3293449) (lf 828759099599880230) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 119856096378970) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 963870383869182006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 1103512765085892696) (lf 123709622509721) (lf 123709622509721)) (lf 3391797))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 29140078338083) (lf 8265006119719660945432) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 105560633278528) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 675616912067182604) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 1053936879865249836) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 8633913990591875072044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1053962167089184858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023639) (lf 999900282413105174) (lf 2023639) (lf 2023639))) (node (node (lf 46732801155093) (lf 105562445086784) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405331) (lf 8043744285419708792884) (lf 3691405331) (lf 3691405331)) (node (lf 14698569875) (lf 16443179040) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))) (node (node (lf 10404369013426501148682) (lf 1053965465221332999) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1414164371814629402) (lf 100063612026934) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 6124994647185017716744) (lf 794715) (lf 794715)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 963853889852588056) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1053962166686400596) (lf 1614019) (lf 1614019)) (node (lf 1071986469458690218) (lf 972878683977744396) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302663) (lf 981883680853491723) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 8265105209906579554348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 128650914381926) (lf 5436465227) (lf 5436465227)) (node (lf 17248936127) (lf 972867685371379744) (lf 17248936127) (lf 17248936127))) (node (node (lf 47832447000599) (lf 117656804573268) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 98962892423220) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 134702523793446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 1071975470918910040) (lf 3293467) (lf 3293467))) (node (node (lf 12617728140) (lf 8053899275) (lf 12617728140) (lf 12617728140)) (node (lf 12685058221) (lf 102262635135034) (lf 12685058221) (lf 12685058221)) (node (lf 15101321423) (lf 972852292208558088) (lf 15101321423) (lf 15101321423)) (lf 3293511))) (node (node (node (lf 1237127) (lf 837753102634795032) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 83569729634328) (lf 1450151) (lf 1450151)) (node (lf 1630405) (lf 128650914381908) (lf 1630405) (lf 1630405)) (node (lf 13503516619794991923246) (lf 972878684514615316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 981884780365135879) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1053936877919043628) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1103500665089097736) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 118759604551712) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 981902375571374166) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 864791190858891318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 134704134553680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162411)) (node (node (lf 14966579355) (lf 8633850929201975492632) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 102262098395194) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288929) (lf 6494019600652427411464) (lf 6510288929) (lf 6510288929)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 819738703118647320) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389105) (lf 963875881427320896) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 6124985642184786214924) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 94567060373548) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 7896026213243641315372) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 1008926170010091610) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1008908580172857402) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 8043645206227906461748) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007063) (lf 1053962168632688730) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 8634058111277509328950) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 6493884492663606050824) (lf 1794139) (lf 1794139)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 864774698855563288) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235326147) (lf 105561170165824) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 7674521151578461880332) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 94567329038380) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624713357) (lf 1053965465221365856) (lf 13624713357) (lf 13624713357)) (node (lf 25233924214) (lf 909811792090497050) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876947) (lf 981890277923356679) (lf 10268876947) (lf 10268876947)) (node (lf 12148170915) (lf 963869283820683316) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 134703730999328) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 972881985465417790) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 9060532324) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 8265006138411358617658) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 7010438362724686807048) (lf 53332690034775) (lf 53332690034775)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 9060384779) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 963853891194765336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 123152148201556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941739) (lf 6493929535256949604372) (lf 1941739) (lf 1941739))) (node (node (lf 1695903) (lf 98963563118599) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 963864886311043116) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1103464381204840456) (lf 5302214727) (lf 5302214727)) (node (lf 16577716415) (lf 936839987327189024) (lf 16577716415) (lf 16577716415))) (node (node (lf 84023517546408279848181766) (lf 6711574539) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 1053941276368257076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1103496269055787046) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244321) (lf 7969930297422576746566) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 128652189499498) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 963872582355566650) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 828752500516749320) (lf 122610245099679) (lf 122610245099679)) (lf 3244363))) (node (node (node (lf 9739988966106397196292) (lf 981868290710913048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 83570400739352) (lf 12416589989) (lf 12416589989)) (node (lf 14027382921) (lf 981902373356781654) (lf 14027382921) (lf 14027382921)) (node (lf 62129856716849) (lf 747680004065984534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940557) (lf 1008906381418037302) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 94566053969964) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 134699569905676) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 936856480001851424) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 117654589980683) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 981884780365381686) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1103489673596534846) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 35736342749209) (lf 7084360455804573614104) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 102262635282490) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 855785093397463048) (lf 123710025179345) (lf 123710025179345)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 837753100285984792) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 981890279936835648) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128658095751330) (lf 7010429357724455305228) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1206988890464952330) (lf 981879282806915079) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 129205167038635) (lf 819749697026965548) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198019) (lf 1008926171352268890) (lf 13893198019) (lf 13893198019)) (node (lf 2007221) (lf 7305676347593705472022) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 1053944576446644282) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 963869282075836468) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 1103503964563554326) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 972861642219094152) (lf 119855828107354) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 1008906378935009334) (lf 12953526453) (lf 12953526453)) (node (lf 6107521051) (lf 7010429355525432049672) (lf 6107521051) (lf 6107521051)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 1008889885857841176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 117654455763028) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 765688905285763084) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 837768496066019380) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 963864884029325356) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906513037) (lf 1053965465624068192) (lf 15906513037) (lf 15906513037)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190661) (lf 1008911876090232843) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8634058110177997701172) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 134706147213344) (lf 5704818709) (lf 5704818709)) (node (lf 3326231) (lf 936857586492899398) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 9060614244) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 864793390553235514) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393488019486) (lf 8781325793804024987656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 9060614155) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 8634058094784834912280) (lf 12282290339) (lf 12282290339)) (node (lf 12027736550504854511622) (lf 6845923412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856929895) (lf 747678904554356756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 98965107179572) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8634058105779951190060) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1103475376321282056) (lf 7449731143) (lf 7449731143)) (node (lf 140753998954686) (lf 936842186350477344) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 118208171548823) (lf 9328967764) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 837769592960401462) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 134702523826218) (lf 122609976631495) (lf 122609976631495)) (lf 3195173)) (node (node (lf 2080595991) (lf 6641602569237720039448) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 981886981401952314) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038111) (lf 828753600028393480) (lf 14967038111) (lf 14967038111)) (lf 3211601))) (node (node (node (lf 1188963496839159814) (lf 83571944243224) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515685) (lf 83570937692184) (lf 1515685) (lf 1515685)) (node (lf 1712325) (lf 1008923970986836054) (lf 1712325) (lf 1712325)) (node (lf 974947) (lf 891795194289324054) (lf 974947) (lf 974947))) (node (node (lf 936845489248239752) (lf 100064618659894) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 8264961099116549947444) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771728) (lf 1103464382010146836) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3482023) (lf 936859778536783904) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 117656804786262) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 1053942375477051446) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 1103512763743715396) (lf 53332287348761) (lf 53332287348761)) (lf 3457325)) (node (node (lf 10625612834976808763408) (lf 8264952076524132401176) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819325103) (lf 1008911876090396736) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564909264) (lf 936849886690279432) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 10625756967207516176400) (lf 810731503863889944) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1581121) (lf 105561170018368) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7969885227341442498568) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 1515657) (lf 8043591158634331406380) (lf 1515657) (lf 1515657)) (node (lf 1777873) (lf 117654590095446) (lf 1777873) (lf 1777873)) (node (lf 2023669) (lf 6125057705276382412822) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 100064887242806) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 7896044232040197341236) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206735) (lf 134702523645972) (lf 15101206735) (lf 15101206735)) (node (lf 3211529) (lf 972878685588357156) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454856) (lf 119853479051271) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925158) (lf 963870382527004726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1103500669920936016) (lf 66526963769369) (lf 66526963769369)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 864774696976515096) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 1008911877701107776) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7969660049559096819724) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1417357) (lf 94564711235595) (lf 1417357) (lf 1417357)) (node (lf 6862972516324592599178) (lf 8043618180232095678508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772377291) (lf 1053962166686498906) (lf 15772377291) (lf 15772377291)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 102263910498362) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 1053941275965423668) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 134701314785312) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 972878685991010346) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 123152013983755) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1053942375477182518) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 5682272789415183171592) (lf 122060489244826) (lf 122060489244826)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 83570937462808) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021381) (lf 1008926169741606996) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411765419) (lf 828753600296828940) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 963869285364187188) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1053936877918912556) (lf 95119232770189) (lf 95119232770189)) (node (lf 129755929673868) (lf 128650377511012) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753864851644) (lf 882795691481792544) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 47830433718291) (lf 105562176880704) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856932) (lf 8634085131775761973300) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 1103496268921569316) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 1071967774337515594) (lf 3195163) (lf 3195163))) (node (node (lf 12684796045) (lf 128649974824971) (lf 12684796045) (lf 12684796045)) (node (lf 12953559221) (lf 102261427175482) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 882780298318970888) (lf 123710025195679) (lf 123710025195679)) (lf 3211591))) (node (node (node (lf 319495) (lf 810731499300257803) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 8634085116382599184408) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 7517028436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833871) (lf 936830091722489876) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 100064618512438) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8634085127377715462188) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1103490769484300296) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 108863999754272) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026202252887867526) (lf 9060679764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437260579116744491030) (lf 8043645207327418089526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571270) (lf 134702926594110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260711)) (node (node (lf 6375858207) (lf 8043555118842196099096) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 1008908579166224442) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 7969741112153366380552) (lf 53332690018337) (lf 53332690018337)) (lf 3277139)))) (node (node (node (node (lf 286731) (lf 3391845) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 8264961083723387158552) (lf 3422855203) (lf 3422855203)) (node (lf 1441187619047604256) (lf 963875880219361344) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307))) (node (node (lf 1269899) (lf 837764092583575563) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 810742498980167724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882010476680) (lf 117655261200470) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023651) (lf 7969732112650693017622) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 102263910203450) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 837768494254080052) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206673) (lf 1103478675795738646) (lf 15101206673) (lf 15101206673)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 119855827959898) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 5460866824533992112136) (lf 14564384921) (lf 14564384921)) (lf 3424565))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 55528357404707) (lf 864774698050256920) (lf 55528357404707) (lf 55528357404707)) (node (lf 13356277955) (lf 105561170149440) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 6051207673089068548108) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253963) (lf 1053936877918584843) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 837764096207568940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027415749) (lf 1053962167626055770) (lf 14027415749) (lf 14027415749)) (node (lf 2023607) (lf 1071957876451164182) (lf 2023607) (lf 2023607))) (node (node (lf 10182836929063844724740) (lf 963875879145439239) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959840787) (lf 8265105214304626065460) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 134702925594656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3277077) (lf 7969885249331675054128) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 1053965465221333003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1053942375879884854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745557) (lf 6272568599774962565128) (lf 745557) (lf 745557)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 963853889986805784) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613957) (lf 119854284357716) (lf 1613957) (lf 1613957)) (node (lf 1071986469458493610) (lf 7969885229540465754124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433735) (lf 1008905281637974068) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 963864884968865836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 8053981286) (lf 5436465223) (lf 5436465223)) (node (lf 17248805055) (lf 101166210138144) (lf 17248805055) (lf 17248805055))) (node (node (lf 47832446984211) (lf 119855827861588) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 98963563511860) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1103486373450989606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326235) (lf 7969930296323065118788) (lf 3326235) (lf 3326235))) (node (node (lf 103364428988556) (lf 9329115238) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548469) (lf 8265105217603160948794) (lf 1548469) (lf 1548469)) (node (lf 15101321375) (lf 6125057697579801018376) (lf 15101321375) (lf 15101321375)) (lf 3342663))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 1053925882802765848) (lf 12416508041) (lf 12416508041)) (node (lf 13356277897) (lf 8053981268) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 828747003898052630) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 94565517000748) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1103503963624030216) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 122058139484192) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1008923973335646294) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503480342) (lf 8633941017687197483062) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 134704671424600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 12819095703) (lf 774702706844860440) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 102262635266106) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510223393) (lf 828755799051681800) (lf 6510223393) (lf 6510223393)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 837753099212242968) (lf 3422904355) (lf 3422904355)) (node (lf 141300197744817) (lf 8265123235300205346880) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459491) (lf 6272559594774731063308) (lf 7181459491) (lf 7181459491))) (node (node (lf 9887652990688889487364) (lf 94563637493771) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 8043600165833586163756) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519692063694858) (lf 1008926170144309338) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1008908580441292858) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8265006135112823734324) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 1103492969447112726) (lf 5704933443) (lf 5704933443)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 119307280490633) (lf 1053962166686400523) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 981884781841825846) (lf 12953526455) (lf 12953526455)) (node (lf 6376087627) (lf 6124985639985762959368) (lf 6376087627) (lf 6376087627)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 864774699392434200) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 105561170247744) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 8781325796003048243212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 94567060668460) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906463885) (lf 123152819322976) (lf 15906463885) (lf 15906463885)) (node (lf 206716307161176) (lf 936833390257373210) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12147925139) (lf 981890280943468608) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8265123228703135580212) (lf 12148170899) (lf 12148170899)) (node (lf 5973385285) (lf 134704133701664) (lf 5973385285) (lf 5973385285)) (node (lf 3227927) (lf 1071961177267748926) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 6845923339) (lf 14698111123) (lf 14698111123)) (node (lf 855787295844221082) (lf 864793389747929146) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938767) (lf 7231799291609604079624) (lf 52232909938767) (lf 52232909938767)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 117656804573195) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8265123213309972791320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027664488512300269574) (lf 1053965465221333076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726061) (lf 828744804740546580) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 98965107114036) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 134699301470216) (lf 6375989323) (lf 6375989323)) (node (lf 16040845503) (lf 972868784883023904) (lf 16040845503) (lf 16040845503))) (node (node (lf 84023517546408279781031942) (lf 9328951380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 1053941276905127988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1103500667102363686) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277089) (lf 8191327255104513048646) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 128651921129578) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 8265123232001670463546) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 7010501413119470108680) (lf 14967070927) (lf 14967070927)) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 1008889888475185176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 83570937610264) (lf 11879620745) (lf 11879620745)) (node (lf 1777863) (lf 8634058128869695373398) (lf 1777863) (lf 1777863)) (node (lf 202317723713616) (lf 792716001010778134) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879456905) (lf 100062269456391) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 819754093865517108) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192721) (lf 1103473177566429196) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326211) (lf 972885277557686304) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 117657073139798) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 1008906378532257846) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1103490773510832196) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 53330676293663) (lf 810731501447970840) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309487) (lf 1053944574903140410) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490649) (lf 882806691161735176) (lf 141302345490649) (lf 141302345490649)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 837753100420202520) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231151800) (lf 1008911876358930496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 55531981545509) (lf 7231790286609372577804) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11611021453) (lf 981879285827190828) (lf 11611021453) (lf 11611021453)) (node (lf 102816082649251) (lf 8633895976193365557292) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698537163) (lf 119853613351002) (lf 14698537163) (lf 14698537163)) (node (lf 2023543) (lf 7969759134248457289750) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1053944574500093963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 981883680853753908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 1103512760656707606) (lf 6107586627) (lf 6107586627)) (node (lf 3211535) (lf 7969885243834116915238) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850667668) (lf 119854821228555) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 8634085132875273601078) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 7305577260705321746440) (lf 52232909840411) (lf 52232909840411)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 83569595285528) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 117654589980756) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 101164465258508) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 864790093561856052) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 981879282807242796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906414733) (lf 1053965466160939104) (lf 15906414733) (lf 15906414733)) (node (lf 2105533) (lf 972878684917268506) (lf 2105533) (lf 2105533))) (node (node (lf 12147925125) (lf 1008911878976176192) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 981883682330198068) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 1103473179177041956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3408153) (lf 972886383511928902) (lf 3408153) (lf 3408153))) (node (node (lf 8043618172539877081226) (lf 7517011979) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 963872580610719802) (lf 12953559227) (lf 12953559227)) (node (lf 12913148743045081579550) (lf 693629111553441800) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 9060679691) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 981868289167409176) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 128649974808660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929871) (lf 792714901499150356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 98965375615028) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 981879284283686956) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 140753462083774) (lf 972870983906312224) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 118209782161559) (lf 128651921014868) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307680295) (lf 8633913996089433210934) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 134702523875376) (lf 122609976631447) (lf 122609976631447)) (lf 3227941)) (node (node (lf 4228112411) (lf 6715389545532692463640) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 1008908577824047162) (lf 34638576148511) (lf 34638576148511)) (node (lf 8265145767599913156766) (lf 7231871349203642138632) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244369))) (node (node (node (lf 1187977) (lf 83572212678680) (lf 1187977) (lf 1187977)) (node (lf 1351817) (lf 6715425585324827770924) (lf 1351817) (lf 1351817)) (node (lf 14027366537) (lf 1008923971121053782) (lf 14027366537) (lf 14027366537)) (node (lf 974899) (lf 909809593067241494) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1053942377423388726) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 819754094939258932) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771728) (lf 134700106776596) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3514795) (lf 1071971067906097184) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 117656804851798) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 100063075008566) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 1103492972668338246) (lf 66526426882073) (lf 66526426882073)) (lf 3522861)) (node (node (lf 10625756950164884619280) (lf 810731502521712664) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819325087) (lf 105559827841088) (lf 12819325087) (lf 12819325087)) (node (lf 123709958062288) (lf 972878683709308936) (lf 123709958062288) (lf 123709958062288)) (lf 3162463))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 819738700702728216) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 8043744292016778559552) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 8191327221019652587528) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 8264952087519248678956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14564335753) (lf 1053959967663226966) (lf 14564335753) (lf 14564335753)) (node (lf 2007267) (lf 828752501456273430) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 864793392096739386) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446929) (lf 8264979113515059462196) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843409) (lf 134700240994326) (lf 1843409) (lf 1843409)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421438472) (lf 119855827943514) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 963870382661222454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565912) (lf 1103503968455868496) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326257))) (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 7896071238244798824472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 105559962189888) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 8191020978444014092300) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 253969) (lf 94567060521004) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 8264979109117012951084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416439491) (lf 119854284456026) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 29138736029701) (lf 105562176651328) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959873587) (lf 98963563380788) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 134701583253536) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 7969903260431649685546) (lf 3178773) (lf 3178773))) (node (node (lf 10404224882845061103626) (lf 123154362843232) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 100063075139638) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 675614713043927048) (lf 122060489179290) (lf 122060489179290)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 8043744270026546003992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463387459588) (lf 119853479051348) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 129207851638955) (lf 828755799320117260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 981883680853491719) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 94565516869676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332327052) (lf 128650914381924) (lf 129756332327052) (lf 129756332327052)) (node (lf 17249001711) (lf 891802890870751264) (lf 17249001711) (lf 17249001711))) (node (node (lf 30238650343447) (lf 105562176946240) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 1008905280094470196) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 1103503965503078436) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 972891881070067792) (lf 3244315) (lf 3244315))) (node (node (lf 10335977612) (lf 9060614246) (lf 10335977612) (lf 10335977612)) (node (lf 12953559213) (lf 1053944574500307002) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 891787497707929608) (lf 15101321431) (lf 15101321431)) (lf 3227975))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 1008889886931681304) (lf 12416589991) (lf 12416589991)) (node (lf 14027382981) (lf 8053899348) (lf 14027382981) (lf 14027382981)) (node (lf 61030076833839) (lf 972858889278324756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 100064886947894) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1008900882047959084) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 111063023042592) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 8053751819) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578662) (lf 8265006136212335362102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 134703329247300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309863)) (node (node (lf 10671579287) (lf 8264916047727113371672) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 102261427306554) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 8191102041038283653128) (lf 53332689952801) (lf 53332689952801)) (lf 3342675)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 819738701776470040) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 8634040102376557953088) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 666609712812425228) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 864785695515344940) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 6863008545114027376684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 117655798071382) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 6494001593950499291158) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 864790090139303988) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 134702523662358) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 119853613269003) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 981884781036519478) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272217) (lf 6051162634893771505672) (lf 15101272217) (lf 15101272217)) (lf 3473717))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 864774698184474648) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1053947873035337792) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 6124994649384040972300) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 1053936880133685292) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 864785692092792876) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 119854821408858) (lf 14027415693) (lf 14027415693)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 963875882433953856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282405043) (lf 963869283015376948) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 134703328296992) (lf 5704933445) (lf 5704933445)) (node (lf 3326229) (lf 891817192172601406) (lf 3326229) (lf 3326229))) (node (node (lf 12550660251) (lf 123154362925152) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559979) (lf 100063612108854) (lf 105016045559979) (lf 105016045559979)) (node (lf 794709) (lf 6493929528659879837704) (lf 794709) (lf 794709)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 8634040080386325397528) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 119854821228628) (lf 1630279) (lf 1630279)) (node (lf 1062978719843958954) (lf 675621310113693716) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695879) (lf 98965107015732) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8634040091381441675308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 1103458883646619656) (lf 6376005711) (lf 6376005711)) (node (lf 16577847519) (lf 882796790993436704) (lf 16577847519) (lf 16577847519))) (node (node (lf 84022336846697872777953286) (lf 123154362794068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 1053941275965571124) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 1103489671985922086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178785) (lf 8781623064364780814404) (lf 3178785) (lf 3178785))) (node (node (lf 12617678988) (lf 128651921064042) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 963872581684478010) (lf 1548461) (lf 1548461)) (node (lf 122610245099727) (lf 6272631650169745866760) (lf 122610245099727) (lf 122610245099727)) (lf 3162443))) (node (node (node (lf 1630343) (lf 83571944095768) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 83570400722968) (lf 1515687) (lf 1515687)) (node (lf 14564335815) (lf 8265123247394833252438) (lf 14564335815) (lf 14564335815)) (node (lf 16040943791) (lf 7305604289999667413014) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 981884780365135883) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 94566053871660) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 130854232637472) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 117656804687958) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 864791191529979958) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 134705074077790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244331)) (node (node (lf 14966579351) (lf 6715425574329711493144) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1053944574500454458) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 7969759126551875895304) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 7896044216647034552344) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 981890278594658368) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819))) (node (node (lf 1206973497100812292) (lf 94567328809004) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102815948431523) (lf 8264961094718503436332) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328519691862294538) (lf 8634085152666482901082) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 102263641899066) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 864790091213045812) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1103496267982045206) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 972878685722574886) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 119855828041818) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 981884782378696758) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107586635) (lf 6493920521460625080328) (lf 6107586635) (lf 6107586635)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 963853888913047576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 981902372551442516) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 693631310576697356) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 94567329103916) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 8633941012189639344172) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513093) (lf 123153356193888) (lf 15906513093) (lf 15906513093)) (node (lf 25233924184) (lf 999883785980084250) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268876933) (lf 981890277923356683) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 981883681524891700) (lf 12550856883) (lf 12550856883)) (node (lf 5973385237) (lf 134704670638112) (lf 5973385237) (lf 5973385237)) (node (lf 3277079) (lf 972885284000301124) (lf 3277079) (lf 3277079))) (node (node (lf 14698373275) (lf 128651921014884) (lf 14698373275) (lf 14698373275)) (node (lf 855787295844155546) (lf 864793389882146874) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105784551419033653416149022) (lf 7305586267904576503816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 123154362793995) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 981868288362102808) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 123152819290196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941677) (lf 7305586274501646270484) (lf 1941677) (lf 1941677))) (node (node (lf 7600842271574581133446) (lf 98963563118603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 981879283478380588) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1103472077786349576) (lf 7449731147) (lf 7449731147)) (node (lf 140753999085790) (lf 999890383049900064) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 100615582834835) (lf 9060532308) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 98964100481076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1103503965637296166) (lf 119311441649815) (lf 119311441649815)) (lf 3326241)) (node (node (lf 4228128799) (lf 128652189565034) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 981886980059775034) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070879) (lf 7969732104954111623176) (lf 14967070879) (lf 14967070879)) (lf 3342667))) (node (node (node (lf 1188959098322862084) (lf 83571944226840) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450149) (lf 1053925883205468184) (lf 1450149) (lf 1450149)) (node (lf 14564253833) (lf 981902374027870294) (lf 14564253833) (lf 14564253833)) (node (lf 202317723713584) (lf 101165136347158) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14026940553) (lf 100064618643510) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 7896026217641687826484) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791076880) (lf 1103478675124649996) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3416479) (lf 936857579513495584) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346057) (lf 1053959969609433174) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 100062269702198) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1103492972534120516) (lf 48934106603545) (lf 48934106603545)) (lf 3391789)) (node (node (lf 35736342700049) (lf 7896017195049270280216) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015911309471) (lf 963875879145603136) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490641) (lf 891813890416492552) (lf 141302345490641) (lf 141302345490641)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 8633913979596758794264) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231151792) (lf 1008911876493148224) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 195719848542276) (lf 7305577262904345001996) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187981) (lf 981879282806915083) (lf 1187981) (lf 1187981)) (node (lf 129204361715875) (lf 819749697698054188) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772278987) (lf 1053962166686482522) (lf 15772278987) (lf 15772278987)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 102263641997370) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008905279020630068) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1103473178505953306) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 8191327237512327004198) (lf 3244303) (lf 3244303))) (node (node (lf 7969822186296669536392) (lf 119856096542810) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 1008906379606097974) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287405265141786) (lf 7969660047360073564168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 83569729503256) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1053959967663112276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245291) (lf 891789696731185164) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302673) (lf 98961684070407) (lf 1302673) (lf 1302673)) (node (lf 1351106279510409228) (lf 1008900880974118956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756332376260) (lf 123153356292192) (lf 129756332376260) (lf 129756332376260)) (node (lf 2007277) (lf 7969885237237047148570) (lf 2007277) (lf 2007277))) (node (node (lf 810731505810817156) (lf 105562176782400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 981883682867068980) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1103478676735262756) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 999907981276201030) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 9060679780) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 981886979388637242) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 747672307484590088) (lf 123710025195735) (lf 123710025195735)) (lf 3260741))) (node (node (node (lf 1105927) (lf 774702707851493400) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 981868289704280088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165251) (lf 7517012052) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929839) (lf 101165002129428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 837769595309211702) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 981879284820557868) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 134702523547656) (lf 14027448523) (lf 14027448523)) (node (lf 135255903944894) (lf 936845484885409824) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 118209782210711) (lf 128649974677515) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680279) (lf 837769593765707830) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 1103489672657010736) (lf 135804653068487) (lf 135804653068487)) (lf 3162407)) (node (node (lf 6375596059) (lf 6862963498122637312024) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1008908577958264890) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (lf 3260753))) (node (node (node (lf 1253513) (lf 1053925884748972056) (lf 1253513) (lf 1253513)) (node (lf 12416589961) (lf 6862999537914772619308) (lf 12416589961) (lf 12416589961)) (node (lf 1777861) (lf 8634085150467459645526) (lf 1777861) (lf 1777861)) (node (lf 811059) (lf 936831191234117654) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 100063074762759) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 8633895980591412068404) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756624) (lf 1103472078591655956) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233353) (lf 1008926169741606919) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 100063611879478) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1103496271203270726) (lf 66526963769429) (lf 66526963769429)) (lf 3178801)) (node (node (lf 10625756967207516225560) (lf 810731502655930392) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819292335) (lf 105559962058816) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668568) (lf 999900281473581064) (lf 140752589668568) (lf 140752589668568)) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p31116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaaa0b0c06b02c1059e035816682d301ac0b4416580d605920b1c06b02c50d4e34d835286b31a6c1ac43518d360d4281fc18b207d086e34d821a9eaf01b47ab50258dc21b1280ec2fb204901ce80e8072a1230214848509b8c2e00da3bdc82d0ef542661e590978cae0b22800c2d901d2101c184476da0021db27b2c6e5078e3d9284ac5b5208341041f0446580de11923d4c8030f511f5e3d587d68e8721243a150938106037c15b80450129408604681eb21113f2e81082909edb023c7b640b9817219cc7e5425380ca094a390c7210171424608081a6a11f01941b18ffaa11b163c301508b81f2138406b508981f2421e27180d6a10b0c4c06b508385021072396c8230e59420620381faa0ff021c80c507d8f861c0a83dc82f0f6e1ed420750798e8a1f12836c399070906ae04281aa8e3b10ac05c906d0e3941de8188202a0ab10ac82a4ffb9ff602e27e7c2dd1f9d41d60bf81fca0e703e483750718f8a1f4642587d0a0df023c17480d68e37018405c871b10921c0c03b80051fa541b642587d109213ff606b808b03951f1e05c8ffd02a11c7e05c871b0e3e212441c87030f8e01d40038454a0c302e438d871f109220e438187c720c21152835c0f120c912ae04884aaa0d31f6427b50678126130a832c06d05d6035a831c67309f141860038076a0bf0d8c3b3505d8e0e1dba82dc06108ad1c9639280b8a0b302e438d88490e0601da82bc06102e6054282ac635093140ee2f3903aa0a71c1c3ee50518e3602e27e5cfcb06193f4e7e98252a083410405c4833909a20cc341504980c24122827c7070f0541360b9904b81c601ee030807aa09300fc039504780760252822c17301c60b5c3b35005880e0c327f2c5e709f91d9e030900510061d9c1288011000a3f92802c0610e161ce48024ffb9ff6095a821c5b303f9410639087a790461e9a7f4c01701723fa4375477390061dca3dec8390f7940fe08590228f9b1eac3e6475f8ebe02e281ec71d01713fae1d380b91fd6069a2b6c0b90ada13da81dc0b909fa15b62b6871aa07300f403080e300ea1ca40965037a05a103a80ed01d03f540d63838712851b0e9c1465033810e0a323cec84d0f3940c639a8752a05f1dcc4018716a05b20fc3d846fd8dfa1fb23fdc84d0ff520fe420883e8e471c8c05c47eb909a1faa815c323068d1e6e05282d08e031024380879a84c309841c250299f760d12813c32306891ca6394884b0e09409627280d6a04701ac0f6837502c1408605c8fe90ed91dae424876aa03f083c31582588ec720e43b1501d8ea61c1e41c8706a03705cc0fd501980c602e47fe8154a02f213c3cd5015885e131a04cc083056e02627decfbb0d651e2e7de86b28def1bdc114878b06891c464258710a02718847edc6831fb6202a804c08700ca083c804828f0ec24046425876c9ff73fec3b14ff780ca40223afc71b10921c3a379c0df056e0c2a374c75f0ece1ba437987030f963fda807c71f01713fde7fb8076a01b20e43e3500b8ece200c3e55009841e094a803c42b0a921172802c0730006053a801c09506121c44800c84b0f013ffe04884df01ad3fe67fc80b88e6b20e439a4ffd8e6a3fee41c871e9ff31c847bf814e8f0b1bcc3c24ff7800e115a398c8490e613fd6031803f01c605cc7f9c073105702e441587028e93208c3a44ff19f120c227f0cfe10ebd3fbe0ed814e9fdb21243af474590961d123e1c8490f853fae3a28fe990961c727f3c74f03f91cde39b88230ec93f960a780731fc71cc47f0c8490e053f7e3a88fdd90961ca27edc84f10613f460478fd09fb3022c04681ca9efb02447be4fd78de61d9a40dc84d10353f5607581fa9fa71d9c05c86f30e453f4617982a8837b02340de4fcf841e09420dec11303793f3618480b91f971dfc415c8490e351bee37d882a9f6302340de479995ae16b456046ff8dfe1e62110cfb10f35087e10f82210d313f261e48fa09f573eac57046fd8dfa21127e3c09f098d3f1622084c69f871a7c3584fa99f521e6a7e0c3231f7f1ad47dec3471f7720f47dcc84d0f151be641f86f90f6210227dbc3cd0d891eb610c80368e031c043d64fb583f2102a7d9c40b06d21eb43c9c84f0f253ec642787889f5f0c841a34fad82960da27d5c5af158120d641a86828e7f1bf439f4fa9909e20ea3f7c84f0fdd3e9e1da83b7067a0a9a3c6c8410f193e9601880330c353e8e11282f5054d3e8604f81ca9f3f1aa42bd8f9d8296152a7cdc6871edd3e6617982a49f2f0c1c0fb840e9f2b0bc4153451f8a26147c7c9c447002e1ee442486e69f23194c25284be9f1f0fa41da4f8d8ac2156c08e4f8b8d360e6c1e283509f131d7c424877e9f0f0f041dc4f8589da07bc2b085dc9f071b8c1e386c49f031f247bfc8230e6d086e1df833106a1032606480cf006d086610c821b0d313df627484aa9ef713c406b47fd90921ff27bcc4f70f8615b642487d88acf15b434785668bef17dc3624f778d46161435a4f758cae1a247b9c3cf0d893dc63448f6f87921b127b6c2f505513dae35986211ed320f4406c84d10193d9e3448f658cae1b127b1c11102360722282c5050a1b143406b4f618d4215f435a4c819ec2315c2ba8c809ec315e42bf8c409ebf1a8c35a4f5d8d6a19f41a24f5b860a19e27acc32707a60ea27abc21d05e2097a15cc3050571) (ReplayFast.packedGroup 6 0x23c17980d6a31b194c325518b8a72161a394c5390e5201d28c4c5d11f61461e07f81051c191ca6394812ea30b04647d851838dd61c1240fc0750e0a1c4440f47c780c61f1a8c0c05d006d1db616a83090eda40ca8bfc2d504160ac4147517d8ce60c328bdc1e7022605a28bcc32f079a0d4a8bbc1e907620bcc201517587c60cdc1d95173814a073a8b8c6070c4145be30387e4a027181c809516d82720d4a8b5c24106a145a629185a4a2cf187c404881ca2cb1e441a2516386620ee28b0c33106ad457e05281b703994576357856ea2b701fc0d1514f878a1b1289fc1b7135312942d4498f894a168a4b9c1b70b49216642c834692b3110430f48598cfa1ad2040c0810dc244fc4d44081a27e26a44ac898f0b8625cc89f89a912b2263c2e188590102453a8acc3c10d89455e35086b522ab40b42055153860a0aea8a7c4a50b4e453c2d151518a2e167a4b9c97322a21a3c2d1898f12b316b44ac5151a27e26a436d86d713970bec4e2c67109ca18024b9c9c512e61b6c36b84eb136b0bec33849738d3a1aac4b989cb12b215d435a883d103626d28a7c68f0db607a436b82fb0cda453606b914b8a1618024dad1411369452614d864aa28f0a6c1d9514586460eb28a1c217054d45060448087226d44fe2d78958a27b20fc40e513b862a106a89cc6d3076944de304863aa26b01943e5900d1fae403c00682529ffb022426b87ce9f933f241e48ffca2670e9c1f05015a02a12aa898c7110f8944be22b912da0fa01da895c0630a9220dc7c08154a253010422b9127a0fa01d2892c2ef09ca19c22e7c5cf2247148c2d151218cae131288fc58f0bf9447620381d700e5446e1cc8168a23307841b1814ea22f148c2df85a2a22b05840b485550345444e07080470129435e395875d0dda435c0985111814a072a84dc03f00ed10e630c909a886f10e421b8698a21f1f3422a510d810e0b7c7f5510b879a0d427e5c08705be0e9c7e551099fc2094a6fcc2831bf1441e10490491fc20942805d00b04a944161978350a20713b42325101899e1f3a87fc03b012d43f603581ed01ad105e20b86c4a1f71aac37085c70db543e601d90d0a1ef1f8c27e50f583de0582879c2ef063943c6329864ea1df104c20150ed8eb208da875c0db007601d2874c6e30db1439e1f380d6a1cb0bb40f89088a1c707c47bd50e18bde13da86fc42508a943760858168a03b07b4035901ca1b707f486cc0970e221d421c0c38106fa1a627bdc2fb1ef5435e221823aa017402c22d50d58e561c4a869d05309ed1c5e07480430e2d43468018074a19f0c8c1d4471785661c5a866c5112145432e1a28fb90f5e1022864c5ef03f9431e0a88f7f0ddd42b608290aca18b1c243aa81fca06317942a181fd20620542861c54902a943060188248a17f04d411f8036a17b14e40974fe78f9e3f9a84fd09f080542ee09790b98e5a1bba85bc64f0c32092285ac42d08c942ce07282b3103d42c61078fed0ed60944148835b215f0e9420150ad8b5606a2855c53f08c942a63838076a14f1f6442650a58d360e8a851c7e50f11428620186ab213f0bec36b509d884a115a845c6ab0dad417632a82c8a0b707b482bc10b02c10b2e0218094858f0b2c36182c6a0ab194c3625051806204541a98248a08f0e942028402a08b1c1c03d50398e0e01d2341c6ff0d05407e82e80768e2f0a3c3b98717012910ce21984310d31402637086ab0b8e1b5a7f2c0df008a0adc7f2438b8716058a803c34f200b016409f50038e0a1c4404b4fef82e63fba1c5c6af07090e0e1c1869107153fee12b8ff5a016115a7f2c08320053f4e0328fd28a3f01947fd451d8a3a147a374c0670dd1213e0ea8ff4851b021c146484d81ce13da425c4cf1fc9212616c90049083022482a483980ce407a41bc4d5200d20d60809038906301bc845482d83aa415a412c1d52089208e266905a903f020c823481985ba402203bc06100ed01e6030807880eb018403a41a7810a069a128c06504a10a3e043828e835302140d441ad810a06b222cc06708b1115e0338456812b020c04a44938112124a22ac06708a91176033845c88b7019c22d425580ca095212cc06504b1095e032825682ab018c0aa415180c605420a9c06302a5053e031814e8923022424844958112125224bc089092d025e04180968137020c04d4291810e0a4224cc0890931205e4208834901f210440b479790821e5a404c841101d1dde42687768ddb20e437647f590721fd23aec8390eb91cae41c872a8f9f212482846e790921b9a3dbc8490f9d1ed63db87b48f231edc3c8477d8f6e1df23a0c7b70e81201e40488068fdb20243f64815905a207a408c82d1031201641688108fcb213c3f247ab909e2052290c7ab0a41200e3d588048ff31eac3fc47e38f561f8a3e0c7ab0f81200640188248deb208c37a47f7904620023f3c8230fed1d5641187548dd7212c37547bb90961eea3adc84b0eb51a0e41b86828fcb20c434145218fce148237ac7e50a41005e37a80168de31bc400b46ef8dde005a376c6ed002d1bae37580168dcf1b9c00b407381c601840394fcf80ca3f3a7f7c10500c63fba848c1d321213e8e0478fa29f2b023c7ca4f99811e3e621aac69b06a90d5e34d835684bf01b412f42ad811e0ab2152c08f05490a9e04782a68553023c15442ab811e)) (q (ReplayFast.packedGroup 6 0x4aee1e181c8a5733ec495bc5a1098543160ea90c4a56b047c0e75039a0721d4a959c04301ba025a86ac04301ba4352958c069004a006434d8cd1032e04fa957d1a90ce9431607190c4a55b0d8c41250c582e64312955c8430d6d10661ad851e882f106420b52a984120942953c28b1eb11bf637e86b6a54b1b8430052a38d2e1a442b752a18d421ad294fc6e50bfd4a761078fd2a18b431403a529b84620d2c8ef86269fef0b747fb5299924e0c144b0529793b20c144a352958dc217fa949c6e10c054a46351928f9f7a3eba946c025003204fa945c1b7066e0ed291fc6ad247d4a2641e8fb91f5d4a1e2d68872a50b43148244213842608443f252838d624a063f2883aa4ff1f248068f7f201e002c0a8527d8fa21d8293dc2e320bd3b8e7dc834a9d473a8c0b98ee2a4f3129432452778cae02942635275841248aa939c0890e3949c62158490a397076c8e5526f916a236c11889bea4db181c30f51e9a3d21ada935c2310c4d435604b90d5025d1fa635485110fd214f2897c015000a44ba92ac06b00d24952934c7030f861152933d131012d49968248703049e1f3a865c321219544a62129128a4c7428c1a25261a2ca45c2704c06f00d238243158e04a4bf413c1854dd79d1a375c0b98ecaa4bb01b403580691bca3a5c0b98ed4a4b71eec223525380d6494c92d817702fe39da92dd25300d63aa40b98eeaa4a7494c035806924b337f40ba8db0a4ab395492a8d9900d601a492bc16d1b6149560358e5524a701a46e04e5f804a00641e6813e9cab397c0b981791ca9397e72f816f1ced494612c873702a946568ca81a8a49f05cc776524d934e492e2d78956a49325b4923c5af129545ce1e79172a48b0f0c921c1b7039149067dc8346a47f01b403583f9066e0e3291ec14b11f53a96037806b00d23a946fb81731dc948ee036806b065e0e22753c06b00d23a9c6fd81731dd148e643a92378b5e21ba91ac8f1246716bc472523180da01ac1f78382a45f1c243e4922d88aa001c03a522b85ae3f4a374c6e904a53ece0ed81dd1f6548a608c810f0391489e1e083b4a44b079c2ab819102c5488e104922185ca094a90fc4f7215342a43ee521d8996124422387bd0fa5486e35686d8a3130fa48c4521987861b1290bc59d035948560ed810502a9484e21e8698a4230b7412c520f893a173a8c8c1f922aa1ada8a6c4012299329e2c485fb233a1412646c3cf0396073c0868fb08a1b32342e386e10d3e329c3008c8d0d3a464429185c722d2402488b84eb21f607a417d920f0ade01bc286520f991a402427590fb05f6142c87e4ca7994e16b46324c8d8d3e1a84646520d872a10728bac3bd22e9482e41e880d0c3d48261de86c4a40f1abc34c52058cfe0d22901c6090c3d47ae0ae86af23d50e4e1c991789e4b1ab41f78f24a403480440286210cf619fc3598fbb069148063c78843069219f435951ff8d861aec20f51fd894a13128b3c60922ce18da8fdc65b0c1e18da8fcc3cf0cae029416651f7901220a28fac6090c4245968b28812858f09041635109a21201da3f4c7e923e71fbc2a551f187a21b621a8c3c506a147be048808d0b4d47b62158fe8a3cb0244045865323c947ae2c68568a3d320f47dc902aa3cf160c0958fbea3cb141c26151e38d463daa8f0c62123bf20143c751db811602340e651d787923f628c8c091011a170c2d34fad8d523eb28a7c3c9011600ac00d808d07420e6c8c84fb782820da2792c6e30db539261e58e48902b0f1c045808f1e491e8640a87a091cf0da447386b29e4b0c541664f218c121882724c241059d2436351890c92931b8c8ec490d86d21ad4473c6ff108d238634d914e9177024404685230b51071e45d802b018a05840a0808b011a476c4a4890d11ce24f447081c6927b0314063808b011a100c495c3c90395071e0e388f387921072473c08b011a221e36181ca838f071c3cbc69b1f6d071e0e383cf1fb1071e79288e7038e24ac2bf90b71279071e35183270116023c04683d31e4239241b487950f2e071c7dc87b1023e10241a382b3110d239e473857f11e642de28386029e4b023c0468ebd1e4a0e9c7994f018d460c9c1e98fb2921b00ac0628161129222ec0638fd90d860f3c1e483cd080624324a4c08b011a062c0e3490d8122022c00d808f120a252445b83d31e42392414582b513ae42dc78048bb91762492470c6bd039522ee045808d039600ac062816123ba04e445d88e10642047c0b4890d018e0f241a384030f22211c7af857f23ad4776045808d038d476e045808d031a071a8ecc5c70bfd475e87d8914a3ab088c1128698a3a7021c16a8722a3a3019410486e6a39f135c215862b08b94736315845aa39704143e351c9a2d212aa8e3c08909aa1f3a8e2c209046d04ee09d8358a387178c2dd44b189621b128e0c2e90582085c15251bf995216b463351bd8b5a32ba8ddc62723733da4359519d80d646728dbc52312e546d63048624a367463c06b808d077146c62d68c18a35f16b465651ada27a18e28d5c67723531bec42151a7a2aa3d7a8d2c5ad1725468e8938454a34338940bb8e0aa33f1f5c00b519d80de159a1b6c4ef0dad0d961b2867d06d9466e1589032a333167424851978c6a124a8cac74923271c5404b41a783b604140d35191827e073281ad035012942f602590bca31f) (ReplayFast.packedGroup 6 0x14f219ec3210d460d9a011c3c3076a0edc011833d27c9502609f92baa80f16bca02c5ad182948ae315922aa7eb4fd459a94038b562c72996d32d1181008e046802327c550062d58c4ca7ff4f641d9429d804e089c14e80d6a7fb16ac62753e5a7ca4f7a9fdc67918ad4fe6046802d275d4fde2d689f4a7eb2cd458f53f38b5625329f8c48503414fbe19092caa7db297c2d68a44a7d716ac51c53e98c1e196c31c53e78d461a8457b53e5819a0a9a9f1c3b5076e023c9ec53e1811a023c1db53df87864f6401b93dd83664eba9edc3c3278206cc1e193c1279a06bc0b153d9867a0cfc01b53d78d461a845b153d3876e0ed4047869127a54a5e94b88b4a6b70c1454944c5a6b613129eac30508114f4e37183e91f4e0edc9e8c2f50db14f3e35086a317054f3619b83f90d5a4ec41c653cb87663e8c34c53c9825e3f7c0fe53c78dc60fa436d53c587861de43d8840907a20ecc0e7828901260aea9bcc3e322ea1abc9bc53c39f42035a9e0c33707f20ed29dfc33707f20eca900c23124d614ec90053bba7764ef62d785ab18954eee64b8c548fe33ee43f853b9860a4ede11890ca9f773eec1a5526b846246ec93591658cfa45929dac1610add4ece56f9371172d4ec67ca83b2a75f0ee41da82f3054d4eb634a83b2a75715c435b53879ed21ac28dad38723694ea65b985ab16e94e9e55e85ab157d4e9628b8abaa7471be435953a18b562fe21ddc33707754e7e8dc9202a6a34d445fc539d989e16ac62c539b988e16ac62853998b5a306a64bc5ad0b5e325a9cbc3212505326e2d785ad19352cd62d685af1669433619090cc8f571eac41d53958c0e47868f0936ea72708c49c8c6070d3e3daa9c7c3210d4e1f929c6c44f0c594e2e2bf8b42a71320f47dc83450cfe3daa7aec2311e42204c402879110863d729c3d1df06954e162d78c24a70716bc65e5381846240a68148f5ea6ff16bc60e537d8d6a20f44068fb9236a14ec1a553799f2a4de29bdc5230d5e05742b45379872a4c229bbd37115914dd632c8636a6e71a7c359537184624dbe1908344a6270f0c98952138876484a63dc5750afe31ea9b6c6890d894dae1de833707c60ed29b4c68f0b494d9e1148f6aa6cb0bf41645363887a186a9b0c3f90d5a1b6a986d30d0db540a61909028a6bf1aac34c4b5ba0560d1c1908b5aa6570f1c9954b5d8d6e20f47dc902b068e0c845ae535d9dc61ad27ddcfbb0d6d4d6e25584df098d4d661ca8382a6af0f4c8d35355834a45129a9c033004204fa9a8c5ab17f54d3e1908348a69b142406b534ba4ee0bf49a4c4f325f54d0e0149342a68f149401b5345a06e1ac29a1c0cf09554d0621e84aaa67f1b8c36b52cb8c1e1a7c965513d8d3e44f48fd533d8d261a342b2533ba0521ada99cc5070c0117ee28385faa66f20f435b475d8eba103a771cee310794cd62938698a66716b464953318d0a1b12978d2f103414cbe01380cd05594cb62d788cc844345141109026a6570c54168516f8d4a45ba994c44d098d4c9e3c88346a5134a247af532580fe066a10ec21d05e20ab2991c579146d4c8618b82d09b1336242f185ef1a71362669b85e71b11487e073921ea32316148c8511583de445285fc245217d40c60ec9030a21b07748864fcb83ba3f2a828c10b20a14b8627592e0a58f0374963522f81ce48ba90ec427243947ae29191eaa2fb03b48be507581c641d28e1c4cf238544ae0f1912aa2670b7c899471785aa1c5a974c6a125d13dee0458f7aa5af195496b521783be485a98fc03f2389473626d91cca63b038404b49498b1625228ecc6e123b1457e1e1915ea637038487c428d85be0a32425c0eb1095212607488489083134c420483985c220e241bc067106d20d60bc8834a5c7132c971516d879a45b2912c11324494c6617c825e9f1f0ef47c753058dc64c12980c33126010e4e09c83929f47190c7d1405580aa092298bc62b0dd14c560db85a6a62706dc2d2869707714c46042808722894c3e27882f501ad4c3634883b2857b08c415e530b8526035a984c33707094c1e2e186009197232c2d688c2a60b0fbc90d53038b1a159a980c3bf07651c7e38f8001001e468a874c6ab21d14bfe3e7800f08a944f689e86b4a5fb05cc93d52fb8cf24be68d486b6a5ef039437452f59fc601d288ec179007a4472979c331077e0ed2978c16721ba068a977c2b1200144be27582f50c8a19c2374d12f0dd148461079210a5db1aac29185d10ac945a62e89168a5d71b8436d52e98aea14442a652e79caa36c472a81751b81207e01d881e9ef701a40778f7aa5cb08241718250a5c7109c24852e18c8a47227cac21d1f29207e06d881ea31307a41d882f306ea4b7c08981690806064c7d8852323121aac2b252df8226408a96ec6530c2e128c32452db865e04fa96cd2d917f615d461252d98ae615e460252d785360b2296ac3c925a71b8c20e50d78096435a968c5770af615f462c520b8d3e181c90586b2a59f4b3c4a7857912954b3e2bf857512d94b3630392cba5021aca910c62b24414b262d284aaa58f010c86d52c58df21ada961c5f30b261772960c1d501d21f1a2fcc5f90d89474e819877323a54afe1ad9176a05b078c7f2c54902a11d7681686b681330adc10482d71fca026420287130eba1d8c8e2825106820d6c1d151618786458295ec305081d))) (q (q (ReplayFast.packedGroup 6 0x10dc2b74a3987862ff45609439036e46dc9e08c3b16ee1a842bc8f5f108e1ed451c8b2115ab0c84a0a4a39a5e60f449ea8c5e9307008c4bfccb70b5e3182011c023236e28e464d8ad512fe477c9bc94671306325a4bfcad5004646dc51c946712fe2b5464d8023236e325c59a8231236a295633e91f4930716b459a8b8d04621a8c8da497f95aa28e401191b728ce2b5464d8023236e28e496c91e3192e4c0414483310b5a32643be8229043629541c8877d045a08cc18285ad12fe260c3048b8d0d464a64359939f07b20f6c41e88470a6a110c297881b10661ed497d8f97226e0cac2658fe8a5b346dc8f183f907a24a64a364a55a84a295294cc3050b5a2e3435193a2a3c746dca024ad59936008c51c8c55157e182456a91df163e4de411891e316e9477e1e183e927a606bc8db929895ab28e462a8abf07862fec56a8b1f0462477c5ba93bf0512315c3bec77d05712b5651c8bfb157e326c01186ab07860cc496c92f326020a2462b8305266e2b545ba533798aa18243518f6b273e1acc1148441107a210c1ab881b0df606fc31d944127f54b665fd83d107f22dd4351940d18ad326e01191b71472326c62c4a398b5e28e2955c7b70e1d498e40292aaa19b176436b4c45827a09141ab4a39804646dc1e18c45219a4e9c2d59403277a08c48ef8b73282628e42c2944b266d433601191b707860cc493193d307d206bc8665263988a008c8db86ab078616ac9d38bf92836498c96c8ad516e54b665fc941b06621a8c3598847107e1ed49e281392839498e2d58bf906620f441fc919128ae28e435181390d6620fc9e24ed59daa1ada8e9c2d523a531bea128a24988b008c8db93fc95ab0e449d84023988a0f0c01193d3036e2b5493185ad18dd498e011937d15aa0f0c9e981b7188a326c2ba851124c64b642d68b8ca5b330dc3048c96a4c7311401183c327a606dc96c8b34988b0f0c01193d3036e2b549be8c5518b22afc61c8c4516ea18249e7851725b2498c58f4ad58b5e2b5261bc6a3272d2b5601183c327a606dc96c8ad5186e500a9bec3e907861ab49ed8397276130de61b937d277930de2d58c36a6fb1a842bc93eb0b562af296cc02307864f4c0d781b707d24a6619890cda60250b410b8f8a95ab0f0ca2d93d280472b5401183c325324f6486693b725b22b9463f8b9d046215d481452d9a79e18248da823115962a5c2ba8511272d46d69be85350a6e46d2866cad500464a641e190cd278206dc59a50cd95aa008c94c8b2d0a224f642ba86a1168a18245438afb1ebe20f486692d910654f661e18cbd15d2320c5a4823128de4edc5d0529998aa316455f8b1f253230e29dbc3f90d5a4f6c1cc93b0a5b30c7c9e140238b5e2b54a3980230b56500c9de93a7186e4a6611886090d423daa011cad525b20f0c0db93c127861a5c2d4809109425024a2893d90046230447283d111264a649db53c3836e4f0aa39c3c3159231ac594823128b64f048ef8b7ea8b706dc9fe52d9980a2fdc5878aaf18024b6435093eb84624e863588ed59ed23c8256ac331284a0f0ca398ed527d651d4a02859127b6516ca3b85ad15aa31bc5c68a551932052c18293a0a8ef160c2ba8a48a8eb4faca398c9aa7d73b5462b8ed5157e2fec1988305284a30e41e1859127b628eca2d8b7525a2052c9d0cea905023a8276ac5af06625094a39833107864f6ca3b93011f2a4e84a2b947527d616449fe86a30b0a3ddc0fc93bd108a182439f8f6b04520d5c08f818106c63b52a3bd3db28e60f449d09475a7fa4faca2b858503f2469aa39c3c3036e0cc49d7802728e30ee497983fd28763e848c7546f8642182428890a28fe30d1c3f8854aa8d751ac64c546d8b5a32629d8c33727624c22a35c5ad18ad498e118832124c54f761e1803127b951a656a85ad157d428e35490a326dd519e2d68ad4a19b2cd42d6823118de2e349b786a92199519635483212145518e05181cea7b306dc1e184a128a24f62a04c1b728111fa60a587e8993f327c2d68c5ca8c316bc62e545f8642517609583468fa71bb426b87d30921516e8bd816500620cfc9d750c180b24302a2cc305281d51062479440a8af16bc9d454558b5616bc55e54538c1218e23becf210efa204aa28c13701460732a27cca1289b16b462f544b901a08c479093bca87316bca1c54498b5e4e9aa00c5af2801477e9b791df1e41511e2d484b5039551161909443846247d283dd07b0cf11ece3d98408a88313cc260543f8b5e2c92a01c5af280550f60c581c8a78750ec1e193f9275e0ee41da802705e60ff49e1543b8baa12742d354098786502419f9430a8130f0ca0493aea87316ac62345678bb2118c2b3543789d217729a6c4eb242612aa280c501269950ce9d783b9006250caa1ac43708c950ce01a852d23a950c60e481cb285f014c09f47b38df61ecaa0bc11f282d50b61f49301054e035417a86e321d2177436e542b8a4a4d7aa14c52508c210faa13c331284b0e7c8b654238a4a1a62a10c1bf06ad507e2478441097d507651c940f283731341828abca8330c1433b5409803e00c4a04541788821bf29e9c3e927a550567df811f0391504e0ae93cca8230e840d1540f83f2103a8dbc5d1236d503618293a2a35b46b4359540b8b5a16bc5c6539d99364e72940c69f0c1e4a047e153e58d461a7c5bc46fd8dfa) (ReplayFast.packedGroup 6 0x18240118c4504662af45408a911ebe30dc41e93a50b2e206c9ba9008846723aca218609118622fc57a86a31ebe4e849cf883d046608b428e883291d72c749c08b72913716b4407d33716750d7e592835d958a4e045bd4029a78600a419f802306ba14341af882f101e16b4655482f8b5a2b72407d1b50a5b16b459e435f98d22b1c7ae8b2686bb4f0c014833f06ba0d7c29685ad1676480456d452da7b20f0c9fc80230c1216b42968a85113a1adc41e880d240614bc61b882f101e2a52296c609060a14b42d6802307864fe44178b2b0d421ac442186fb0cee196c59c435f86be2c945628231267619fc8f1435f80461b84304835f157a2a0435b883d1036226c2e3900926c2196454886370b2e30da44dc89327b24e9461b8a91101f1ab49d8435f8c120c141af852d8462478a1afc02306be402432c852c86bf2c6c35086b110861bec33b865b16450d7619f93c300520d742d68b1318323d74559435d961e30047ae8aae80530cfc9e1802900461b841ae835f0b5a32ac5c98adb18321a8c7af8305108620ec41f93c525f61bec3f7813909e619dc52d86592012180463a85b10a223e721afc35d00461b8401483c327f216b4499835f0a1a2e547af883b284a1fbc52e8507105e31dc32ec5110296203c2a5435f8b5a18241a0835f1136227c54a86a31ebe4e8441e939f088a110c297883306520cac37390ec86bf16b49ec86e10bbe0f0c1af88ed0cba2b542e393d28cbb23bc47583050d62210c42394250df61ed45058f5b0cee4af47cb81f30cba197c2b6435f860a16b430486a31ebe4e8441e8843108a211c41f93c5273e4bec11986fb0e7e1ed408f81390a5e19dc20488330cba196c1af921f03062962499c5ad0c120f0c559893716ca24cc35186b1274220f44228229046608b4a12880d0e7e0d5c5149203023e110c297882f1066301c195814b0dce06040c1870301c601da21ec5130a22301a014c02918d230045628c4b060a2b14600895d07864fe401193d906ba2dec3518f5f235e20ec41f83d10fde4f1487d8139187e4f546378a4080530f0c9fc80230dc24f644c180290b8e40249e88659087a31244b093b698930c14296d2f90ced10f649393b680530d744c193d907864fe401180290a1a31345be8c4112c23d7c28b883b284a1fbc2968a4280530d7401186e1078600a434e86b12742210c41d82290df61fbc1ab8139087a0c147ad867709e6196c3008b79187a312451f8c6f8b62145c7ce443d97f22fdc5b08bff18de145c89e814b0b2a152a014c35d27b2008c370869b27ba0f0c9fc943300521a649d383d107f6329c18291af11ca4f5421e85cb09564df45bc91db8882482a8d7c6f91ebd329e34d80290d324f645fb89270d424f5421e939f0b9612ac220937c93070d749ec80230dc21a6c1e193f9157a224c54886a31ebe260c9cf883b08821fbc65385c720121aac9e8934d26f9329e548889327b24e9455d852d8296152c2d893d486bb008c1fc90fb0a590cfe19f835c98f3162485b433f804631e4198833f07861b842e390fb07f60ff465390158b164762653d015194d326e1e181b7288d31e619b83310d2e008c62291db193646bc8ed8c9b0c1216b463c85112765326e6218ac918d62dfc64d8c4ea3b72cfc2d68b28a02b006c09f91da9937145c64d4fa180461a5c622c5c312e5297e1f490fa905f0f0c417435d94be0d72579caf304622d5a52fc02307864fe4417c5c727b21b849e88ca6905313a480a480f8b6218023f4c7d10fb50f9e1e181b7076a0f941f385c187864fe401181b7275e3e8401380d7093a170498a435da7b2008c37083c327f20d741f492d9083d0d763f485ad277a2b246358c050c12203c34e86ad16fe319c1ae8c6c901f31ac3048c0512ca2b249ec93c300461b849ee83c327f24f34594869b286600a49d3869927aa31b41e883fb0b960c1420493410f5e4df440689588fd34f0c60d8cad189e2b7c63c86090a221fa434e86ad195e2e5c654835d860a196c33b8827105220bc419880f0f6a18bc1ae84088fd34f0c6278c790a2232b4304899b27b2008c37093dd07864fe49d893b3167e1a6c622943300524e9c34c93d507f610f42d885cb27be4d0410c937d06ae110408f8139189e31e45cb87e914bd326e3048c9a9fb73f6c8b853d987860ff40d783b4a7ab1b841e193d3a7a24eda9e6cc431592259463593b10c12326c5bf53b180461b841e193f927b64f349df83f924360bd49d885050326180a9d9cb9728ca4eca96cc3b305d20a9c01385050c02172c96c53d187f60ecc17a86dca79f141c84653a58a264e929e5c3e9073610729dec5130a2e310a9dbc5050c0110f6219843d26f94e9e9e586d88a5b0e4c9ed4029835e1b841e1868f0a5a00a4219843b26fa4e5e1fd93d107654df637085050982027c30085cb01ad4de62bc8c3aa66f2e4c9c08adaa5b30c6c06b5165a2ca18828dac23123694a660db83b4a3c7498c31051df8b5e3122851c5790afe2aea65bc3051eb617b42074c9b84620c848514c9787f21ab49d84b8d83f2052c73b4ad58d421a8c5c04a39847e091401b4983a84a2782011c023147231449998983004628e46288b8d16820f0c0db91b7278231ec9e78ad517312e36999833113460f0c0db94709473008c1e18a3927a606dca1c4a399306008c2d78a38966b)) (q (ReplayFast.packedGroup 6 0x18cc33851a98c5230da8d1c0cf019a18f43384da9888213cc24649b188a2114c7f449af890a11fc7c849a78402268e2d7896493030e840d0496d8b5e23024a7c5af0401244e1149170840308044b6894f122623c6355806f00d6148c47846ff8d5e1bfa489c5ad130123c62e8856e919b46a435946ff872248ea100c201134d0e26036806b0d2a1a341c44201840223c44d886a10d6620ec4d186070dfe23344a7923f0a22244c43ac3230fc91bfe036806b07220cbc3568388840308044d886a1029621d437f839f0d66233441e83211f72268c1a3920b0a76253a37fc6ff13621a840368069050e0bf44d8806f00da01a4359883d1086203437d89af134645c433b920b0cf21984026921f1bb618ac6fb46ff93621a8411486b3107a20348b889a2840308042b886ff13621a84358883d108620ec40686fb0fde468c4a7851125d2152c26c8da9135e269c4d1862b22e219d46dac03f243d36a62b889b100d601a46d88399073e09ec23f88f1119a36a46da89a30c3a30da8d1c2011d1b14fc2c84939899a487a100c9b100de01ac1008eb10a7e4b3a100c9b10a7e4b3c9fd8201073e23341cc88f1064226c4350806b00d23efc08f819a84034fec4d886a100d601a443a857d1b723a046cf80e304020e6c1a789391d1a3d840f9803f107601dc3f78703129e1ff428885ad0a96215e26c85b8840301ac03489b110ea15f49fd8dcb0d42233410083a31f7e0c8c91f8912840326c443a857d00d201ac37f93fb119a36e474080e310ae017c202839511e24ff40eb82e304021d4c3a787070ec61f3c03b845323454ff6190890d13614fee4d8853f00d64b3c75446ff80da01ac74893fb13621a8429f8399073e23c4466832106d61bfc42392cf0d694fee035806d136214fc43a857d0b223a5a8c1d18300ed4fe603780690a9205cc6ce53eb8a92000a9f1c32707a60d9a9efc80d103645c4a29822905120b228a3c3c1228d4eb68a4829b2759452632a9148a7bb14fc96789650ae626c28bec2db22f944ce0ee9132a7a705b49e953db814a44825b2c3cd16c94f5637286009ef707c47bd52d787824b5a8fec65323f90b2e06e82ca9f970efc7e5409981b60262932c06524c93fe60318ff89f67074c7d950b185ba42c2942c0e3250949fe031927e9feb18ac7fa9220a7a707547ce522f808201d28d1c00504a5000e0b9922f1efe20b4009800323454f4618c831101ad4c1e3709306a79b0f2420f53cb823e45ca8b5c3cb22d5469628391a4a78b449436e53c387961b128d2cb7b0dc2469430053b78b9a18028d2c5c323493dce32b8f72a767455435953b1893a168a9d7c3f307e2035a0cfc07f02ba16340cf53a79cd637f40b78ea8a70b023404885a8a6fb0e1c131838c94b3296460353758d1e1a4408e534d82f205b46d753418e8a1c1299bc3c9039d173e2d185a90b9e07ac06b53358222073298ec1cf0396043480252f980b604fa96cc33b1f61495e01b81b327c5483635794229cab0dec34c4d999caa370492b8d98a40f0ac42045201811a023c1dc51cb8b5e2ba272cc0911cb146d60f883b4a35f0f340d981350399457655785af15692b4e0da8ad2a1db0ba415450e78a46481a85bc1e702c5420e023931c9f970cc41a94fa183ce044c0b04e6783d23ec272cc42f006d367e6e58e671b3e05cc72c4f9d81fe054250cca190afe28526e5cdcb1b7205e47404dcb82da05bc6e54f9585e60ab27aec389070a07b40b14cab837e068a653c54923950e2e1c58382993706c42d24c6fa70a3012624c3891827045c34c4c078d5e4cd25cac135006d2e4e1998335006d296619c8a5896e715642a8869894b30cec01b4a2994b228a25b6c0a50985207e6fe881f1c952d9609c835896933ccc79484071dd51c7e033871e965706c42d4415f82be4572592c5ad17b5043e08781110d312c761078fca95ab035c04e8c8c95a714ac2d24ab3965216bc5a443e587ca439a166c3cf013a0c641664a299452301252cca590aea29642c18a26952b420c20f4a5585de1b62527c609046229547b54983930615d42c18a4e94b715f45214a5997ee15f45124a3198da29ec2bb8c909453304c2bb8a34905320a42614a0b8a6a4e7a4f1ca0b0aea160c4f14a0b957615f44f04983987e15f4520495d8dc242da499c27b06ad23be0118507005215c4949489b95922b4c2bb89ec901f15ac87a85648c6f2db4518814b181d14368bd81c886bf0a241af43e7836e16a21afc48f0c750d76578823116a10cfe1148286853b182431b42338a0e1232014c02906ba0a7401180290dca0cfc1e1823306be0f9c34b868b0d8a326c44d43e786be0f9c44d429d804600a437283c3053a1a2c3628691063e1a5c19f8c9b0c121b9452f83e9083e1b6417e86590d6e20f442186fb0cee1434419880f189a145c620480f8a26144463b435d80461b941e183e324190a76011802923ae1b9419f83c327b20fa41d9841f05123e5417482a70d6e089410b883d1036514c32c86dd0b960c6c14e42338052008c37283c3279500a619f802906620cdc1198fa1101e23ac2d6835c91d716b45924233846600a419b8331063e0cfc47589330b5a23ba499d4430b5a182454a86a3186e14bc9cf48ef8c122be43518f5f273e20f4297883291d73e8401448bf82963aa2119c029067e1a5c18f8331066e) (ReplayFast.packedGroup 6 0x31646288bfb163e056c23193e528ea0cf455f8bc1059202749854d318ae236246c38d348f7303cc238847b1a62012c3dc4d3199c634bc6a78d5f1aea038c16b9317223a35ec80e8d728f7314e43dc8ce51a6201e407187050e521eec00984468f7314e421284af088e35dc3dc80790f863cfc6734d7d8f861ee26bbc7030e0a1f0c3dd8d7d1aea3cfc6bb4d7d8a723aac22384271af924e6a4984b3127233746748ce719ca51c42f784cd1ef23cfa49cc03d00f21c0c3e189391e7e35fc2f784cb243d24e66be8d830bde24e2a49cd3119aa00f403c87030f863cfc2598d32a9231a242b08f8522f64f742d44d878bca17bc6c352b58d824ad2933d2671e7d523e2358ce2a91b039c917548b8a6e161a9d9c6a32765522625781ce8b93521435c85ff0c061724282548798a6161451f4a638afe160c53147958afe160c533433d87a60c843608141287a0da40d287950f3a0cf20cfc399033d056e0ad819a838f1a2c36081c6a90b1a14344806b00de15aa0e3d201038d292e2c18a4aa90704ac53d548194ea04ac5a8547f80963aaa05cc0ed017151f6191828b075946b6307865b23594d961e98f5908120a249b2477d85161df2087c10f006d44ee37183c707de44eaa3dc3e9083544161e69104a3e30c148f85479860a1acc42188470df61ed48f8c677081219648f854758462459252cca59006d4c562529314a8e71aac2ed86daa36b07ac8da4e8383b6074c0ef8e82a8e3039407480ed1b9151be0ed81d31b4d3b7e07380e31dbd413e8279048a8db1abc0ae856aa79303fc0ea93c8a8cf134483154658ec21c44849545b87224412a2bcc8f14ea15dc633531789b64c5aa28c54527a5512e06d8076a88f075c0758724a88319c427886daa8670bd415647019eb20f4c380542d8dc64ebc36d5259841e3fd626d8ff49383233433c48dd938222dc11888dc9d4349640bf81731d5137c66f8817f02e63a826f8cdaf02ea37c2a11c105035140e681c8204a83b1f8c27b541b83aa05cc039504fa09e0c22a0ac42b09a6115a9a6c32707552ab6545902b155937fe0f781669b2f37fc9a68d96a8271d143a840b985b602e23b6c20b05621db2a04c1d31cd941de0ea9077029d3f360b68e188f83021c16a82b11f991c663e08718a19303ac86450b7822642daa02c051027d4f76273843508c94e2689a84572703003c9a0c0151fa519ae26e866aa65b018c032836aa61b1cd437685191f394bde0858164a59b07b40b3528d8256490292fc3bd07ca4c04837841aa2cb497c33d9164a4bf4e24359524f81ca497c03b5249899613e202ec05d0491279e91b89e70afe2782923cac915d216044f652378b0a160c55f489b93c6226a919c289219d47461e2838f220946a62e89122a2730b5c97b50c3983a421e2d78bfc9f4f0f0c1da868b076e023c90c86530cae3e9a83ac2a10526008a831c0ed20c5416603090588f0f03b418584f90fc61e1a7cfc03d0202038c0d4934100e93e3e0f185431f393dbe07b806903e2421a79fc4d30856115279ac10103a606a2799c2a9054a08943244f2f8bca076483a4729807a1ca2776c1e321853aae2128e818a72111a6ffc17902e6394a19fc2fd067d2e362c88d9e8af715ec92449b79e2e0d8c799498781ca01da2bdc2010b2248dc0358069004a00642bd898693270e549184987827e367a4b6c06f00d63a042a48ef892371a847e049178e1201d22f0c5470fc9033e06785e10d564b3a2f0c0cf0d564f744be43e78d221a3c0db8973078644e2067c9a707ce033c2d2c65104010cf61e99402819f080406785e1040216bc19e86ad11c90cf610085af0d3a1ad442387b508161a444c340cf8d5a0804067896c829b093c31740cf8402492c1009233040216bc100869d0b4a245c06786b5123620f47dc936f00920c8441d879302d61a444298987067a0da40a6812f0e4e47444a885192599261e1e883d30b562424445894c923716bc7df832111c9245e10083e70ca316bc49345a584021aac92343499d56493c6ff40cf87ce033c35683a3251a49543558870819f1ab4067869d04020f9c35a883b0f260e8c037834910c621b443d88690b4a0c8436786d31f7e047c922886b07a64f8c79a862b1e5d0d2634e86b510761fbc3c9883d1f720e8c348806b1d4a495408f86510b4a40ac36786d30692237c445c1b707860ed21a4c32102963e7c1a48ead06d61464444c4db04123fd2328c06b117a2e3445c40cf8a7e0f9c06580cf00d6177435683a30b4a22e4755814b10c51696037806d00d601a47558f3f1e3237fc776854702e621ec8d4886887cf169410089a7265a1aac96780cb019e177434e86ad0d6a20f440686e30d0a0f2436283e711f6195c44488f70c7f08c48b843e78d0a0f2437186c50d9e1a7435a883d1f721a44347863f0b520f9c0d286510cae222a328c79d0d1a451414485af0ca2195c4499381051626da31fc3c9091e16847c7863f2056047c25a81cc8c7f245c48c45a58d3a269c100932d0d5a1aac96786b5107a1e7437186850d1e18fc4c385a30b4a3dbc24781a523461b741e894031232237c48bc91f227a246c32a888b91164e0448b498787921ab437186850b561b1447683210ca6195c4c989872886227231fc6e30d0a0ef41f4930d0dba033c06692090c7e19c2a01c32307554ff64228fc2a7f7)))) (q (q (q (ReplayFast.packedGroup 6 0x79c70691c925c218cc70a820f22b553a607294e49fcb07440f681e903e2382c8c38fe51c4d3fbe0f681e91c1e3fbc7055497a92e386aa73d4e329cb48dc6c654e39c4a05fc70754e184de384aa6fc4751c3d537626d84d11c3e536e2378e22a9b3152422d4fef9fde3832a6bd0491c2153561338e18a9a713bc23254d183da05a2a67c2d905ce385c71480f909ca4192a66c4cb084e124aa65ce1729270a0470c5251874e06b212cc1e100c60d8c928900f20321d8c0088258a4a3002c00692509f1319cc07682d305ee0bcc7098e15292638447fb8f892939532616982eb05da384c70d820f06c6531e12c87372429304e08a8c12a98b03e471184cb099a133c7108e1f1c4e530e2b093dc9fc33f8403b54c182d605cc0b08e0aa97f14fc707858d1c4a066c2f785611c4e133c0ec85baa97b0b54158904f208e40ca81dc4cf207552ee06c8e2301ee11bc7078d8d1c4a52e60bf807aa1df43bc70c538f9c32098c70851cf8c660ab213cc2791c2118c68e78631271e3882a5bc06901ea035aa5ac1d705b21f3a0acc08705be403a0abc15702b252c60c98e1882af06440ab50739fc2095a7d4c2d705ba385c8398e1482af3ea40ab8e229f5305742668e778996387c9ee8e2082b305742648cf103460dec1b881571c461334a4c415782ba055c0ac8e7701ee3ea273bc15900d605ac1ad8e771b1a068c1bb8e13296252ce2388e1ea96302ac05b84c909a6136c7108e290122035c17a8e15041e52be1288fe100f552b670c83771c2546062199180a95738641bb8e0aa95307bc0b154a785ae133403380ed09e213ac7138e210112383c0ec85e70f9e1f640e354a5856238527b7c4d91ede389aa51c6310c561f2c7eb9222a943039c03b549f9c2e09fc70c549d85620c2aa4dc3771c315266a1a8e1ea92f0dcc70c529d810e4a72a4ace1522ee3832a49d483270d524631584db201a1d8c22b948f802a4882a41c0ed28230b9498b4f6f89a613347108e2301223dba9c7c4ad1c394e1e6c6827984f238629b5ce0f01f6075c8718e1aa21300040069108a0bf382c8d0905ea65f1b3490c53278786073a985d1271c314ad62038e1aa45b385c16d80ed262e384c916928584c63862916ce17099a03b4708803f00ee1c343f19062a31309bc70c51279c1e07440e981d903ae38347138e1b1f4245ec0b5818f0a7e15846c68e1f224e4034383922ca24f45ec2b091891c2a3e843b791271c260bdc13182670742384470b840304160ac41d29032a24f45ec2b091891c2a387c7d0818f1b1a14fc0b5912724b31b547145127a4b247340039126a48f488470f5237850a386273bc18f1c3118c6315842509b611721d7c3af079e3e6227dc0ed09a219cc27d455f8b061614628455ba6e61eac318421f8ab6157c10f41779dd637040bb8e768c63181c318501b81c6406a8f6c9e7248d458e2b186989d47148c4c74df59d4637d28adc3a7052142a607390a9249145660ea854502a54476268908aa237492431a87db0fa2124a821c1db1efe1d243aa8151208606a2845c0e709fa414c03a507d8f8e49fc83cc01308a93f1657d8a9704622e627d4c1a32236066a724c28b1bd70c143804dd19ebe3ea47ac495b8116023c724487d90fa160c4ad487990f2160c4aa4dcf8cae45626c9c03b20fa512a6c8c517271d363e26991ec93a7023c04683371f0d0ace6c882b31b1e0ac46c942b385660ad46e84921811e02341df9162906f20dc83c9216916722cc4e9828b124136466c88dcf056e37aa7dec24116c93aae901939f102619f49934d89859e0b44997906e9b0f4e1c901463f879e18fa6c1c65706224f44282849d098535fe1e58241059135ee2e8908a9af316348ad4d778d362d5ca418c6c893f127c3244d758d362394434812b117135ce231856a9ac3039c0728d609abf0824108834484ab082412a4d318d463ef49b749398cfe0d123f9c7c30fe51e6e0db936a8c7f4f4420f409d8a6e0272110c0ed0611027604e85710d3608844fa8b1b165216148ec8b1e844318fc04e86c10d7e088451e8a45147e51d49c88d3113c10886110817b02fa16146958c610c7e08842ef809d0d821afc142827b19ae08c43cd92468c7f08842ef809d0d7e0bf431f817b0b0a31846368c670c0e24e49238315180a103c83d87af09e6203430f80a51f8924e61189171101a209c2f486788c7f02741108a3d148a290c51f82fd28ea4dcc4f08843108e0c5437d87b5144a19e42f7840e8443027449c8a3b18b231440bd8c5304420bf49b9883d108e20343da840f17f60c5431f89e6844324e404e8c591476314c628937328ea20f491b811f101a314436086bf014a47e40e682d10512069411482211e422f0414d8c549a6308a43cd4939813a15c449c91d9146d24e60bd8521187a02746218c3b28ea278c9b988470f6a24e417e8315081e28a249ccc3b18864e44114809d28ea278c36086bf0f3514862b891d8802f148400b409d813a0e8436086b912720a0c21049398ae2047ca0847b985ae094a19ec7112565071e26684f682b709ec66f409d80fe15c40b5811f0336068c1cc81c7256a09bc13d82810f7202740ad89390919056e2b886b90c0611aca48948f1a5e350c6bc8d3103b24a1204ec5710d72180c08f819b038e01ac0d186c10d7e1a6c2208539091a52446988c3916ea) (ReplayFast.packedGroup 6 0xac39d87090e42132406b866b1c4e48b426684cb1c3e530c710522d822a045c0c78709022638340ee8085015e473c709806508321c8401580250e76132406b866b1c4e33c4a5d88219c3e134c71086710fab190436786988cd7133c26c94bb1c3d1066012802b0e760364a0e80d709ca388a0c7c1131c1a07741e891cf1c26045405780fd004a00ac018873b1c52063c06c941d01ae388c27084e309be387c7138e210c56167420c88210faa19ac4208fe58c66489c70a4419a83a388c2718e2709be38842ce87490351063e71481131c1a07748e78e1300ca021405792f50e42403c3fb900d031e14fc20c8e1f0c564d0422e44198a7e044c70681dd004a00ac39d85610aae389c71291c32459063e0898e0d010a02bc0ee91cf1c26019497a87250fae1c8c400818f1c4e10643158e1f27ba11c4710846b1c4616749718e1c883302bc33586332569063e97a80332206387c70c91cf1c2618ac03281131c1a021405781dd201e1c1c80684191bfe05ac0c78fe51b1910668e78e130c56044c7068085015e077420c52f5822a044c26e84db09ae389c70f8e211f1a4f7295ac1131c1a07741e891cf1c2604540578031244e385494e802500561cec268922d8a02388a913c2ad244e0a9a8e7d49b239d3ea61388fa91b19473e018825e9f5309ac9164f9989320e948e74c0783a6383a057c2d3006202bc12f80af29aa385c16c94968e9b00cc01893190c820cec60394d285830ec470640af85a6384c1728e29015e19c470982e31c360b9471482c10ddb1b5471342c19c260b7470a82e51c521914710863305c6386c16083b11c1a0e9405b80fd0b3a485c3a687d709290b0670982d71c2e1cec01582d3015e52dc6c682e31c36009470780d71f52388c16e8e1505ca38a405b80a9006600c467882ad1f32190c18c84030676301c36a92b51c4e045ca698e0b27d6387a057ce1305ca38a42758e2109de387c21584f11c4e0b7470a82d71c2e0b8c70d80b1015e0b4c07e80310cda0a9c15682c1074a0ec47088e0d0412485c3a386ed007e53927d4c2e51c521cec2728fa8a56b1b443218698a047133c2d8873b19e24b7c1ba90231c1a059c08a85270a7e155c2ac8e1f0d324ad4710859d1e7e1f24970c7f70b794ad681180330e760dd40b392df256a385c8e48e2905ca099c70951c989d619048e452b585b60b5471492e11c2949fe05981e5224e0dd470d50a780c2178c267941d0f9e429a81dc1d92075461e020921ea23b0b942a4862b298d446626884db09ae388c70f8e21012220c23d2ce0f03aa0d6c06c80bb1c2e1cec038817301f638641b98e1b299e101c1ef87a50e0e098ca6b50e189a20b9c807508f89b618ac22b5043a83a410c70f9077899a438272ac33b022e3952821c5ef283a410c71384cf09ed410e70e85ef08f2410c6c68e29008205fc339911ca08717bca0e84f300de0bf423c846b1b1a03ec70e817f245e1c2438687550fc6410c048936b21c64ad41015043a83a388426584f6a063038c0bf80749fdf49fc22a47519fae484239dc7511c4650747f784cf1c4e1ceca788d8c8e771cec70f91192312384c3a88e231fde133c71381f11c3607bc70583631c1e07ac8c3941d0bde05d4a4f90769fdf1d44711941d1c1e410c6c68fef1c3607b40f481f11c16461c713908f25ea40c471252f5a086363439d84771c3d423e39d8e1f02ea44627f7c7511c4650747f790431b1a4bd4707873b1c3e4624709806503a20b8c3908755211e382c0f78e270bce527c101847729cd527e203949ea11f462470987511c46507497a81d105c6423a97ac7511c46507439d8e1f2312384c04280af1c1a079c0f481eb1c16386c71382590a86446623b8e24a087383c3a88e23283a46247099043010a00040058e0d03ce07a47058e1b02e64bd488c50439c1e1d44711941d1fde462470981d129e21c6c71382e31c3607b40f494f51c1638348c3807b20861c22a0ec0e729c93fbe39d8e1f1fde456e23c8d8c9fdf456c8c48e1305c6093c70d94f51fc63fba8adc73b1c3e456ca0e94df88d63872a0ec04129d9456e39d94de9fcb01d400384568e771d44711873b1c16383c07584cd03ce383404281d12312384c03281ed1c360b8c3e787d903de389c2f384f68e771d4471184cd2312384c0e8873b1c4a383c0758fe50a92389c0f881eb1c3638348c382e306c602147fc8173091636328acc2851f993f963a88e231c1e1334075800329c91cee70787511c46133407585ef1fca507439d4fe582ea462470991591fca53aa3a8d4e50ea2386c0f681e903e253d47078e0b230e389c071847b08e2387470f804125ea40b23a8d4cb29c653dc7058e0f01c607bc71381d1080e1d4410185e5090a38923a8d4f71c16383c07181e71c1a02140f78e272312384c171806503a21d443a790110f9e53bc26c8e2922b6387aa71c48529c553dea7b94fb82e6383aa7bd1891c260d8c1718e0f01c64ab488394f6a9f309dc70854f79c2209dc70b4fe39fc601eaa7ac1ed1c1e05cc70554eda9c64624709806503a23fcc0428e0d03ce07a4a7654f3a3aa0ab2a78d1891c2607440f781f11c164bf470d54ef815602dc8c48e1303a21374a6e8e2703de07c4a76d05f1c3553ae1b18e1aa5fb4bf4707515b815602dc8c48e1303a2034c2d884d51c4210d49ee846f20be)) (q (ReplayFast.packedGroup 6 0x9e60a78e1f09b64624709862b022e382c0ed808500c602bc39187251fae1f347cc8fe31c2e09e49108d8d002a001422e814b1fe53f8e08b8e0b2312384c70c814f1c3e136c0ed80af010a018c3918fd70c5609cc9118e109f33053c70f84db022e382c0ed80af010a4624709862b0a3d301e0a78e1f09b64624709862b022e382c0ed8085015e0d6c28f8917829e387c08b8e0b01fa0094015873b01b2507406b8e2309c6137c713912b1c4120c627185f30bb91c7608b8e0b010a076c07e80af00c63faa38dd1090e35190617682f31c2e3854a74929c82a3045c705802500561cec87280f91c3641941b18e12829f158c08b8e0b0fee00cc0a784650c82389c2a9811708f236348d0941d0a7e382c07e8fe302a11906a0e81171c16078c267915b0066053c232853f022e382c05780fd0c82054448b87c68c83045c603414f822e382c05780fd099213b427384e11c4e388471181e3011250740a78c070f8d150ea7d8d8c829f1384711941d022e382c03184c909da389c0f180af09ce388404487cf0e06053c0a585431c4a11a423b8e1d245e36320a7c1171c1602bc07e814f099213b427384e11c4e388471181e30112507480c854308ea38920a7c117029e3dfc38492371b1a3e6470986411c2e1c74390d4e900f51906015873b19e21904175883122321c847114f99a46e36340a78f7f0e121ce47eb80af1f1a3e6470b80ab0c813e660578b1d963a01da7c6c987163b0014128414f963a045c70580fd029e301e91b8d8d0e3b11d48d04641822e382c03180af01fa00cc60382ed05d2386c70a81e1010e1c74320900e8e6f1cdc9084c07822e382c05780fd004a00ac39d80d7296e03646c68e0f02e607540a78ff9122f3dfc0008916963b045c410ce0b0fef0754707474da9aa384a390c4cb1c5238843a686708e3b1cd485581548cd7097c232835b0a7e4852277c7470ec6083c0c7c36304a1045e08b818f1c520bd470a82ef1c2e0bec70d8e19022638341d394e904f638443b68457880e383a0c7c4ef0ec2045c22b8e1705d6384c1748e15041e491c08b84571c2e0bac7098065031e044c7068085015e13bc97a903d0c8350742b1c4711c4513be0898e0d022e115c70b82ed1c360ba470a83a705d6384c107818f01aa02bc07e803320221d1414881ad0c6618d42c984ab1c41115e22b8e13246e363403081131c1a045c17b8e1b05e23854a7480fd25ea443222bd4e9031e044c706808508ae389c26e84ef1b1a09e423c8e1e84f353a4315927504f113be0c780650226383404280af201e40343918fd70e7613bc70f862b2442147c00a800506b611747f9853f02d6059a277c18f0226383404280af20b20104a6f445788ae134426d94b31c45115ea74818f00ca044c7068085015e403c08b80d50066115ca488e1e88af1584232418f8226301c70641179c1e044c70681d3022e387c0c78e21022638340428115015e4f742ab8f8d08e211e47128e271c46429c6c64117822e38a401580250e76115c06b80d9239e384c0898e0d015e18ac26d84ee831f045c714802b004a1cec22b80d701b2473c70981131c1a02bc26b818f1c3e18ac277ce0f03a64e220c7c4570066119408b8e2909ae00ac012873b08ae035c06c91cf1c2601940898e0d010a0454057853f1f1a389c0ef859d25c21c8208bc02b004a1cec22b80d701b2063c70d91cf1c2601940898e0d010a045c08a80af006633c436886d50d32389c0ef84ef1c4213542ce87210e4a1fdc3eb85bd0a7e19c4319849929a610ac70f44ef8c824b2224ac3751c31115e8e78e130cd6158c70a84c900ca044c7068085015e115c70f84ed09ce13bc7138e211c52077c2ce86350e4a1f5c24a4457a39e384c33585631c2a132403281131c1a021405784571c5213c42758e271c42077c2ce871c88af083c26481131c1a02bc910862b0ed24a743e681df08ae389c21584e91c4119ae91b8d8d01ca532a2b1c4c9031e386c05785631c320dd489345638992473c70980650226383404280af0e421c8c80787250e923f5c80687d70ac638a433584e71c3e18aca4784578992115a335c1131c1a021405784c9239e384c03287210e921c943eb85631c52403c80680fd0062388433582ad074a485c71384ed1c3e18ac21584568cd738842648085015e019439287d70c6612542ce8e2709da387c2158492892b132424a4563899203f401884ef09e213ac70f8e271c42167490b842b1f31063e8e78e1300ca044c7068085022a02bc07e803107a207740c784190cd61d242b184c909de13c427587251c3e389c71087d70b3a485c21583a71fca12622b1c66b0e92063c20c81131c1a07741e891cf1c26045c08a80fd006600c44108563163a38848b192271efa38542c99250963b00cc0c785630832044c70681dd239e384c08a8117104219ac3a483d101fa00c458e92271c2a0e9c2cd81ac963b019467886330d9e1a643218b1c8ac7063c20c81131c1a021405781dd239e384c0328033022a045c41087250fae19ac3a483d101fa00c46788e27239238842ce9217074e385491386430c661a6424c842b1c3e158ca6951c99c1a4b248b1c0650c66191458ecb1d1c29208667888211c4e136426a8e1f1c42534c8e49162904333c4410856129a519ae0c78419022638340ee91cf1c26019404280af004a) (ReplayFast.packedGroup 6 0x383ca74873b00ca0b5c142827b1b1a384410484851c4a05fc883904906b61c0c384876b0eaa053c08d8e1b0daa52f47138e15023205468978e20823705fc08d414fa9d20bec70d811b83ae101c2f58202822f075c08b411983b2471a08bc407040502be7078d8d02e602bc22b80ab016a01b493d8e12815f045c39d80af05de422208bc0911c42134ca5940af9c1e363470b802b09921cec06b80af1c261b543d28e1b080e36340b980ab016e4a14708904f1eae5292057d2ad08ad00ae17c82fb1c264ab470d400399e200cc0a78e1f035a383408c811b0006132426d84d909a638a47138e210b421f542554003835a383408b8e0b015e03f4012802b0e7609fc713826d02a2055471481bb09e2035c0018e23204203dc7078e171b1a05cc960400382a209fc71381551c5206ec20c826d029e387c08b8e0b015e03f470781d500061f1c8ac8d8c82ab053c70f82671c2618ac13f8e2702a2106413681171c1602bc3fb827882a309b41338e13029e387c08b8e0b015e05441758e290c56096470d82ed05e6385c70a8f891fee388c3b487cd0c61054606a826d04ce384c13f8e27029e387c08b8e0b01fa029ca0e94e91c46385c0a882ef05d205547148e150e7218ac3a842eb84da099c70981171c1602bc07e82fb05ea386c70a81e106c641fa136c2671c2609fc713814f1c3e045c705873b0a7e1514712826d283a53a420c8e231c2e03542f9815105de0ba42ee8e291c2a18ac908927d070d09b608b8e0b0fee099c709814f1c3e09b470d82eb05da0bcc17d8e171c2a38a4043820f24550bae27781bb05d638a2277c1171c1613bc0a58063015e403c383807b29c913be1368e1b04fe389c277925884db045c70582671c26018c057836304da13bc71481bb201e1c1c3b192e5163a4e1c70844ef84ce384c0a78e1f015e18ac28f82eb829e387c13382eb1c2509b61338e13029e387c13680871c2a0bd471482eb8c560202136c2671c26045c7058063015e403c3b1826d1c520bd47e78e1484db053c70f80af0c56095a133c27f1c4e099c1788e1505f238a404380af05d6385ca7481171c16018c17b8e1b03c21c943eb83870f9e1d3c39187a9201e1cd406a80fd0e76383c20384ef0f8e20b47e6826d1b1913be0f0853f0bba177c101814b07bd0e1e0d68e0d029e387c2c985a110823882133c4ef029e387c1338fa91c51099e08b84ef09e609fc71381ad1c1a0464012802b00621cec278825f01ae1b54356838704ce09b407d44ef84fe389c20c81ad1c1a053c70f81171c16018c057802500561cec71184e31c1e035c0ea80f71b1a05cc277853f0a8a38942f985dd0b2616849398e2089df053c70f80af0e3d1066012802b0e760364a0e80d709c6388a13fc27f08234624709427f8822385c0a78e1f04fe38a431585bd022e382c39d84ef0832245c1ad836321de386a2dec14f1c3e045c70580fd05d20bb470a8e1b06c61cdc77644ef835a06cc7064419829e387c13f8e290c56045c70581e30a9202bc13c427f8822385c17781bb04fe383a0ddc1ad1c1a00cc0188087011238540dd8e2084ff104470b82ef0832045c70581e3029e387c2a480af01fa1f1c0b98fcd04fe3632208c41129c911763229432882353a408b8e0b03c6053c70f8549035a38340578033006209e43158e290822021c0448e151c420bd40ddc4eb0c8a0ab40dd84aa8823045c70580af03c6053c70f854901fa53ec3e34279a26a4e0422e41ad835a09e471491891c26045c70581db010a053c70f80af01fa0094015873b05de106420880d7296e03e46c68e0f1c4605cc2668ca71ff2389c1b184578daa386a208c2791c52045c70581db010a053c70f8063015e132427584f10e4a388471387cd082106b613c8e29022e382c0ed8085029e387c03180af1c2e53a427787250f9a06b427584f11c42389c208c42b0a9211520d6ce1729d2045c70581db015e021403184ef0e4a200c81e90112312384c22b8e1906c6386c1ad81ad04f238a436a8e270c8238548c48e13041e053c70f81171c16152413c8e2903b602bc019873b19e21b2c2de85930b3a388425586330c7a0a441d2840308221b12320c14f1c3e045c70582791c52385c22b91891c260d8c70d86d51c4e1524a7481db015e021403184ef0e4a200c01985bd0b2616747108645095513be08b8e0b2312384c22b83631c3609e4714814f1c3e136437644579c2e06b48c48e13029e387c08b8e0b08ae386c2778f6f1b1a209470744ef9c2e115c70d94e904f238a408b8e0b03b602140a78e1f015e03f480c85490dd9115e0d694e92312384c08b8e0b03b6021403180af09de1c8c3d4845707bd13be0a78e1f022e382c012802b0e76132426680d71c4603dc6c692ad1c1d06b6a7482791c52462470981171c16076c0a78e1f015e03f401980d505f60bd470d8e15074e13bc38e81ad09a6164c710866f095509e68c48e13022e382c0ed814f1c3e02bc31584db04f220dc70b94e91f320d8c3208e1a906f09e406a814f1c3e4624709862b022e382c0ed80fd0e760ba41768e151c36083ca6483a706c6447429f854510723e647138e250ec250743a28e23258606b213cc14f1c3e4624709862b022e382c07e802500561cec603827901b25074a74891701ae388c70b836309c6137c70d8e191c4e388420990af106d))) (q (q (ReplayFast.packedGroup 6 0x14fc70781530f86077c08d94c102fe0bac70c8e251c260dd42ab8e1b1c3e075c17192fe8237055c0b48e130376046c17183f91c35046e0b48e1302a63fb40ab835b1f9e3854015811b0376055435781df1c1e036491b8d8d00c2441c1288e11001a09cc3e7930903a60b020efc02b298a046a0ddc1691c26054c7f6815706b63f3c70a87fd0056046c70780f91c46055429f80d9246e36348e08e11220e4b94a6280b305ca386c71486d51c4e06b62f385ba82d3526c0abc11b0e9a054c3fe802b0236383c07c8e2302aa14fc0ab8e1f0aae15847128e2703b2470a0abc1530f8600ac08d8e0f01f2388c0aa853f01b248dc6c68003099a473479f8e291c4244bc70a82dd0e3e0764893827e82a7046c3a687030056046c70780f91c46055429f80d9246e3634a5c8e250aae155470f8e27099a076403d815702d60b8c70c90231c35046e0aa811b1c3e158471385571c4a48dc6c68e1702a6384c01580d903761f740b48e23099e178c27b4169a966046e70b81531c260b5c0aa853f02361c0c3e18fed02d2077c129801508b105a691b80fb0055046e91b8d8d00560364001873b023605840b5807a823748dc6c68e1702a6384c0aa853f0056036405e80bb000633c435781691c4e1574133807700f63844020811b0432460470e416985ae136410f81578056036491b8d8d00c209e40ef81571c45054e001873b02a6526c0b04157a0c20004a50415382d6385c01580d9246e363470c819304c63894708815320910556001873b02d252b40d681551c3e00ac91b815703be03ea0abc1ad1c2e0b5c91b8d8d02aa387c001873b02d2058c0ab802b01b21ba20d6c0030e7605a40d684951c3506b601580030e7605a40b1816b06b6036491b8d8d035a384c171910729f106b6001873b293605a20aac0030e76058ca5880030e7605a40b1802b018648dc67881a306f60dc4a1a41518af215fc5fb402ba99653a40a88e1f00560e1c0aa84ed06ee389a0aac387104206b40aa8e230056054470f806f2996462470982d7246e3634001873b02d2058c1ad816b085a1c0c7f68fcf04a2095c70a8005011e4f7485a80d71c42387417a83731c5110b691b8d8d0e42532a0d6c38702aa388c0a88e1f246e3634a6594e9085a382c0f18e270aa638948d081ad00f510b60aa8e230056054470f91891c26532ca7492371b1a155c2b08e251c4e178c0dd84198fba13da1c3c1551c4600ac0a88e1f00de532c8c48e1305ae48dc6c694e900061cec1c38e1508323874020826d20b21c0c044800d1fda1ff471093dd04a2139c1ad918f1c360d8c70594bf02c110660a8846b1c3d0e1e01594cb2312384c16b92371b1a53a40308087201e48dc6c694cb2312384c0aa8e230e0e09b470e81511c3e11a40dd426d808252820aac1512965046e001873b02d605841b88e188057054470f856304da389ca6591891c260b5ca7492371b1a046c01581551c36054470f806f09a2132c7148e210122438a136d4cb2312384c16b94e9246e363408d802b02aa386c0a88e1f00de1cec26784dd09aa388c7148e2105f63ffa015c11b1c16054470f806f299648dc6c6873b29ba38a41368e27099e13547118e211ffe00ac707426d82a2387c2a994db02a239da08dc1511c3e000c39d826d0236058a136c1511c3e000c39d815702d2046e2b08e27099e137408d8e2283bf18ac08d415182a2388ca6591891c260b5c91b8d8d29d24c5c08dc11b1c51054622794cb2312384c16b92371b1a53a439d948304da133471481df1c2a023c17a80d700d6382c1c384190112054220cc0610f9e403c82c90610e061d8c002807b029609421c3c1e1085a386a0efd1891c2648dc6c694cb290638a4227826d070e386c17d8419085a382c87e808d1c1a077c376442d83c61bb220cd1891c26083c04384cd246e3634a6582d729d20184001873b0f9e403c83087030ec614fc03d825102d6052c20c4387a312384c1078087099a48dc6c694cb05ae53a403080030e760e1c3e7900f20c21c0c3b1853f00f609440b583630833058c7054387899a48dc6c694cb2312384c16b94e900061cec0f08e0b070e09443b48fed0e06261c03d800702d6058c29f910e870f078470594cb2312384c16b94e906b64c2a1bbc3771c310de616a949c86ef49fc0f18e0a86e742a421394a10cb61c0c3db849284ab095401f8fe086df0b6c80742f1899a4272136ce1f1c26529c714948329c9087e0ec8e0e829f535423a8e2509da01b4030873b19e2385c0a784650ac2087c70591a10e421c0c383873105e219ac706808d04da035a178d41d05ee0bc417c8e1b1c2a38a40f0808721c1053e2168e1d008210d471084ed283a01dc85486731c520be40a742eb82e652aa13fd1151c4d09b6136857100061cec70b8e1902a605ac8d0837702c1054e1318e110e161e14381876b04fe386c0a98e0b06ee0baa0a9c7030ed609fc70d82631c221c2c3c28731018633c40f082eb06b60de41b781530a7e1514a4c42eb9eae38549778e0e84ff03041318e1101b21cec1b9825f1eae081ca5e8e1484db4e3c133c03f04b3036403b41bb85ae53a4001873b0e0e1d8c03d8f8d02d646841ad8160835b1c343f1846b2086383a0aace0b03c2417a0a7c70d0fc61c0c3db84cb08d63874213906309264fec714411b9c325384a498e171c32) (ReplayFast.packedGroup 6 0xb7e17182df1e113836348868b0d2e53ca1b6c5d906d9382e08a94d096db074c5b64b318faa2cc238fc1d30e3d063e171818e9bdb1364a6c4d8f89a649c26c6c4cd21bd0dde2ef83769af703e48794d79873e3ef2678c08b20d5329e1ca913a98e7039476f4c498076512a0b8c1711f1d06f60f381bc98730f0c92b45cf8a46173a19dc33b1891301e00e90508f5b1b948a542c18b420b0202cc0590f592db606e81fc8fd313542f392e30fd22132172cb6d05ca392a5b6c20924423fb43818045294237f4a3282831e510b9610492210ed21f3431582f11e6e0b942598f4285cb082491087690c56301c3b187830fc60b9426d842b16da3ca4076917d09f63f4c0fa8eea980f082491087690f9a18ac04180891c963d0c2578f4705e212cc79b4b6d8c56488c3b487cd10460a0c6fe4b6583d2463a5aac5a11ef9233617288cc96a712242419276969f0c0c3318676968b0bf4279867896770f4c5294b319b9e008a58ec39525a5115e0a584569617085ca194aff87de106a531c77b057d1bb61e486ec91d723aca1f8b4494a70c9c7d64a4584ba19c24c8c507097d23ae4758990947746ac3594a01872a098a4c8c6e1132117ee2c785fa939705240a28fe893232d544c884f30c011fb63f693fc932317fc4c88aff0d5a1b5c32c8b530ae24abc35b49918bfe264432c86a316a615c495786b0932317fc2b886dd20122d3c7e1883b0f261fbc4c8858f1401264659883d10d460d6c0b5814b259a0d947d68681064e1534585862b07d20e8c75648bf8afa22fa49cc3ff243523ae2e188eb1675245e12f8f57076523ce7778ead02e63802466c4db0c563fea420c4a50d76193c32686930d92168a2e9c5d3193520e63568f5c906f1b94470482da896036c81a42278546089a410cecd1d2205cc6ed42f79e120e9c786425f85ee097a130c3ef04c11f5632992188337177c0cd9448881b04e46bc419b904215fc0cd8aaf0dc6428c35585710ba24bb46bd86db08c60bec3d286708337208485186ab0afe066c3ea8a910d461acc42188470df61ed433b867928aa19642f785d1081a0f4436f47d58bbe47b441090a30bbe1f54a2448258ba24dea410c5af15911fde37183bd28f51fce1938832833716bc0cd47d58ba247aa3d2c5d11d45066e2ef8ac923da2b0456185790b0a01fc0cd91ed0742181c34f82fd2722482c9b98229009a210c1438811049618bc2ad86590cb6198486f87c50f9a4c14808870d1eae45fc03c8dec83372b24561869f1582177c8f6807f21460bf42b88aaf0f4a1f1c32c939126e608a441d87930faa156c1258287073e0e645408a9106421e2c08f87f3080e3edc0cd47f38d56177c9d983d10dbe1744a2447d58bbe113c97694488f8f1a7c46686748f4b181c34f857109e619cc90593730882210c246881127191d9e26684f88e33011c2238719012d125611884948ea308c44068fb9127218823a6c1530d2626a239dc57925411ce618d84208e6f2f2c2d78be48e5307540fe472182f642f238fc1791f3d00ae26b802a8e3b1b9490446ed872e1072374c4d90bca150422a87f30b0d19ae84f86da8c8305ec8648fdf217918f608087288c6313548cc45c5a942133493445bd8112363a2ddc28b27d1044608893468ac718e43d083a88abb193c25982ce8aa7195418e45438b8a326a28fc65324f114363428f64806b00d415282ab05ea4b72277c04701ba465226ec39f16c912ae32a829b07820b3a24ac80d1f7248143104247827a091a232c13d22c111661bb869f19290dde1bb90090d421a7c63944578d6e060439f8844871f0f2c120945a84c30f1419791d1071e098420d4247848e4582216c3ef21f510461e183b2870f4eac8ec437786ee1a8434f8c9518e60dee37085c7139643ea1bbc6a10d3e1a8c337866d13222e4464a898d18e6171c370914d21f5057e2ed815e86e34b441b885830b0a30e21baca63290d0dc6968837119050dce28384c686e34b442c08c4286df0ef420e42eb88de131a133c26714d229142b98a52858307aca1b427f866e4b6213cd2e7274d099e13394771475099e2bf932284c71b94479421f85ba4a720bbcea102ed086634d93c283bf196c33a41bb8a1a06620b4c609186d055e190928d107a3d820aac6550536193a0a9c4a521e1053e32b8b6c815f03a41b740ad81d64402015c427232d000e2088e1900060b5c1408e16800748dc001802b01f602b405794b2800702b405a80031c1600ac06c80c1246e363439d80f92232388c7078e29099e053c0b98e271c261b5493d8e1a829f02bc70f92371b1a133c0a78e26815f000c7059237099a136c26c8e231c5202bc71340ad8822000c70592371b1a05a43848755015a1014707811b83aa406a056d2371b1a1cec0ab8e11041200ac06c80c102a605a43818fed04a20d6c08d876b02aa385ca5e8e1504a6000c70580ad22ee49940ed8e0c82d3055c70892371b1a00fc0018e0b00560364a7d807482af09ec70c40ad8006382c01580d9246e36340438085015a385470692bf0ecd05560a980031c1600ac06c92371b1a383c0ea87671c320d6c2098155010e0214a4a41558006382c0158e0f03aa036491b8d8d00c21f3c381807a82a710440018e0b1c36078401580d9246e4bf46c6411b8006382c91b8542800700ac06c92371b1a0184001873b02aa)) (q (ReplayFast.packedGroup 6 0x18b431783911202216c246824d050209ec9058f6b084a013436686bb1132247c1e983271c221fcc7d681090a5e166400b48998d36141c59846cd867e1a7c1a4860726e620f43ce88470f6a17841c889011ed6226445888d5123e0efc36648d587a6481c7ac46cd92c21b342c180288d9b0cc44b085ad132e1e5c94c86cd262922661a4839112021e7419f83cb26ca35fc9ef891f0536273a2f0d373108e1ed48ed893f06920e8c0378069091a2354a3a85071e45156e19f834926e608641198845100e01bc03491db091a09ec2798507040216140fc85f124ba3b2c77c8ef512da528a119c93f1101086619f834926e6211c3da883d0f3a2034303893f00de01a48b8861f04520134220823307460d044a182fd060e0c1424684f30f8e1964330865b0ab6086442f887f10d20f2c96b865526ca21aa2adc65926e620ec303869f113225dc03b87030e0a1f0c3ad8237263e0054106855b0bc211524bbc06d00d238246f2489980de01b40358f9f1d2d08662c282010afa1b84804889912ee195410c49438d3e250a119c33f06924dcc41e880d0c0e187c22088470f6a1a7c4a18305072208cc791c93f00de01b40358201019e15eca42856b233a1a5c1c686cd07a23dcc49f833f1f6a217a119c06f00d208ca49fc349073224fa6ccc69f0cb628ea4a0d1bb136524fe4a28965128a24fc6cc89410d4623046fac6b3107a3ee46d4d3cb1f5d36661a4839f128a224c49f86a30d6620f4460875112a126de17e8946929b09ec4a3c3cf014a195c1684945924e253a4a1c06f00d2482c6d489c092830e7c1a4493fa46a249e37093ce8ca3090414343498692249c43789270ca21b4c49f873b8402252c39d883d1f721a84967806b00d2066408f813911823f047d78909247e239249fc6d30402249c47893f2926b23dc90588fa925f482c4684927869216bc49382011f1e170c94349278b5e0804369c58f0da5241e2ba915691c701ac034858d034122f609c8198911f0b0c18e486d81c603949a246d380d601a40d0434986920e260b5806b00d2009400c813f1b310e0e4db8ea8869319441c18349071223921a4c06b00d205dc1a486d30b6205ac035806902ee164437084850c010d26035806902ee15c47af883b0fde1a8c0b583490da616444a585c30296253428b854a8da7162447893f304010e0e328806b00d205dc036888f06921b4c1c1886d11791b4e034806b111e0d2432881770d36033406586cd0da648ec20188bd0b122cc245ec57102d616447a985c30d6a16b44b5883b11da14440a591f2911f05ac035806902ee223c2c885b11f1d223e035806902ee21b62c4894e8ca325944a789650b5a266c2a9c507260d13d62c1857d12950d9e1b191a686cb01ac0348df4867f25141b280cd017a01b4034894106ce251c49f869f0c0e4dcc9c8920b067e08a422086590cb60a1c4a182fd063a154c4e0916b09e61a5432582c3098d0e26356923a867f01b4034883d1086203437d8621067e19da1b3c94712821a7c4a288bd06ca033406580bd00de01b4034893f0c0e4e441148231046a0a1c44782fd0ca215c47e1883d108620ec3ce86fb0f2619dc33c86590cb6250c2a9838911c60c84436890722920a6c1e086950d0e29641e8902506ce080431584f51bee3c8c03b90b10e0521b63f98fc10a62249a1c4c36500da01ac1c18389247e0f443259233120d194649f89451282181c9c8806906ca01b411482870ca2187c22082fd0d3e01bc24684f31381194634f91b88b4b14449414365928a0d9449a85c30b4917ee283820086cb251c2fd919d125e01bc03486a10d6620ec3c98941127e482c220848d09e61f1c32882011f120d922fdc9471f1a15c47cc86a1254220ec3f786510402163c43689270a22152c0a588e3247e0e4448388bd0256246a1b2c6590dc21b5c35688e30dba0f44804892f00de01ac2fd886d02960d947cfc62b1d6117ee37085fa9f1b3e344974f998b6219441008f8f8dc24ce27c6c8f1126b24d42d689269f1315d44934f7d888214f27b7c12b20553d9634b8eb705460ee27a9c6a10d4623a27a8d3af25a53d1e1d087389597428c5658575157d3cb6659828b17b902e626880b89e531ae43608420992b4cfc2014c53992a16b4629400fa0fa003c7f7445b89b6116a52cc3c107651e8e7a986731e590dc69068a5884cf0dc413341ab83ba44cc1d387a30e8a06aa793c51717f13b7e76f85dc9ddb1a6475bc52b0a5200da741c65706e505060a081d51d06078c75b4edf8dc21b62756c08701123c9a751c4cd09a2132c7a84c918d6620f440d8a3b056218e23b6c69f0cb64dcc27593911476210c3b686fb01da19d2275c69f235905560aa84eb229132066408cbf192215cc6364dbd841e0b741474da5a8de36f40ea8da494b715d452d4e779b1a44c48894e29811e4c3a713c3e9077a0eca712c38d072e52a2087c06900a2043a711c37f04bd15de7118577142615d450445778aee160c5c54e23940e2dc42be8b7e9c4300f4071817900e9387e04382d5201d0b967a58f051e8e3cf41728f169c3b1aec3014e1b9b1e41c479f4e198dc60fa49e64e17872245e2262c0a50cae131270ac6ad0b864baa709c40f268a1ebc33ec67d248121662e390a08f63102c3d787b11f7220fc42c4e1187a64d322c0ccbf0b0231b2707c0ff21a9) (q (ReplayFast.packedGroup 6 0xa0482c8e8f001a0c1411b40bd80da01ac0018e72802301b403580031ce601b40358069000636ac0378e93067e095400b8571127e0d2401281f903ee07cc0bc82011ca21624803897112ae3a1495086a10a2200fc41d85ad00ee1fbc381854b0ffa215a001c33f04aa005c2b88003043e00440fc82010b1225c44ab92a10d42144441d87ef25d213642a54011843e02ac05b80bd00060cfc12a80170ae224fc1a48273107a21147dc873f030200f403b87030e0a3fb47ee825704a60d6c7808011041208441d1891926de24341e6833102620f4494c85ad131909ce12a80170ae224fc035802500324a847af897111f61bfc4ab813f11a204ac727421f817a000c12a80170ae20d24037806b043e0bfc1008e7b227239d41398e7104120ebc9508f7720150ebe81b833e85ff000c05e821f067e095400b85710b1225c44ab92a10d4220ec3f792e922724d1210fc33f04aa005c2b881f903ee07cc100871b0b120b8c16b89710df24a8205ec003067e095400b857100de01ac0348db7043e07e4100858912e2255c95086a10a22211c41d87410fde060c2a5811f09b202f210fc06b00d2369a05ec06b00d201bc6db8003067e033405e802703ee07cc9c4821f05c60b5c6d68db31b5e0ebc44781ce80070cfc12a80170ae20d24037806b00d21a7c35a88450e7e1b340fc8201000636dc0c1862b023e36ec24282811b2e101c3708db30daa1802001c017067e1b340fc82010b1207cc0fb834904aa15c434f86b5107a203449f806f00d600940bc80030a9e0bfc01f804109fe395c8038e8889ff162431484530c4625ba17fc0170402162403b87050e1a1d6c3f182ff09fe114c4b58485260d13fe49f834900de01ac01280191cae401c09f8e890682471217fc0170402162412a8571067e1a7c35a88430df601bc035850705fe3abc268941909fd153e34f86b510761fbc2d6894b08a616d42a742ff8c56114ca0c897a8007005c1a482550ae20cfc34f86b5108e1ed442186fb127e01bc035802500321bf43d180770e0a1c34388875b0fc60bfc39e8823000638c409f862b06824c7c242941909fa38ca411c0830132416417184088e7b095400b8571067e1a7c35a88430df601bc0358e891c5a18ac04a873d283213f217fc3490f4601dc3828711127e0cfc0358025200e000c1398083012a394c17f90588f4724fc1a4806b004a00fc01d8003200e38b237ec01704aa15c419f869f0d6a211c3da883d0fd6203437e86291046000401f80410c461e8c00b857100be41844a885110a79208e00b82010b1209542b8869f0d6a20ec3f780770e061ff4411905910a621542d685110b72152a411c01704aa15c419f869f0d6a211c3da87a385c60b5c204473d890a3a2a37ec93f0692033405e806f00d6009472b9007037e3a24737803f010a416416b82dd1d3e223c74d46cd80de01ac73d801704aa15c434f86b5108a1cfc0c28181007a005c49f806b090a11fc73f8e79099a10942e2853f0b22177c90f4255927e0d2400b89c911060cfc06680cb00da01a412a8965023e04ac094812311b60e4448186cd0dfa05bc6df83631b8609ec8b084028dfb2174036806b00d2017c7398da7049a0a04242847f18e626fc73c844323051b3642e806f00da01ac034805f02f205b40fc81f703e636dc6d58201049a093c2c489b112f917ee6d182811b2e1b542038d9a84ab0cfc12a893f110607e4100850712ca0cfc12a893f110607e410085ad260e266a12ac017134608044b2858912fa144442e893f11060d2401280190bf6240c1c8813f04a917ee35280170ae224fc1a4806f00da01ac034805f004a052c7398da71cf6393c0c0824d08a218a4803873d1ce220cc1408485007e0cac63991828bc324fc2c8801684ab0d24140827b1cba251c94b421984f64582082c229272221da00bc33f0692005c4e3893f04f621ec4e4810509e608644b886a11ec215f44e08843108a0c0c18386fb100e19d412a85e10bf50956037806b00d2095470285491b710956037806d00d61b3478e8eb11e0e052c12a46cd80da01ac98b85491d2d17ee037806d00d2381c78f93171ea91786279893f10f60cfc2d885fb03f217c210cd19d0b8e4932082c017020a01bc0348971091a11048ce893f10f601bc03580690d56171c2b5895706ea143c6e586fc820b04140378069091a110435086b310861bec41e880d002e24fc037806d00d601a443d8081136625042be861f0cee19d4306860b01da08647028de51b7213340a49274843301bc035805f007e52848c18703028a1f0c4118eb0820b17841a486a10d66211c3da8281002e24fc0378069091a110443d857d04321e8c32c833f06921acc41e879d101a0a0400b806d00d601a402f827b010226cc45389411386187c32a92d70c0a19fc306860b0c9624644448289075a379474b886d020a00fc8c145e18d42005c0378069091a11049cf89b2821315d44374017802e24fc1a4833f00de01ac0348883137e0a0430389d90bc222d494b81088bc30d242adc27b04670a044a34109843237c483d87af09e620344ac848c802f005c49f88770d3e005c4dd83490d66211c3da8281043204244514219867e01ac03483051be24af2084c94d0691005e34f833f069201bc034805f0c0e4dcc41e884310761e744088793043208cc2f091db0ab6) (ReplayFast.packedGroup 6 0x192a084c17302da3342053c205014e07fa082c06b00d222f205ec00300da01a418a8650802f052c19087f0802313d40848870801b0cc47134003927e005c2b88255000621ec34f86b5107a20340088871017a21bc288800d10c60414419834322e221da082c93f000621ec3038876801b000c49f801110e221bc28880bd023e0d2412a80170ae20cfc43d869f0d6a211c3da883b0f2620f43ce80cd019601bc034834107220034434886b08064f8c1e987f31c22102c31488351c0502f649f800310de000c49f801110e2095400b8571067e21ec34f86b510861bec41e87eb0a2216b42c8853d10e6110428392771f22217c43f8881002b196ca0c4011927e000c00b8589247100361e1893f000621ec12a8331020a0d5a001c255002e15c41a480030022162405e883d1f7200540b681732562049c4a585ad12d605141e6800d036e072c2e19025096a169a006c017002216240938971001a0d242b88255067e02f441e8fb9002a000c0b6894b0b5a25ac0a2839111d2093c1b0836302861a7c0b981f303ee211c3da879d127e0334065806f00d2009448784031eb20eac6cd8e03081206a4803862b0c521d1c3a58dd5106640343c2949d0a2a07843e34145927e009400c88c5027e40ac922890e824f000c00a816d002e09542b88349029605144728127123648fc48441458692000c0a58145002216b41c8855311d9051612a86a10a220d2400b8571067e00442c480bd1076003441e87eb000600540b682130a7a05cc49f806f00d601a40128019027e36749fc84251fea17ec6d0412791ca0e4446040158692005c2b882550022162405e88450e7e20f47dc8003002a052c0b788e5072223040a28127030e00fc1a54145801a0cfc1a480170ae209540088589017a211c3da816f000600540a588e507222304205883d1f72357c0c787650f4e1d8420782d710a6255c0a281490d42017c37585190c2220cc19183e082df000c00a8145029609543508349002e15c419f80110b1202f442387b5108a1cfc41e87eb10760034037806900be144411b816f025209cc10882ff0426063c3b083670dd611446e343678722214217fc0170022162419f857104aa455405e4273867e005c2b882550022162405e88470f6a102c19f80170ae2095400680110b1202f441d883d0fd6211439f88470f6a0054001814b046e04ac1e882730b5a2322139c93f069238541d1423b87864a2a11bc6a1046e061a00ac0170ae2095419f80110b1202f441e8fb912960054462812b0b5a40ac1a387b112d6243c18f83d1111508de483851105c6084c29e8251081e010410fcfed0e06261a108c971072248f205ec6b525421a7c4b84011802e121400885e0802b00340018255002e15c41a4833f07220d9c474401180220cfc10081f9002e01a400a847f1b89005629f8011067e08040fc800300de05bc05e80150eb21d6c3e187051892084477b8ef31c823cfc2598efa842314fc49f834900de0094a508007007e078473190071d8d07862668454817b000c0b780170a7e0cfc10081f9127e003412a857100de01a402f802500320d0409f87b11c2616bc7318e6503c20b8ca388853099a418200ac00302de14fc008833f040207e449f800d0692009405e8211002a001410485c51cca401c7644211840224fc19f81f90022005c001816f06920094108821f200e11fc730421f802e11fc76242118402004412a803f0476482c92540bd802e01bc23f8ef080230cfc10081f9127e00340018255002e15c41a4806f00d2009435b88470f6a00446e38ef702de09b473187031fda401c7638209031e102a008c0170ae20cfc12a80690d6e211439f883d1f7208040fc893f001a000c21280111b92061c07f804b1d1a36343e285af1fba017c42981311abe1baa008c93f002e16440208425002e15c419f825500d21adc42387b5108a201c10081f9001a000c02f853f0b8a17c40f184d90b5e437c205840f10a61f3417194710e49003600b893f067e01bc0368069001a08040fc8ed11b7e004476980bd1d9e01042128e8d0b8902f623f80168023121400b400d802e121400b8003001a16242ef82550ae20cfc037806d00d202f40b681f302e6377c108854912e2252c3f68010842301a40368003017a05cc49f8349004a005c0b68d95200e373400c813f1cbe378c958833f03ee00342ef821100da01a400b8de70bea1b146f091a31bd201bc6ef85df09ee1f743f0900d0f7a1e14400821f05e212c46ee421f80da01bc0348ddf04aa005c2b883490d3e1ad441e847f0502206c6ee8dd9084a013422482db0ce60de489b8668842301b403780691bbe13dc3ee87db201a1f4479f8d8f029616b41c888e483030c0c6cc40bd802e000c00685df127e0d240368025017a05bc7698e5b200e36d476040bd80da01a46df40118b5a16dc3ff900d21be115428a853c801b01bc0368069001a00442668ddf02e63b42008c06d00d2378c0b98ed2801b01bc03685f3001a05cc76884d91dad0036037806d00d2379c26c8dde8007005c19f806f00da01ac0018e93017a07e4100800d09b2133474c85f31d290036036806b00d2000c6d58349067e02f40fb893f004a005c0fc820102f239448038e85007e01dc38687e30e0a1d6c00c813f068207cc12a857100221a7c35a88430df6141c74a84fd169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38a232ec0031ea119460018eb686e3000c1b840598006016231fc00316c9044600181108c53000c7ff462380064602308c0031b0517ee001863e8be3000c84245e1800650b22e7c00327fd171600193d08b6f000c9d745b58006497a2bdc003187115a600185ce8a9f000c72c43e580060f922a1c003172514560018ad48a03000c2804505800628e227fc00320dd13d6001918e8963000c8d9449580063f2222bc003217d10ee00190e28873000c87244318006408220bc0032111035e00180d68817000c2824037800600da201c3f921f50f8605281b703950ebe32b90248757185ca1543898b86263a1bcc52321f6150c42c436784523c821b2c6070d4a3f6a1b1c6571f050d86204834985120bf48fc434384524caa19fc3d128050bfe156943305e61b62146c265107109e61e990ca84e7194c3cb426187de2c7212ac5cb27a9093e3568260846f08a426e421386464e7c29d878a8423195c05282ce840b14448b741ff904e50620c7c699030f000c21c4069848e01a20a2c003047e28e430b8eec8213506418287b2819b194c7b8898e81970fbc96a40bd8b864a52037c6550d8901b62e8856880d70a5c052806b086210ec890406b80060f0c61c803707624cd2034c003262625cc14b8eb680bf075c51d89c105ce13440759040804f011415a820b012a40bc1464025800604f45ca40198216058a008cc1302c5000e05e8277019a006400180cb004a009c09f839b00d601a4008847f02ed009e02f8027019a000c1e480bd039e12f420b405f80be03342208003017a0c5406592550289017e00183c9017a0e6c0c340278d3602f400183150196009c20992551106217c43b947510c5009e05e8003062a03341e481cf09661a6c22080cb00da01ac034935900be009c0378109028b220c42f887724d6218a037ccfd1a5a0d8c6ba402780321a6c05e8003062a009c124840500da01a403740cd817a0a04066406f9a4a336469e803f2835017e037806d00d601a402f8d151a0e33ec6898cd31a22022426980e3007a05e40eb8ff305c6342a066c0bd019a051413b806b00d23a1c6e981731d8505160ff80bd04ee0042066c00303fe08a47c5818f019603342c8814500da01a4008806b06ca081441081051d490816034820500d623ca102c00302930f2436a92d2819b01a4114818f090a07fc0018011004e033405e831504360a947c5869500de177c13193d506ca3a9c36a85c3009a46349a18ea3243e08140a481051c01081603780691bed063e0ff822924a600460018f8b0d221a5c8e8821b019601bc035888310de21dc43d886b10d2063c10285710ad60042102c6071f8620f440687f30a5e49b20ffc0bd00060c5406582050ae20e2442f887710c608c400180cb1106218c81481fe840b00640658025027e02f4001831505fa01bc0358069091a09e4279888110be21dc431887b0cf208c48fb917084031b9430141ffa46221a20c3c27706b10526036806b00d22082082c4251111033e2be84568197251405e8281019e041439d80ca819f033c369410580060e8447140cb934e2594034806b017a0a040018199023e0c5445a80cb11b6276417e85ad13364c1c2798679104e12544df40cb80060e8408240bd817a121406540cf8742000a065c00300d601a44c08149017a061c28380030792032c03780250032033c2bd880f0dc652144788b311ee204fc7d884bb0399061e4c980028293000c1cd81490402268c100806900060e6c03682870452063c0ff86b1107a20342d7818683ff0804001839b0b0a15fc082886e830f25448b88956817b02f40c38003073605220f2c653106d063e34e923b031d02f60348187017a000c036894f07360a1c4a8895704524e420c7c6a30d3e23ea0c3c0bd0006061c0c7839511721a8c359883b0fde07fc1d08863118207944a741ff80de01a42468441125e233a0f2c0030dca1a8c2b8858911821974462418f80da01a41438229119e4e444684187817a061c0c78003194e063c036806911ca0794143822911ee4e4447d41e583ca15c400183a110d204ac001840504f647a447b890111f6237c96b876d11f907960378069091a110449a418f8006063c1ca88e50b5e16b4100930711d9063e03680690032009c1248286830f02f40c386a30d6620f47dc832103ca063c37b8946831f0c84001806d00d200640138249050e0e840c793711126160c42f41e580d201bc24684410d461acc41e8fb9101a0c84001806d0032009c0f28249050e0e840c7937124da229a0c7c18f12a10796037806d128e053c8fc822904f644bc4a08f3d1e2e18ac7a54187817a1a8c359883d0ae23ee4406847f030e25444ab937122e2224c1148946830f1a8c359883d1f720c84001806d00d20064013927704920a1c1d08187031f517443b41878d46000c20293711162229c42f812b0b5a3f0444e876d1f2222aa05ec0bd137e061c114894724dd061e05e8003030e0e5448189c9272a236a0c3c0bd11b6000c0368069050e08a44df89c922e2204c3c890270fee248a05ec003073626fc05e9231120502f64e4800307360f1405e83d10dc6106a05ec003073602f445a806d00d20a1c11491711016405c37187f712460c9c1d4828b13aa05be32988e082931b941e48420828f04ac7e0414580de01ac9514143828e079448641278caa) (ReplayFast.packedGroup 6 0xa141f1865b03be18b4279844f149a12321aac60f144a28cc516851114950b9645f88a302ca4bdc08a827d06a909c69eb827117ee30345138c0b162230440a3876c84e30e8c51788bf1146059c244827104fa11e406880d30ce20b92517ca2513e614441909281145d228e45f92f71145293622092032185269e4d386b0936726cc5754a4b8fe61db251cc14b019e060c0f981f720b11996307866508a618b20a6c60f0cce053250bc6b1108a1cfc41d87ef0296033c2a6818303ee10944df4a0d970a51d45494a0788820d7a4fbcad1254e2f4a4f5cacd002a32221a4c4eb06923662090c83d1f7220ec9b781211f5d27665358c8516762f9a4eacda911d5273e6458a7116762fba4e5c4f3254917fe37085fe8f4f0fa43d34069a3de01a20d6c4cf03592726075907686db1aac1b644018dc210024e3c37d1c15018e03189ca820f041c98649c38996446a4dfc0612305026601d80988b7b019c2de463d81c640e22dac9210b6905f60be863c937703a4a5a40ad83b202b20d6c1d9035917262c485c8936b2264a2b45cfa7c2173a4d9c8d517d126c635b883b0f2651d44c98ab6934f20f440d880d134b182490189a39e422686220899b84520d7a4cbcba528ea2a72090c0490f260c84996812086bf08441af93da932727ac0148a9d159e2cec555434791d61adc41e8fb9101a264c7dd9289068e08a45d28bad0cfe00a430f84412696251a4c9cb5d11d5263661085af180126064c085750b06285a4c0ca150afa2ef2119c2330435028632b80a1264125f61208233048245ac199897c855b0b4415682ce92fb08444a382ad861e0ab24bdcf4d1e5619cc7a747f18bb21fc24bbc609273e14bc3f24253809a094a4b9cc0316fa31a456388e517910d9e1b384dc80bf017c2044971908e1ed442186fb23e125bea2c8bc092db15c430182668b370c9c953828b075a166c5fc496b96ea281c5b0945915211d865df85ab178112c6a0593a887fb0c1457243fb87fa0fec258475980f6132c86947499e4e2fda375d0e90bb216da298d337021a24aa0abc15716990b8e5cc85af16ed0486090825283770f241d081ba824b1a8c2d685af168226844d28cb320524a2435a80490a62049441e8c370f3a185430986ef0dce1d243ac8239055e008c5ee8f2d28fa433c0ee81a884a71e4c0a58fad06d6082417182530ec21bac30985190fc925962d78cb092c32e7c2d78b7c8fe31b8c3f84959839e0f0c0de495793a245044de49518b1247620d1c1a1034653424a7cac7254e2f224a6ca5b1882160c5284157974e317c53781571911243e487857f0b0a281a491c94d12462dd24a6c57f0af22dc24a5cafb0afe2bd24a2c57f0aea2cb24a1d3c5083d250627184e5192924fe87d89b52011068e0d1810b034124d69799301035e41d406b492f8d461a7c5d149238aea2e0a0dcc1b91246169c34b91b4924706e42d4491f91d62c445828a83254e2bda46dc8db16ed19ae2e985d10cd5246e48c8bc290ff31ec43f491996ee317456092a717f923ce34f88f2921f28342c18b7492134e2c591488f973615fc5bc455f8abe223a483c8fb048a08fc47b4903973a16bc5bd490181464ca247ec5d30a462b4c9da440d873e103247dc3cd22160d6409e854291ef0f34012854306a523ce35086a3170d23c66628ba715da2fac4728c2a8f471e8c0d885c30cd523b60118cbb18462e7c57388e517c523a687d85c70f5a16da472c28b1ba10de68db837891c71a8c19091e691c3317c46fc5af1969236e2d68b8e91a3042ca5448cfa16e09fe13f838c919342dc9be48c5a8aa51a2460c5cb01ad22f6712838491731ab41c6825d0fed22d653385af14851e563ca8c570b0a290a458c0251c2d22ae2c68d72914f2ef42bc8bc082a30544604857517f5228e6fe8e6b02f23baa200c6ad0802173436d486990d2292c61d489d97fa16b460b4899913230f42be8a3e9133160c2ba8a4c912716ac8ef488f94c215fc51e48898afe30f2441cb430b5e2c8a440cc1f0b5e2ffa1f2c3e51961174e29185d290ff4de462843f787fe035a1fac3f507ee035a43dc09f01ad21de2d685af17a921ce43989f50afa2c6a439c5750b0627da1d9c3b3168121c62d78b2690df3c94278930481970e5c065486b964e16bc5a343e3980616bc611436f87c60dba434c57d0aea28f242fc6e110bd218e370858f10bf4a4c2ff840a90bb42dc1c6485b87f208ea42cc4f10bf51ffe1e8823a8e3b0fbc3ff43e58b5e316a1d9c5af16410cee19d8f5c859b0f049d64155a3ae0ef432a829b0e3a0b343458687076605541f248578452084242ac16d2791214e11489b6833b04e41cf819c90a306941e79110828f160c0a34837862a20d637293cc904707240de819c901f00fc86245ff8b9a17fa403c28b28a5166e2cd9136900307e49ab47ff872e4b4a3fbd4410db11fc67a3865c8fdb467c2484317861e0c5c06b47c78d7a1b623d9c5d901ad1ec619194428f4f0fbc49e85b68f47399c7d885cd25d51d968eb809f09764f542e585cd01ae16dc18991fe8e830f24130473d9cce51cc7d8473b9f6224aa38dc5cb0b9a0fc428a46ff968a49da37ecdf11dc1005e35480168df33b544754211879e084237bc6710dbd1b4e7d081c883d307a40e446cd8a220d9233cc6e3279917c618d85f08007000c7b246698006)) (q (ReplayFast.packedGroup 6 0x2f1c8b0811f18d22d3c9369171009a28e422986610c59050e41d87ef107a23cc6008637185e303c61486070a221fcc2a58bb90b6201a48d8413180be23ac098899711d61a8c358883d1f7226c462e945f14d904c602f88eb02622dec508812b068d04c602f81218d6e20f47dc89d4822b2bd45bb80cfa8ea2a42031c16502ce45ec966811500620344913405f82420854067805f11e61ac442186fb0286018c098414397122e1c00a8a9282632e9c54c80151745018e47986b10b5a16bc42186fb102220f440d883b274218246c39141088611140148977041a14ec03181311736154c5c841318cca005447f8b5f05160cb43f6863a80c71ac442387b5108620444ee8a9f15362a3c7cb866503020cb44df806280bf017c47986b1107a206c0678241042204a41448ba727d22e8a031c8470f6a211439f8f9700c6060a090c215019e2de447986b110861bec5be801506922a4202fc0cf042a1adc41e87eb1036017c5048af716e22e2409585ad0cfa3efc9ae8fc1170219fc340831f04522d6429e888b08820f441af935b2745017e35080cf00be27bc50786b7107a206c094947513b9017e09085110d42085435b88470f6a033c0988143174e23e447a8a9915fa4af4182814700bd050e9d088ef0b5e3f142d6850702864c1c57c4143828e51d454741318d6e20f440d87eb014a16bc0948afd173204ac7be8e8282534e8430489a11b0d048635080cf15ea2ddc35b883d10364e843048d8728ea08a4220835f1521033e0678121146e16bc2d68a490aa6291a090c2151ebe210c37d80cf024204a47af88430df604c46448c85069227aa098cf5f10861bec41e881b0f3a20ec35193a10c12361c114844106be00a44fb8977064e2f3c00a8aa28253310461e801509d636640948aba8243033c7af883d1f721a8c090945f165e206c3ce93a10c12361c114844106be00a448f4121819e3d7c41e881b1f722c6c9b78c3b04521a8c3048d8728ea11041af8aba819f08547af88430df6048406781310a223d7c41e881b0d46050c53593a10c12361c3f98441143a266c4774143879a3d7c42186fb107a1a8c30792cb0fe60c7c0a18a6f143600542758d9913d20a2417e8241058e50847c341438c1e3d7c42186fb107a206c35193a11b0e11044cd8029144200544ef4131947e290c00a84eb1b322784094c28905fa0b92067c131024208547af883b0fde052c97485110f262cec41e86a3019e0204094814d13b2050c195832902ae047c10c8fca82af14440a58f5f108a1cfc41e87eb0d4614f40c18041142d050e351814b1ebe20ec3f7854b09b21e4c42186fb107a3eb4419836b02860f6430986151fea4e241838676829b14447af883d0d4618246c38445106614ec1958329142d04a640d8bf119824e843048d87134200a2067c6a3029608547af883b0fde14442a592e909b2019c4218811107a206c0a68271259611444ab832b0652033c0f981f703f21c9440185ad0b71033e0a58f5f108a1cfc35180cf030a04a40ab4131842a04847af88430df620ec3c98b3b049a04c40b4424d87960efc5508bc9002a2f120b4cf5f10761e4c59d883d0d4605a40408bc518b60cc49d086091b0e08a4419804d06ae0cac194811f142d05a6351814b1ebe20ec3f7854b0a9a1364422873f108620440a682712596258c62f831f2742361c114804d06ae047c51c413186823d7c41d87930d461a0428d932d0262020462d93a104a6361a0abc86d137d04c61388c5f0d46052c7af883b0f261a041b5824d108620443328fad07b24cb428c851b108a1cfc41e881b2742361c8a0804d14721bbc396813082430854090851102ae0d547af88430df605a40ef84f307b905a64ff816914d50f767af88430df620f440d860f002a47ec61b848f029e276a1aaca7327de280a0abc121074608547af883d1f72517c41d879316760d5423f848502ae09c4584844f1695055e586844f02ad0d5645f88a3259a0a0c5a4425181d62152090c2151ebe210c408883d10363ee43518121147e290c4fa860f029a196c8fd8d9906424dbc7d78c370c5e18b418382090092146c2a385bd07b62432090cf5f10761e4c41e8fb90d460944138808102422c8a138c14b1ebe20ec3c98b3b108a1cfc42186fb10221a8c307814d0cca0054275865b1b32077c317830700ca09348e9903303e61dbc06781850e0e00f4a50425196762c9c6328bc906423ebc965811f0a2e0f0c9218c4c842b09c45b18b610a224f5c35888430df620445b5860f0cca4b2c5b784eb0cb636640ef82d5042a18bc07682510ed21f8c2d784f684e34f5c35888430df6204441e881b04e2177c1aa8c0d1822183c32d91fb1b32077c31684cb1e7e03b47bc435584e24f5c358883d06aa2ffc61385110c12361c3f98441176e141c93b88ee86ab1ac441d87ef107a206c30783550296122427591fb05120f745fe85110a961fcc2d88bb52626165460b43dd8d62210c408860f0cb618bc03286fb03be366407684eb0cca20ec3c993a10eda1f041ee8a5289131ac441e8c03185614446c387f308822eec283844fa4ee00a2172c241213109c62c8827127ae1ac44218811107a206c440860f05ca24c4605892d18224e846c3876d09d6196c8fd804d04161fcc316851d1c350b96307859127ae1ac442186fb102220f4406835505ca) (ReplayFast.packedGroup 6 0x1a8c359883d0f3a069470888430df6509c0f988f1155200545f3435f8dc21e8a1aad39b28724cca1a4c971150109c654085af150d049602f812504e2249c18ec945163615e458f42718d461acc41e8fb902d609c47d7831d10fd0496092892700bd0c7608f8354824b0c741d9831d0d461acc41e879d1f7236a4011812512350c76098805f02d6052e0a586a30d6620f440d883b025223bc0a6832711ca25dc540414d960616bc583414b8d464e846c3804d0d6620f440d91410c1220ec3c9879d1f720c847d7822f186e0534996814b0a32146c85d40c78176031c18e432b887a1d22098c05f02620d241aa811f02721a8c359883d1f720d7c7d7832b162e15d428886090052050c419435f8d463ee440d8faf162e2c442ba81288693017c098834906ab163c992917b03921af49e743498d46047c09c928f161d04c609886a302a21ac441e881b101a2fec6048c1d0a2218249018f210fe611041148bb306be00a2098c6a302a2017c1a48131210d0d2686181698d461ac441e881b1f7204a42d7816885cb16bc58741f38d4604c6358883d101a0d9a02fc13103e6017c520857f14ca2544098898300bd07ce0f9805f0b0a160c098895118a90856475811f251d07ce02f85830afa30fc098c13100be15dc4a8890e826304c410a805f0ae207cc17291d90d461acc41e879d23da008c9538a1885cb017c434805f03e61a8c359883d0f3a085444d92a7069107ce0f9813180be08542c1858502620b941aa852106d7008c5e0435590d20d26477898086572c44558944518150b1e512857f145509c635186b3107a3ee47d78d3110761e4c190932d068d085613882150d36060a138c6a300be1acc41e881b04e2157a10ac05f0ae20b1c195821523b221ca1a3c0490d6620f440d860922824e7c1178833020610a485c90bc86570854194c9f50afe27ea183c6b3107a206c13842c7858e017a172c6a30d6620ec3c9832707a60da40ba93b2858f160c35186b3107a206c10a8b2104e318249cf89a11ed508563518df483e7017c5128a290afe25445154143864207ca098c05f0b0a160c514895117f5048e93b854f029d048637f894680bf0484091805f0286048410a81310d6e210c42386fb0f6a09342d78a97173e00545cd42538962029432b920f0142174c6c4424d92d62df2119c6b7107a203417181151e4208b62d78fc4842b04840c0c6b7107a206c40689a505c504c65b385af16c104860c0813100be04840a186a30d62211c3da8023045a085453b8bf5100232ea116ca41158a31a4a2c8c54842b08541e985af07fa102210acaab143e51645f041f780462f1c2d78be08243048402f81810262050c12083cf0d461ac442387b5107a1e7432b894726ca0bf40fb8a1f281e2f820fbc24104650486098812083bf3e949af41818262017c60081430b5e30820a1c37b201104c6098814300be077c0fb86a30d62211c3da85af0b5a08540118a6103022f7210ad0fb0dc20f441bc840919420c1456b41f79856309c89e848f0b5a46a460b41df8262050c02f81df1ebe210c37d883d0d46361c014860912a216bc476852f0fe62f7c00a8aa683e70c9c58041df8262050c351805f0b5e182476a895111da307c55a865b1921060e3708f72826304c402f814312a2237c1a48964829b3d7c41d86a3064225da0a1c05f028605347af88430df6060c5608c5b002a317a0c1c05f028605343518f5f107a210c37d879d0052061401493a11b0e01344a8818312e5061656192a71789060e00a913d03be2afc2d5921c829b2ff435186b1107a00a440d879d155e2ec41459137029a166a0a1c14304820f2c34d81831ebe211c3da8131147a06141d78c50830b07e44db840e830709043518bfd0c121ac441e880d1036281c901418191ca0f4c8c88ae082871a8c02f86b1107a3ee43ce814302d2060456089191786008c35586e112e2317a0c0c6a30d6220ec3c9883d10361e747dc880d0a7e480c790814b15024a9c0148b0282974dc40a5416997fa2abc9b88b0e829b123c8d441438d461ac441e8fb90262050a0a5c04d2282182435183211f5e08bc61b932d0852040c37886ef0ee61bd42cb8599053a44dc70882e12065050e6d48b2082631a8c4d340638bb61eca02fc06300be048e8d2890280d30cc434d8069265e222a031c8f300be1ac442387b510761e4c41e806302860534091879d19162b3c643860723c623540148bd08247017c47980630d6220f441d8793028614440918a7114da181c3f98029143d048e02f813111e61ac441d879300c6050c0a6834111e61444358883b0fde052c2a585b10f262cec42186fb02462fa46628aeb0046272c7ad412391e61ac441d87ef02964ba4288854b09b2019c41e87931676211c3da88450e7e210c37d880d132600a44e78bf5123a49b49c88b4f257a0c147ad94191f2e11141168a3903e61024870812321ad0536358883d185e303c61486070a221fcc0148bb8828731745208c01187e2cec0148bc680c7017c09888f30d62050c1e5869b029a018c32b90250b5e31fa031c05f026223cc3588143029a0f2c34d80630cae40942d78a6480c704c40a58169048208444a3806305023aa20b4c59102af195c052847f06e5053647986b1108a1cfc41d879310861bec408883d101a090462e895f148230fc6318b3b0c0e))) (q (q (ReplayFast.packedGroup 6 0x4b7436589170705089e0d992ba8433089c10c440d9126314a1fec9e50b5a2782113c69b12420efc198813d026a061c00184b10d46089c1e2d40128d5089e34d8921077e0cc409e8135030e000c462834f078a0c141138a3b004a196496e400387ce06dc0018698878b248409e8135030e0d3c1989425001a1a6c02486b710861bec11380250ca61f5496e86590cda1b2c3638675126a10cc2798fc6844f09bc11343b38a1e26a21cdc289034a1d321afc94d1461098e23d8602806b00d401b425597da0a2c577424f8896194c2518990846f06dc29484a90b510676635819d179508b64838617006b00d41d9416f85420eca0b0cbc317fa37445bb413b848a04ea06ac8b70516249203ecc0702c100ce1988543006a0ff2006c6e3049e0f141cd91d7001a08b413183f107e616dc2058254801b1b8c006807f081a08da006d1d7073601f411f824511ee0f141cd800d0d561b8c03e91d70b22106c1f883f307b900361cd807d047e09148eb88f700660e6c1e291d725a60fcc1f886e300fa09040b7823f01aa003439c85910cba117c4a0844b07b100ce1cd91d700fa08fc12288f707360f148eb92d307e61b8c019852502c21ce41af416f8dc605ba20dc277083510f6355866d21990ff634a83b30a850f76225850107b24f7422f887b09810f6613e848c8767128c878439d8b5e32e21a8cca30b5a3182155c58114f5097e2e982ab0ad1043e8de8c6c80fb1a6c1cd83c506b20d4434886950666475c12f810f00fa1a5c32e845f0896126c21f437b8b5632a212fc39b06a2474419983c506f60a1c12f92d286f70e6c8eb83c5063623ec1bd845f0cb90dee1cd835106f6164418983c523ae23ec18d86950d2e4b4c1f9839d089610fa1cec42f0c5212321bdc39b23a20f141ac835123ae0c6c348869725a6416c1af4367905e2b1a1afc65d08c617642b7418d8ade06342b2430780460a8c98042cf96fe16bc5d04237827208da163c5b712850aae25380d681ab0a9c15580c101a203542da428f8c9619340488186846f0e741e282370839094e77f8e45056a3c220d1c1a3083908de1a989c7033108ce0718202845b1b9439c4215841251943dc41f3a59a37fc975419d85162b220c2c2ef0ce1060665d85af18d105a63d586b282872a942d68aa08253203440d9203283e0a7202fd1a922d212840da803680930b1c2c2858317f500560248015234a017a08ad1b70339017e00a89030093045400a805f0092050c2c5812911b616fc88b85fd02720f34a44412980be045402481430b1604e41e681cf1af223bc094414380be005408a80490d3604e41e681cf0286236c98384bb2049050e0a18049822a017c80a8049002a2bf408a8b850d421acc41e88431f721bec46d816915322da498384f31eb62e9a0b4c0a522e60f3c0e5811f036e2d6a024c05f022a405408a801500be05a4024883d101a480c220858f00fe141c24693dd1c3a12fa0b4c115002a017c18380a522e60f3c34e86a1039604cc5b8835f0b5a06dc5c0414380be23cc30482371ed504c62d78a96824b075c7f34115822a005409282e3026214d4905888e8263182402f84dd27ca4d9a092c05f002a04541718609046e478a08ac015024a04c4171894b022a08b48b24131824a00541194125802a0604171894b0962248c1e79165236e08a412940498d661a8450693e6802b012435181310d6620f43ce801500be04e41e681c9034a3844092942717d1049609886a30d6620f43ce804900be04e41e681c9034a38444068125002a23bc26e891317dd041e57285af158901260988125002a017c475816b00920c84351878b023e49144778c9e809334c435186b3108e1ed441e879d13661a8c359883d0f3a20ec3c983210f1634c4024932d28ea08bc4568aab07a638447ac93e327460da47d982d5051e20643b78607020e21d2098c015185205a400a805f0d4604940a18c0111de04e41e68bb9039e16b460c8131181e14442ba86b1107a1fcc3038c2e82d300544c64143802a049455b947511d501b629186ab00d9049600a86a300be35e410a9172802b005402f814302720f34a1381250b16073c094c13102d1049602f801502521a8c359883d06f6050ca13879d076604942d7836722d206947088bdd141607ca092c6a30d6620f440d879d024a0b3c8d4848f23f606121d9c6a30d6620f43ce894f0b5e2f8c9538ae68287017c00a837b025205ac80a86a30d6620f43ce80230286008c35186b3107a1e7409282cf22d206947088aa11786293c58143af907a3ee46d493f486f7005402f8d790d461acc41e8fb91b520c1c80a83b286cf23149538876859f23142d592a7177d052e047808b059d050e2d7814317ba4a9c57041438d46282c0a541298252005402f8139079a050c2c581cf0262509c0b4c39f1045050e02f81290d461acc41e880d06ce430a094c0150252405402f412980be04a40b5802302861a8c0b486b3107625dc8614129802a017c80a8128868f1104741412980be1a8c0b586b3107a206c0b4937f141604a20b4cb0f06421a8c359883b0f264cb441e8fb9161e2ff45fd878b26de0d1c0b443798c12268c9cf436ba80e4d420cec6ab0cd504c62c591170b7e12bc2fe4125957e4a9c1b5401580be049400a857102720f340e4917b0339005609283cd00be04e40e491730262) (ReplayFast.packedGroup 6 0x17e35186b310761e4c41e879d25220f4c9f18f5900be4ecc9d18dbd02da03a43b887550e510a8e15185ce861f1b9421e88e8860f1b8417542f58dc2218c06082eb88021ab403486d72436172c1fb429992e22a12146c31b0626475c06b427f93c621a4a3a887284bf1b849db402f805e097a131c3a10fe10976075903a84ab109c4e1424783a613ba122d369267d07460e885dc848329f453f8a8915062a0419386070aea169211fc39706dd08b617d841e844f0f0c9df42018dc2271436b416f866e21741da415f8d421a7c4ba413d8d5a0cdc1fc921b0fee0bd4208413b837a09fa09cc5310e7504d623f8262822b298c3c7410f8a5a2c9a064c3a10b1e01fc4a485ff25e101f62c4820080db0a642ae406b8a02131a034c66f0cda035a02fc6a3064e239a012c4a51352169c34986c90a3d00860108b8b0d4a2eaa010c6a70d52323a006c40b0985000e00683bf0006516c1c8838f0662248434d9425051a241a001c00d06620efc490869b00061aaca1293d90042090412380a1014a251c108916b22c212ac8d7830f062e0a5c03583d900c62cd406440218006003401089510045008619883bf12421a6c329821907561f54010850508ae089a010c92122c2119409a8025060e0a8c365828e800700341df80210d36000c32b902500d24e72001c00d06624f640108003077e23bc01186e118c216b465183e7272e1702019c0a50955000e0068331284a1a6c1df82190b224f644908003048a017c09a8457030e00ca02fc00d0d360efc10c8331284a000c122859127b2248495d81b3030e1414019c16f07b9000e19883bf1242008434d916108ca04d40c3800327390036010803300fa0f3434d800d065e516c11f83b312a24e72006c0210066003403e83cd04ba01b41cf916d0276017a036c00d00fa00cc12e80210272043c09e806d2216017e199805e80db097435583d9273a04548b485d100da1aec0df82eb11f904e6006807d00660974010823f048a017e02f939c821f003403e803304ba0f34010835706664e74a31805e80fb00cc4be869b021e0cbc1e6945b072600cc1c8826500f9043e0108033001a057c09c8255067608b408785530b5e32e46418be5184a2e8430386a7167614441938682821f08b49cc822d021e2c942d68b9715be3924656422d97962dfc6028ac918da06746f5415f804200cc00683cd045a0d4c1ac831f066a08a40af837104aa16bc65c86cd19050956616841b0f4209521b8cbcb086e30120afc6910dc2057a116c27b001a008401983cd073e0cec1168357066a0a141b8422d879a24cc1e686e1001a1a4419a815f8f460722019c15f079a1a6c10c8fd920aa194c010822d006604f409a8035030e4e7425288410a3e0a7c33686c90b4e06c40df80d7087f14242614033879a24cc1e6946300650bae23482ea886f2b246308c6d0efa31aa219c19b15d109566638cc919864fa412a8cc688372ea46638bed254e2bba12ec6e104b9077e29381de87b3415c81f810b21ea034406986f687973db47e886d886e305941338b8c8677288c53d89ed142628d47248a7884bb24fc87d85c701a6428210dcdff0db50086010800d071e00540afc655079609044ad80a504220a640e780250946112c9ed41458bae326a098c03f294101f635688391f4a0cea01ac1870069008610d807d026200841df8c96804304c40a2801b0042241a0a2c41b0436051403e832f0262003488582290866057c43e939110f1057e03e8145065e04c4885823f1c2e04d412e86ad0ae21a6c483862306e2044421b933d02be176406b850907b110ce4c0898310d228a444d877d1299097635683ff04ba0e1210dc07d026210cc10d86ad07f209949844433826208b220dc39300f9051603e832f0262442c11f83cd07261a6c0a2892111620a363568c9727820fe41d588c8828b051403e832f0262442c114800d045a1ab41468355113a1b843cc86b712e2513a146c28d0cf6478a146c6b1274220f44069171194a16b4631414580fa1ab41978131221608fc70b813d026a0e4c34d8145051a0ece87393632351017e45d805e828b442c1e6869b1fb205120b0c6070c5d01f603e800d02c101f6098800d002a01f4116c3cd1fb208b21cdce1107363d62139c8a70aea15fc5e642378d3e1a8c44741318722003409881618dc209cc00a4131801a0e4400a8653073e08dc3cb81310abe0d5486182e310820a240b08dd1049b16bc5ee4131801a0e4400a8237073e04c40248795121e279c13386a3060a50343d289c107a617a443b8bc0826300341c880150ca60e7c11b87970262258445a86a31ebe20f442387b5070609346e89357051207e4420946a87072f8c2d78bc88263005435b883d108e1ed409882bb049a1a8c9eb87a5096109363ce838317f609342d5832717f221041448bff075a181c0d283b310650e0e2d785ad16ce30543d28c090a22307c30387f285772ecc2d78bb082631adc42387b510861bec41e8777002a0e0c09886a3083504c632984b1094a210414482bb0262093215dc30505763d6a20dcdd107a60a24a06884111890e0e1c18a1512de2a821c1c6530b5e21dc55384a510820c147ad8289057713cc83382ba846f1a6c1df807d0433194c812407d86620efc490869b27b2509410c821b120e08fc03e83ab04ce164411b84b10faa)) (q (ReplayFast.packedGroup 6 0x254413f4035819e00d4001805f0bbe063400a91e500da0e8c05283cf22e6072c98e8eeb021a50147d08f051bfa203c754406d806a02941e7805f031a00541c89173039604340c38507079e194c93b806d0245033e02f8157006b00d44ae805e806b033c02f8589031a000c00a91e500f2141c12783a30bbe194c370825f0c02059c881814d204a486401a8069026a055201ac5070dc218042e5825f0ca6463408e809f0146070c0e280d709ea0a7c36c93750069065632984c30c9243c404f8668829b35ac6958d691a1e03ac26681d509ee1f7c3aa81fd02e6122c66f40cf80be063400a91e50a0e093c32986050d2a186406783c30d6e20f4406861f08820dcc25f80a30c8e00dc0d983b8819f017c0c6801523ca01e434686870b12194c370902503e6033c08ec13506e5033e30c86950d26028c0e181c5023a00d203cc92700bf000c0c6805f014a005403c84a523fa11ec0a7407980f2017c11b81a280f3063402f80790746077c05282af073e2d4c7828e4b1bfa0114416405f832a063400a80790652017a03cc079019e063400a82370d66068c3d2814c83471acc1d784b0829b20f47dc831d1b52248a067c079046e063400a86b3107a3ee406787a50329033e18e892326e22b2a03cc0790ab6063400a819500bf1e9401281a30d6e017c1b7861d031a20f41b788f3029a090406785af0a5e1fcc57d40cf908e1ed442186fb161e2c9c65b8b1e80bf1adc41e879d00bd009632983c3004a4db489f405fa8ea06348ae80150c66033c2d78fc500be2a9a067c18d002a2a841cd80ce80f301fc0b58079055e02941cf881e804b06dc012407980f2077e11481a3a72245944414079831a005403f816b00f23c144d7819480f3063435b883d101a005431981950b2612944d78dfd1e8600fc03c87030f6e125c30584270c3d0656462947527e90636001801e82db128c2258617285105562848fc682530294329932b07924c72031c5d52761007e1e486e300c6195c1b1881526621a2c082801f020f195c40a83c90dc64cc41b1868b020a3e6c7ba80a522e624ac08681070766107a083ce670a3e1b544c741058dc60fa49ec93c710b21b6207dd1f905fe251a00fc3c90dc6195c05291731256043400f80b9862a0cd2039c10d25f1018e1d583e9127a0fcc1f886e302aa0f2420280b908260c6c14681070d7e194c07d8129097a12ec25a816d039250ec03190dd00e60a0c0d14073823e05ac17e8571032a1adc41e8843076a1bec97d8677101a43b4135847500e618249dd40738c42187c026810504da1c0c3db818d28365024039418d9dce00ac76c41059bb604146fb40638d56018c1b6818d0d261a5c981818916e612320b6c6e3037e098c03f81ba82530fa41f983f10792073c49581331f6204a490794d100fe11fc0d040fb820e194c35f83f3051a104c1f486e30792101407d816d097a12d41429431006248a41c481df0b2209fc79b8ebd1dd63c1414181d31d4201340398dfc850b06fc131859104fe39ac79b8eeb1d52012c141941b1bf9098e8d4873d230a077a0b6c3e907e60fc41e481cf1256043497c81291f61041e1f9828d09920c6c20983e9127a1b8c1e484050d8a3e6c9988d2b02da0f2c135828304ee356c6a58cdf1a82021c16e803f109e343c07d816b00e607640e98d6f1a42098c8bd40fba0b61b4a05cc3ab07d20fcc37181550792108419a833301721afc32980fb013e12f425d84b50f4e0d640838333079a0724a18811f26a600c47b192290712077c7e885911d5a1adc41e83b50992186c34c86d112f60a1418083bf07f90c066eb86fd009a51c446282b106023a7476e8def03aa41621e6c333037e399c8c281df0b221adc41e83cd050a367a1e6c8c5077f206c3a888eb13e2280c2dd89fe86b3027c3d383e9127a0fc42b485d50b22168c3478529267e534c142848c81f70fa41e486e3066a0fcc1f881cf12560434a0292f91f6204a407d87a68253175424e84c10b461a3c4a040b987920eac371842106660fa449e83f307e205541df809f0f4e02e4083c5710ace099a05cc3ab07d224f43718f9b06b20f2499883f307e2055421083330d8a0efc04f87a712820f2c35b883d0172196409488eb0ea2041a05cc6e3080a1b5c37584e909da16446c08ead1a3234dc6c28d631b16019c0ea80b8877f0f240e7892b021a4be4035435987d20fcc1ac809f02da1e9a1acc3c906b2073a1dacfb9004621ac3a88aac87674cc436d86d903d60bbc20b92b887570f243718a94803f4c7409f801f05590e7e23f848524ed0e4609b9462871f1294329809f087d0e2602a931c81f7027c18d850901f50ca68f694750652160c2c28b1e828f051c4f24371894a06c42d3436fa416220a1acc92b021a4be48fe8fb086af042ca1842f3954e16bc550415586ae02f605286570a1a02f4495833b0be607ac179882902aa04e21abc35311de0b1c2e185cb0b9a0a3409c8835013e1e9a163d1d70dca0f249ea87ad0a060b1a1a9c6e50792194c82a8f710d0a0e2419d85cb0b9a0a3441a87a71c32027c09c433ba3ae4f543d685030bc10bce052892b03d6195c8eb86110b4247e441a82f3001902f618a91d7253e20d405e8e190e350cd61e483a108410b3603482cc85470a8c2bd4333a07e4b7c0e442ff842e0bfa0b6c65300d2127a036c23d00d9) (q (ReplayFast.packedGroup 6 0x45cc08f902b0f123ee480b87af06c2433a02fc00316a2005c6198af119860d748138fb90f5e3334182827908122eac1e8802198ce16bc2d68cb91c2a32a200bc05f002e02e41888835197200845f98293078e0edc0db837a817300845f98017078e02e40d79110817b195c2808901024502e602f802117e6005c4e686e30bf6030c16687f70d0a373a02fc02107d22fca010c1150682005c01081290dc602e400b40219986017c6658c67017a123c0018b510dc605540cc8021235246fa0aac51302aa32a20ccc60900be2eac00b88750f12517c05c8a7482ab14448d48c8e817b319c661839d1996017c2d68ca902aa02f42888c8f0b7e162494f41558dca332c3cf881d053a196400185c316a209140d186dc817b18245d58327102e25440104017822a02cc37283c915e227341a08cc302aa1e3c3c4877b202e02f400b8653266e3e6c049809f057a066414481e900d2463205ec0b315e2332c0a480bd17e50556661805f26e22eaa02fc05f0dca02ca02fc05f0167069c65c405f81661bb41f58397079210840aa89cd0816017c9ea40b3822a0d0413083ef10de1ab40d38cb91c2a10b42008835016604e467888ce834f16bc633411580062d4205ec323051651f41d481a507a2045200bc11f002e0b7405e40178dca319c0f28b510a0e4f3c63c93d514ea323c4da85b10a22005a0d0cc670372055a0cccb51106a0bf437283c9039e45cc0498af118ce330c1ae82bf0ef21e349b79027069602f45f9823f290105264778cc2816720d437283c901662fcc1db82e91f4d045641a83c90392047c0e5809305fa20dc5788cc3046204541a540b396a20f240e4811f20561e3c3bd883503960bf418a809315e20afc1ae8cc28157000c47540a7884e18c4955809680ff0b9458a405f87420c4c02f843109c601fc24a81ef27e1017e02f80ab07420a0c6e0405f81560e8402f82831bee475c0d0405f834e02ac1d0816b080a05240599415014e1f243e587551fae095c7ea81d700bd02ce1418e010c5609ac6ed40a783e20e840d38149085602ac0b58405282a1f243e587551fae029c05982571faa17bc0ea82831b6206646fe42579bf63d2413482751e2a488c78140b382d60d6c0598fd51bf63d2413488cd1e2902ce1ad80b303aa095c1418db106fe376a0ddc6330925068619483a1079213b42f881f103de10740d086bb08d212fa0ccc5550331069e0558329074237e2055c329074205ac18d8313080a01c418080ab066a01ec3848755034e07ec05381d703a606ec75d8f411e6202342f790fd08763d0c2768f450aaa3ce4a08819906fe3c4a0ddc16b07420c0419a807b0e121d5420281a7014e07ec0e987050e221c0c3e180ab00e206ec79f853f04c506ee03883a10376098e0658198837715542b08f3b00e243fc2f78e4d19563afa0d3c16b07420c0419a807b0e0a1c4487f81a7037613c42f8808b1c7906ee1d08eee834f05ac1d08301066a01ec382871121fe069c7728e3d09da022c2f841a7874250441358ecc833343740dd40ab860201c419483a1062a066413180ab01c6036c07382ff1df6390404581bf0be23ad427684f11dee3bf421582e10f8a1d143e881a709260e94319863521da3b6a170d08f04d63b4a131c3a100e20664180816b063601ec382871106a60d64131808d037e17c421d833b09da43fc71f941104d638e2131c35906a605ac03d87050e221c0c19483150626098c44386d506ca0db4170833e86db43fc71b42e186761d0c03081db034e3ff41d282e11e6643fc71d436587423b9a131c35906a605ac03d870d0fc61c0c3a1830106520c6c04585f10876132427682631df63acc73e84f703b642b2131c315074210540b5807b0e1a1f8c38187b70f860c4c7728eef0856505424986330cb618d427c8edb279e098a1acc16b00f61c243aa83a1080a07ec08d81d31cda05ac03d87090eaa101408d83530e0a1c441d0807103320c0418d808d037e17c421d84ed21fe38d4718941104d638ba1a9c3a125a90cfe87f8e2a867743fc721430187420c0219ac0e301ce3ba2194c3a1012213a42f8830183e24b5217fc0e301ce39fa00fcbaf003e2e9a16ec3ef140109861de826083ff1d440ff42c787824efa154d3bf07f21f1a14fc0670112134c807428d85ae4aa2142d10525f105962ab816484ff459437c426380460aa2127c18d0029085e10b8003049102f61e486e5017a093c32993310675093e16380bd849e194c3b280bc849f0d4c37283c92662241405e809f0b9617342db86d901ae0bbc41a40bd849e02f41e481cb03d604e44778ba8849f170c12741b98786194c252913f262a06e434486930bee0652127c6e5019a0b1a06fc0df1c3d0906265884c846f1cc43e1854909b241e48164177808201d4a4680e31da500c60858176803b00c400e824883e73c4426c8f1881ab03544eb41df87824f020e2c44123f9068e0d2833e833f4e0c63541678aa20e020abc5ad1951028e22680a323f905561e483ed083900360608653013e1294006414d84620d9209bc5a90bb904ce19b83f9228d04362e98523021904460ae86af033e16340998137006e0444230856a823b1a2c7b9410d9156035a03ccf95043a0e1202fc2831be500d601a805f00f2141c067c00300e749dc036c0a5079e45cc03981ca806b01e4001805f006a) (ReplayFast.packedGroup 6 0x1c4407b8ddb01e6391401d806381b2025a024c0191cd1008e7668ddb104205e482b8e6880430084031835b019601a400a81568043008c034818100fe0124011802100c64a9c3cf878d26e2238203fc06300920c9c06580690042028ca2190c28047008406582af00d2008c03f806306b6005439b407f80c60d6c0658069002a31bc03f802100d2018c18283d30e024ee414580b280ff0284001807e8143018c0348021060a1c0414580aa8093012401082af0292018c1ad80a1006a1cda031c063059e00d417140a381962632031c0a3004203eca3a80630d661adc34f887f06aa15c4412837480c7008407d947501960abc031863300460d542c988e1019a0aec1458102819b008415786330046211c3da88430df603eca3a86ad019a32dc7964063804203eca3a8355004203eca3a86ad055e164c0a4806302060334470410390861bec41e879d1f72032c15d83e32056451486781dd020206a43a587a907be0b9c16c867680c70084a3a80cb11c2430c1448087108e1ed442186fb107a3ee40108305037225c4a0c8f5b257a102442082e701d613440eb8063135631547b78fe681f7000c356802127ea01fc07d88eb0f4a21ac18e86b712e20334144884081f7000c010807f10d60c146cc8882819b0c1441e8843108e25c43bb86fb0f6a1aec35e915328323d6c20480930cb213cc1e881cb256e1b7a03fc07f0197012401082af0292028c37180cb019a1a3c34b85230a5603ec0c683ef260a3c9445e82f90fed03ee01080a10166238414584eb07c90336051804900421d040c680a105c624bc05983270d660a2c41e879d10360eb40d285a9091e18ec30783e481971b8c32984a5071e03347cd8f710c92193c59586688147055c051897e8167518465940a38092008415781490e6e01a43d8819e80d301241c7804902aa02cc04780690a3e028c0c340b382aa054c3a686930d2a1a1c346808d0146063a034c049011e01a42eb837080c7008415781f68093103400193f5273a00849c983548043000c010939d009202cc1aa80a50cae4fd41a191648043018c05980490f3603ec001836301964c143448123014a195c1e483190622444498e81b1004212746c440fb8092041c05940638166012407d810700c503ee024939d031a0d52031c0b30cae01241b186e3102a1a24345868500c6051408285c501f502861268bc280d707341449354809302cc1e781150b5e01249ce8c6f00d62dfc0018ab302060f845e5406b809204542d780b3000625a40d0939c80930454059800300d602940cc8049045245949c889090d6e3da4088404980d616bc01a81990cae0f3c0a58211128e0bf4174815d07c6028402486b725f620f4279880d24ee053c22084a524063002024c049021a05420aec211128e0ba417e8657079e052c2d781b5034e2c9c05081a319021e54086c6af02ba04320d1c1cf258a1ffc1c1419986d64fd41e28129a2ca214c0dc4115816601ac08a803518de0b3c0cc939d079e0f8208ac0b300d604546378129197a31649ce80a50cae0f3c42d80030d5a1cdc55980b906460f448fa822904220ab40d1821d067204ac8368a68825331649ce806b014a00948fe8737088204a440580030f4a2acc641801706460812094d26d002d04560598129022a2ecc1b58bfb00d602940018b15036e30840e2853b0a6a47a20e2ceab240614dc93141b7a3fa11049058c1e825301ac19b800302520a4c14b833713a606ce0ef80bda7b206cc05e4129879e08441dc8229036e45949fa4115816601ac0948915022a0f3c0018383160e4594114894705fa071418b81b12221071608a920f093a09cc9a4814e825302cc035800302524fd48b28229035d04a605986ad000601ac0949385028a018c0f281c504524e445a141c580c605149c281c483cb459411481c5862e251a094c0b300d61a5c29181c50172073c8b283d104ce08a4094906c838b148c28780a5063a2d1c58f86b7107a210c40686fb022208a4090941722e5044631381c504fd01ae4bf806b022207a45ee81e500062d020f4c85b06a907961aa81cf0ae2157c412887e839f4f2c8f4411180d625fc8618355002a0b8c0128bdd0006040c5a0406b92fe430c1aa85af00d6005417180251786000c0818b2080d716bc4bf90c306aa029432b81110422251c17e82e900d64b141e8823b22e62f0c08f91e900062c82035c5af12aa25fc1aa85710abe21fc2e9852328da11ac03541118b5e25544bf83550452000c590823d039e157c088887e839f3eec99d811f0646457c5e141b9834e06d62f685e90eb9069e97d85eb20f5068655981a10e6e069c0d7d3cb0345069e1918229047a090c81386510f1205140319017062e47e414488510759068e8158789202e0c8c1e7821105120eb40d291108343216c9ce41998e6e040c0abc0031565040e1e980b881673eac0ab800304e202cc8b2822f046a23140a482f306464dcc34f8607241620ec3c587e50a5e10a4081889511223e4a0abd1cb159105560da852b135105260128022825309ac4a34123928e2c2c8fc411590ee1d82059cae30b5e2b0a02fc4f50cd23b7a010c14f0862168a00bc0b30042005c5f981a10291008600b8bf307861b847b38c67188a055a00bc05f002e30cc0108bab07a6000c05c8b50804300841e8805f00062d4400b8c330173))))) (q (q (q (ReplayFast.packedGroup 6 0x1e54155401180463a440088ddb02ea009a011c0111bb6008c734817b004f122c78b40238022376c0b5810b00065012008c16b00e205e40bf88211cd23c5c08580571e3200442ab8163216e034c75c90b527ba3c3c789846f0b3a1fa478a4011802201c40bf8f1700ae05e4734882102d6008c013800303da03440628f1903b2042c07192f9005e50bc2c8888706e500be7878f0d1d7207cc788810b00c2352c29f85510ab2012472280530136063c8ea9226804f01c40bf8f1700ae07cc78881791cd2208408580e302d6058c29f800325f23c3c020912d21bd008e038817f1e2e015c0f980111e3207640bc8e691042038c0b581bf1c8a42dc29f8f110076008c9338f12804742dc2a88fa10d5e02340858d4b242601648858083216e14fc0f3810b00c2000497c8f0f21be1f148068711201e420c16986291e290046038817f1e2e015c78c81d902f239a4410810b01c601840b580011a961a5c3488695006e3914041803b00460d6c1be833706720cbc78692f91e1e01a478881f30022009c75c808d037a079c85b9123005e18a429f80ab00b23c541298e76804f00ec78c81d901c6029c0138f12802303441698011201e14fc80690de804f02440d28f0d00763c64030802701563c2416f80628157020c152845d055e3c6c04a82e70ebd01a62ab90b71d72029c9ee8f12804700dc722807102fe3c5c02b81791cd2208408580e302d6008c82d8fa125ee059406280d10a7e3c440f9802680b7000c09f40279d723c3478c80491e1e016c09f834d0662150c77f8423085e009c22a8f131e121f142ce8e0d0fa218cc24c4049884a364c22a403780e205fc78b80571e3207640bc8e691042042c071806102d601240f681e71d7201a497b816503e63c4429f80851e1a0344029808b0136088c01b842308aa403480782d91e160b0c0b682a681373c44784910d02b2004c806845480d3014c08592da80c70e9c0429095035501260298821021605ac96d8022800f412c6ed400181363c5c0038ddb00c63914766817f00d23c542f780f11e16018406c80ab1e2213340248f1b05b619cc27d908b0fb2000401e87cf1cd2074c0df8eb88093026c78b80071bb63b340bf904b00d23c540318e4501363c5c0038ddb1d9a05fc2f780f11e16012406c87090eaa1b5408b8f0c815702ac2358f0e8157026c78b80071bb6018c7228ecd02fe01a478a85ef01e23c2c02481770e121c343aa87e309f63c6c06580b50466101c055406380c63b32050c4cb1e25018e0038ddb0076026c78b90310e0a1c440314007800e11e4788400780d23c542668ecd01de391404d8f17017e27243ee87db201a1c449598e690142001c22a853f0a8a3a440c48018814303bc0318e448137012423a8f110136391405980691e2a03d478580cd1e36519c3ed87110141033603380691e2a13340558ecd01ea3c2c04189bb0e1e0282059c09b1c8a376c06c80b3189102ee29f8d8c816700ec801409b809211d40778057013611fc787409b9d9a03c478580ef1bb601a478a8f11099a019c06c80c30182010403a87030e1a1c1c3db87e3013619cc78d86d50ce23c3431981d702b2533478486451e25026e0348f150f86363429f8ecd01e23c2c266806701b2492427e8f130bbe0b0475c808503a626ec0578f0d00ff1b5478d40579d9a01fc6ed404980923c640348f150bce3b32024cf1901be3c4402b8e451d9a020c03380691e2a133c06c80cd009201a478a84cf0166376c07a8f0b05b20b547868f0901961f743ed900d0fa21c4404d8f1308563cfc31884910a923ae42c98e91076206f204dc0d9018219148498eff22860abc04d40b380d23c5426780d9083200ec03880691e2a02fc05d8d4b201a1c1c875903102d620840bc80231e2e39a408580190a7e1abc2a88d8d03c23c3c21180590509012678d80b31e1603d46ed8ecd00ce01a478a80bf01e603dc42587dd0fb21c1c3fe90eb035a05ac41081790a7e012207bc0b31e163b3407a8ddb00d23c5426780d90cc6106405f900d0e0e116c6f690eb0a7e3a440b58179009103ce766808300d23c5426780d9019b02b483440b38106019c0348f1505b619cc12e8ecc80af037c78880671e3201a478a80f11e163b340598f130112015c78d82db0ce6097202bc0ef1bb601a478a8f19019a015c78740cd899e461a02bcf1308563b340ec80f11e16019c0348f15099e036402b8f091c3e403422a854108fe3c5a02bc0571e263b340788f0b01de01a478a80cd01e60b1410b40f39bb604c477f40cd885602240ec806700d23c5426780d9018602fc0608d4b0e061c2438687c3023226ec3aa87e308aa3c3427e853f0a920c0c3388e9104061b44321816b002102ce066870d0fc601a478a84cf016503360778ddb00d23c5425980cc81bf3c640348f15099e032c3ee87db0e0e1c440348f1501be39148418f0f189211b46ed40df81de376c0348f1508d603361368f0e819701a478a80b381b213da055c6d51e19028e0c88e908143424c13e8efe80d303cc07b8e451bb601a407b8ddb00c203cc722803b01063b3407c8f0b017e02ec6a5816b02fe20840bc80231e2e39a400c810b0a7e155c2aa8f1103e63c640ec82590e061c1c3e189bb01be437c22a8f0d1e123c3c2118167044a016c01b407f82d620840bc855511a239a2034d0eb0e0a) (ReplayFast.packedGroup 6 0x3c2c03f820b00163c4c0038e690c6a1c5c25c8e44812b038c0038e69007a3c640f8800100b6138c27a8f09001e3c5c81887050e2212e472280952166094c13b8f0a80b7003c78b800b1e26001c73480111e2a004c07585ef1c8a016c6ed803d00e240c4787870d00c71f8c028405b802639140078f171e2a03ac78c80071cd2016c78884831e1e02eca3f405b8002022c21d8f1b03e2002c78984ed01ae13d41768f091e1619cc12a846d1e1d003e0078f18809f21244dd877e809312e405a8e44801f11d4788800b1e26001c734847f0092003c29f85551e7e028c748404988fe3c3c0058f130022177c2f98f1500e2122c6ed400f890a3c3c0058f1308ea3c4421584d300223c54075848b1bb6523489487030e1a1c1c3e187b70fc64b8c24987670b26196c78d86cf0d9213c40e880488017003c7228ecd000e39a4009804f1e1e012c0058011012e018a007c00f1e2211d4005400f800e3b340078eb903a6021402d80a7095e3c5402780910022000493b81c9078602ac16980d703e23c3417382df1e3619147b640ab899a019c07585ed1fcd003e02d80a7095e3c542668ecd01d612d40058091002200046a581eb01ae0b4c0e186c50bea0b0429f85551d220754007405b895e3c5476680eb0022016a053c4af1e2a3b34075801109d2016e78c805b03b2179c0fe40a39f024f4a02dc011009e3c3c3a98707291a376c245800a809f12cc0688e448017029c722805b0146002c75c804f1e32001c7348101014e391478b80110a7242f439787f9095e3c542f185870a7e4f72051c0a71c8a013c78c8f17000e39a47888541095e12cc78a8f0f1b1a35f4a3f404f814e39142598f0f1d9a001c7348f1700163ae40808011217a1cac0e986411e2a02ac0f780a28017033478a8f17014e39142598f0f000e39a429c804b00163a4476685ef04a1002e0058f1903d6168427480a71c8a02440038001022606f4027911519560cdc1fa838a809f029c722800b1e323b340e185a1037a044c27484b31e1e07ac000809101ae033478a8f17009e12d406c8b5505420a8c21d828e81b3001c73485390096108c21a84471e2202ee3de87dd1391002e0668f15014e391478b80071cd200442f18ecd03b203ac0fe87530e6a05c474881e70016016e2598f0e801703ac2f1801103b207f43a987f50e561d3c048848f000e39a400087210012002c05d805b0159033605384af1c89029e78b80071cd200440498ecd019a004c78c80a71d7212b4787853901b2383c74840d98b422562053cecd019a3c640098f17014607bc055872b014d02ae3a980aa81a312b400940cd800e39a40218f17002203740ec85e521b5032e1418f0a8177178c78980071cd200442738f110a82522a031c0631bb5004e78a80e1000e39a40218011002643446ed401389063c5478790830e261cac80680112636376c0038e690086032c78b80130a6602ec09680cd08ee3c42066d0830e261ef4806870f0106019c2128d8d05e2112437386a5045e0c9480940bb800e39a407f81011d223ae40c89225216e02ec7884013a1061c4c39580e100861c64009812e8197420c389872b01c214e485e80130e3102d60038e690086004474880ff03aa02bc05a872b025e4b1c2b980c5890e3c5a05ac0071cd21c4c95940af800e39a49e9833d0e65025e25684af015e3c3c72287130e2a1c4404180dd0e6a1d5405a8eb908e6025a05ac0071cd200440808b6d0b56091a04bc0071cd2025c0f585a1106214fc2aa93d31d21025e7888067000e39a400880011e3207cc0ec8097207a3e741698e9103ce18a2059c0071c4239a2053c0071cd204040088f17217a029a057c0071cd212bc9598e448157000431484df000e39a43a3909101563c2c27f82ed05ed02ae0038e690202074c3a381a90b26000431480ab1e36004407481fd01663c5c057846f1e2102be0e9808500ce136c05740b38bbe12b478780071cd2040426f8011014642f42f287271e321f0c2ee8f850a7e3c4426d90de8157004417782fb1e16028478640a3800e39a40518ddb01c605f4053c4ad1e1d028e0038e911cd20404008847d1e1e42f4393873128a211cc78840a181d2420204bc53f0a92025c85b8e9081370004047843b1e32001c734801109ca3b3431f80e903b23ae42ce81fd28263cd204bc5410a92028c78b4069802207bc0348e9080e35234829824080b301048184047802211b46ed80e700b1001e02b8021252600440038f0f00ae3c540238e451d9a06fc75c81d30042177c07581fd0ea61c1ca468ddb0eae1f8c23b81c71e21015e2838020800f011c72284b9008e391476681bf1d72074c01085df00223c5407581fd0ea61c1c241800680a312cc05084f6808f01446ed8ecd008e015c78a404780e23ae40e08ecd00a2376c0238f0f0042352c04b8f17096e17e204bc03b01b6352c25b80970bee1c5478c87551e5d01c676680511bb600ec06d80210bbe004486c8b6c80a3011c2418f0e808f011c06e8ecc808f01c4748804700a2376a023c0470022018a038c047232600842ef80110eaa01a63948ecc80c743ac06d900280b70b4c06b405989661d64789405781d6004487c4051821601440c4805a80a7376c0089044809310ac14f941509260b4c33186331e361b54a204037a4b61c12017c427088d00460088ecc8047)) (q (ReplayFast.packedGroup 6 0x1acc035869f010102363ce88cb012a4c4404640958f3a242c98888ca811b16b4488406980d20234035818d012a01444c440958b5a254a046c74100d101fe4759311123901a601085df125216b4034407580062212038c5b122a101be00188c280d700842a9899d0b5a259a034c9370aa624ea033c6e306364f32031cd050d8900360108553001a21a44938020801b0084127800d13060e4c475947500c616b45628657014a141c414911e80c731d42ba8c4a801b008400685350b5a0ddc9cf400d8042000c370806300ce15f435086b3107a141c406908d001a278a033cb1b28ea2aea031c24f0d5a008420086e1000615c47b9806308824e7c3508b1b013a3aaa031c6e1023a02941e78657098a4f6c01b849b252a017c64683fb14b1016e16a820b233501661e7806e801b3c8400182310019014e00183a280a3154c010404b81820ffc18388b88093076ca1140478d5a0aa2021c02916ad00ae01f821f0519009e18281b8802727b4546812b1591003650289fd006a009c4fd886700264fdc00689f8802727fc502804311d6182434f8f6b0452004c5018d9909d6196c17e82890056425a021ca0511d618241279373107a206c98286590c720a248ba89f1100e329c4ed402fa59a086a014cb2711a6235c5a68047166615d428886a1254220f441d880d1036043c2c9802f11d6010c3048f2106f2111422187e5151600a41068b0d0516201c19687d30c7500be4388b47021e2d3401a88d9001b00bc200800d05d5011e4388951168d010e9cf88ea806f142c7e3402f8dc20082015c6c10d7a1b0c1e48f73243227cc4ed89f1100e206c41394191405009e2ef802080271acc41e881b11d6182400a86ad13b6004c32c80270c760a2414582a913e1009e4f988eb002a1acc41e881b10861bec42387b513b6004c3bb886510c2135c31a8a03281a454c95e8f5b196e197c070812480271824403863913e20a241134011879e02940358210801f1a7c0b4862e801703948bf803f203d00261fc816e800f03ac2b640019d9a00240008f150bce03ac0058f1309aa001c7348011001e3c440098f0f0096109c03884f71bb61f7423b87bd1d023c5a009c00f1e2200040098e4500123c542f38046801f00040098e4500123c542f380eb00163c4c21580271e1e00ac78b854103c24034007402780163c4c215800900023c542f380eb09aa004403884f71bb61f74013900d03c100ae00080131c8a002478a85e701d61204029800f8fba0142000c00903b2002c78980071cd200440078f0f00960004015848708de376c78880e300ea1c1c14f402b9e2e002c7898089001e3c3c00484d503b2000401b8ddb000e39a429c8427002211cc3748f10804f00242a080268003000400484711e2215042428f16800302a40008ddb000e39a40078f0f0096002c789800909aa004403a87030e121f0c3f390df1e2211bc78b85e5231500060158e910196000416c82d505b63c347848f1b011e4072015c0b105a6002c789800f1e1e109c0038e690096002426a81d90112004407f93d3218e1ccc3e8802b1bb602bc7228043005e3c2a021c20700163c4c13a8eff04163c2416181bb054d00be004800b1e260b6416a82db1e1a3c2478d809b0bca0312015cf7f0e1202ca007c02b1d72023400781e70146002c789800909aa07640038e6900220004030803d01c601d438187090f861edc08c875505a607f406b84e509c23c6c788842b1e7e50542d986670931003e00480071cd2004474880491bb600f407180750e0608dc007402b8012002c78980071cd2167438f80a2801f119c788400980163c4c00484d309963c4478a800f08ce3c3a007c00f00163c4c78b80071cd200ac6ed803d20621c143dd8539005d00ae0058f130012134c78884cb08e63c52004c0431e3600ac78681d7001e3c5c78c800b1e2602240038e69000200246ed803d01c640c404b87050e120b7c38887550cd2016403481eb1c8a17bc75c8f1502fa12e4787400980563c3403f800900b60b640654009801e3c5c0038e690012019c788846d1e1e14e404a405b80563c340078f1703ae002c78980890f9e1d3c80787bd0022432478a847d00b63c3a02cc1d7000e39a40088013059602840fd82af1e1610146bd404380563c340eb800f1e2e002c7898089000e39a417380591e1e018c722804301ba004c04b80a388fa376a04bc061012d018e0158f0d05ce075c0078f1700163c4c04480071cd2018c6ed8061007a038c04bc82b2061018e02c8f0f00563c34173800f1e2e11b4788806700c612e478a406380163c4c04480eb0bde018ca234059801e3c5c0038e690a720164004809580163c4c21380071cd2012c00884470f7e1cb4097405980163c4c044800f1e2e00ac78681d705ce00dc6ed805900ff03a4065405b80163c4c21380071cd214e4025844680b3002c789808903ae0b9c21380071cd214e4025900f0f7a111a01bc06101c620ac02c402b801e3c5c0058f13000e39a403f8f0f009614e4213802b1bb600dc02c402b800e39a40078f1700fe3c3c29c8f19002200040158f1b1ef610ec722808d21aa040475c402b800e01fc78c81f10002016c27184f50056477421c402b80163c4c78486351e1e3c2c13e8eff22fe1dd43eb802a80ff3c6402d80951bb607c400084e309ea3c2413e82831dfe) (ReplayFast.packedGroup 6 0x2401a403795762c6ca3a8c3a8013021c01b83c30dc20cdc9cb83f9044e1b647d18659278206949b085b10806003442186fb107a1fec2008553001219d4279808d000e4e942cf848f032a1fda046c009011a0034370855300ce021ca3a8971001e16b40494009811a154c0018367001251d4a264037801a1b842a98067010e023401b80930b5a003c62f89711581024e00680670006305c004897115ad023600686e10aa6019c0438003008602342d682991625023604380030692003a01bc00d107a20ec2a980870ea2050c0468abd006e2b14304809321f6171c1ff820081272aec9d286a110e900de44b83070ca600dc220920b15850236006883d1f72154c3a88143205616b429d920b15b1021e0108553010e02262d68006802b019c00a408780421b843428f73010e005c0108553189e1ab45bf86ab1886000c5948c610c0e36443c49376810f1ab401086e10d5600d404393cf10d1021e01086ad00ce00d434280150432000c5908b7701061a7435a9029107a211c3ce87b5010e0f0c5e1408787a6235405c8ac0810b1b6c27886d880cf00848eb83c90dc6019c05f80d307e64f342e6825f0bc21b7489286850431019e02886e300ce021c36e85cb0109021e8eb83f107d2102c09c93d5013e2302033c6e30792021c8eb840b27aa172c36a806701ad021e177822c810b0f249e6841d229e17c2007cbff17fa02141ad8c030c0e000c5878c05001a4e44a3a88430df6021c00786770cea03b414682d71fe1021e0018b0f180602146029475155e003441d869f0c0e196432d8c0102662ec443a80210aa640241954085980a020e01a8bfc801b021435986b70106003434f815f060e03044318898810b1acc35b80830d3e1a844448c7c81070e1c010404f8042402432c90fb07a2013c602810918d9013e4b48021061e000c5948021085a2dfc19090090cb243ec1e88a5f17960abc635819d0ac6183c00b4025804a013a040c025015901fe012825c80eb00947f44071804a416202fc025201d00ce1e786550aa6409499880730d0e1b5c09385cb00bd004611891e0800f001c657801100062cf45ec8009189a073c2c1857f0aea297464c901518ed004600883c11942266401a833703be4efc14b8293017900460018009967a2b74a3a8ca0800f001c004801100e200cc010404787821b8435683f902664d840b7921b0b962912019c03306ee45941148507008e033a039c0c101861452023c3cf0d66210c37d86e11fb2423443184f3138219d417e86591272005414a905c806700cc5eb8951188e31c42ba81ce8067262c37080030782195c81285070d161a149cb886300e50046038803300ea011c65383c700fe08a45c786a325220044359407fa04e1e4442386b308b234c435b858522ca2e3c38e8a5680eb2f5c023cca7031900ce1f483150cf1002600380710012009e0138229006606bc5ed4027804e409c03f829b17b5009e651878f100a01d2004c00700e232b46518009008e009a03fd02726de2f6c1638b96804f18240528027204e4dbc5ed8227172d011e6568ca30c12267c0528027204e0d149b78bdb063e2e5c14b82930365009e3c788050c4a0d1c0104009933e08a442b8003128e029417480211d06218c03640078102002456f8c1b000e01c46518027172e0c8403f402795be08c4013804705120ae43bc880900eb45c400b402795be19640ff40098102001c038800928ea009c32c8075182d009e04183f924361b84a3a8c17004e324a041d475002a18cc60b8b8f004a1a8c1829475130a0e9469893a325221acc51d89c104560b9c1ed811f107a211c26887770f6a4af407587230ee60a448a98093264d01d618280831475002656b8081000e00d403a86b310862044356833707f2008437089510802486c32c808526120e348368009119e058c36083bb1f463952042c24b02c22b6203ac69f15b1001e038800715be328c5ed8231064601d2003c071010a51d460b8305193a2f5c4c28c1700e2001c623408595ae2a940428035157a2284010837705ea051a042cadb157a00841bb8212810706e422c4007804a0c8c34f878b0b5e4e8c51d89c10a6e0f5c1ea8661000e4d12040c0710102328c3a0808314ae0324a1c8c9281072e3c4718c4681031d040c68b9706422b7c03fc23100eb498400b407180062cfc0388b370e820632038c003167e2c4c0388305150a01d40018b3716724dcc905884308821bec090407580062cdc1149391167101c60018b3f00e21a7c59c4071804a000c59f86b3108e1ed44e08a3b09a22c4c463840f081203ac0eb82e70bda15b2008c83d023e1e74008406f8d721b0420f90a480d7401c1a790c080d316b42a98cae805301449f6402580d6009441e8094804b00940388083010e0144001808d053602948fc82811c8d00963bb8083010e01fc037807f0eee01a40358083010e009415e9153000600a2012c0750b5a227c3ce807126220094446407f8eee01a40418087114a454c4de406f912a0af40374071810201c48a0881d107e0282038c9d100d601a42028015010a022400180a7135a154c370809b132a20f43ce87fb014601fc4bc807126c1029e0358081000623aca3a88ad00d602040948068810302040358087137213ac4de40a38006154c201808c8143008404dc06b0d6e025e290800c812b))) (q (q (ReplayFast.packedGroup 6 0x1dc002803d00821ee49a786a70f121e4c1b4904d1a4633f4697806d00d5003602580570016004c012869b00860044852835b005600a40138c35001e28cc006812b1dc500a613d8d22804f0024636802903f201a465f4011802a015c0098d610096002c01282d702d601ec385878506160abc34d8010804b00546b08d531a4a009401e80410076008c6808d4f19ea05ac0cb84b300f635546a8870d0bde132c87b402580ee1c2c38687850fc621244258d4d1aae1b546ac82db09a213ec8be81f500e1008e01e803b007e340467a80371a7900460048cc915e61a6c0218cc9004600944c380330e0600447f6860d0f71009601e80412535008e664869b0086181c8b8801110262ebc3c883991aee0d2a00dc16b00f61c2c3c2830b055e0024664801700aa181c1038011295d004e66f80130036334402b86b9032e0172009c05719d2004c67784d10059004e02b8ce900163364032804b05ae004c0138ced19be1a14345802508ea33ac1af80230ac201f436a838d2149009602b8ce900163364032804b05ae004c0138ced19ca133436a8ce1004a3352016ccdf00363344009804b0016336416b805719d203b43c384f9055e1f743f0806b0ec61e1466b830d051a10141ad90a4804f01fc66a401b8026006c0048d768037047c009805719d2002c66c806500960b5c66a807f19da1ae400d8ce508ea33ac99286030ac2320200dc01300ae33a40058cd900ca012c16b807f19da03b42668767004a1f7467094910daa33ba009c02700ae1afc25f804b00ae33a43398cef002a1b0435c86bf225e336c0ad8cd705920ac4016801319ca11d40178cea8027009c671842500ae33a4266802d0d7e131c025867319de44bc66d815b19ae0ac400580150d820b2400d8cd9041e0b5c03280ed0d36004c668942f037e03f40858da500e9004e34d8009002500b6013815b00360054005828719b2012c02b8ce90ce633bc8978cdb041e338c16b806501da00d423a8197032633946688cd519a6133421280ff005900d600a800b02b60a1c1cc804b00ae33a43398cef225e336c66b82b10d821afc16486b919d6066c3018433006a2b82013c15b00ae012c0058cd905ae019467480ed08fe11ac6758ce5099a009c022804d0966339c675869b013a3cfc668900d25f206fc02f810b1b49013635c853f12d90116675801519ae012c02b86c10d721afc1688ccf056e00be30191ec804f002c00a846b009a00bc66c8ce50c56015c67484cd08fe33ac1438cd70882012c16b80ed0d821afc013848f096644bc15982d1199e336c02280590f021f6c379819b09ed016610490110eb601646de40278732015c67484cd19d6012c0058cd905ae01940768ce70856019c04e81e119a240340c5802700bd019e67586b90d1214fc2a2854119a633b48bd81ef09e2180c09b404d801611ac6728cd919ae082402587b9042a1da466787cd0099017630180208097005402b8cdd1ac2012c02b805b8d724234010404b8032012c3828711002a016c68181791a51016e00a805b21fe33da02dc16b0d360054a17810b1a5205cc686404b802a426c624807700f634fc67b803d02d6340c6ae8037814a01aa013ccd303aa3352005c057001609bc6b5400b84de099400a80570096358434286b9004e3d5c01b8d5d1a82356c033909b00160b546b887030e1618cc17c876b0f0a19c4a20805b0442034c8234037802a099402580571ac2009c7ab8d411aba0ac46ad40278012350400a8d5d04b61a6c02e8073004e0c1401b8c2c80e7005436086b915fd009e00a8d5d0ce635c46a0909b0e161e1401f8027044201e436a80731ade133c0384079802a35746b284071a5501ce71186d51a1e078c6b74027802a35743398d710d0a1a2c34d868905b20b541818d651ab62ae40078b1907f21b5489780790b4616b4013405da1361c343f1803f0d36010c6648231249e02dc27c40558d7e1a6c02e8055098d019e01f869b0ce6010c16d924f130e08c43868c5f0fc616bc27d4059a2ce08e2026c4b3282a339a025c26f19bd00de1188b188037006c671804d19ad00ce16b9073130d00b60ea80748037010401f8d42802b1b0435f8015003609dc0a5401b8502005404786bf0d0e024432786c10d164804045801b005a0bf434d82491ab633e46a080d5056a22cc4548d99115d005600a803710c6008200cc0090051005600a828105060024014801919be34ac36086b90d7e1a6c019817903ce0d5c03140199a561b0435c86bf19be00cc0bc801900c5011e0408702806700cc6874015806e005401040378d0a1ae41768a54802b09dc01b80150b9100de004827705020c4c18a869b1a8223742e480208067337c0b98d2a805f3364672862b19dd005636086bf0296031a004c021010e154c00483cf1fb200542008037012e00bc019804700e6012c1ff80d70b960802025c3cf1fb200dc37080870db202140c2812280671a2c20086e10aa6218c2c7813d12720ffc17c804b1ada04eca1e402f8306002200ac009079e3f6404386e1002a016403385df12a2249c029802f1a1e34ac09a8d67006619bc42f848b19be010486240338dc2016434386d72292173401940478806011a01bc1330802154c039830680130024003c553000d00264a885ad00121b8403380870006020c01b86a1011a2b04a3c8c5e811b) (ReplayFast.packedGroup 4 0x3c6928d231a7600ac1ad806f0daa1804010400f82f20062006c00104f60004002801500ae004c6b0804b00161a6c0068d25004634f468080770e061c143a18711212633d4a1781bf0216347c68580490b56203a006c2d7001a19cc00a8d610d0a1a2c35f869b001e352467f801100de0e340858901027d004669180610d820ccc36a8d091a8e011c826400f85ae018400a86c1213600ac04c87030e121c2c1ad87550f0a014c037840506660c24158800f023634ec6798d27225e1b546998d39238e33f40df8140801f341c68e80810daa346a006c0150d82354c69a8d45007e00ac1ad805300de1014199941b1a2d0006007870b0f0a1c0c02b800b0096004c0028015050e016c6b586731ae2000416b8d6100c21a14345869b001a34ac1848081055e35bc00e86d5200a35941c29115255a343a007c0570026005402d8d6b1ac21b0435c86bf0d3601dc03d826d007200f46b3806308fe00c409f400d86060c1438587850e0635ac6958673010240046b88d6f0daa3592002c01500ae004c6b0804b00161a6c0218005050e08a400082d7003600547948d2b004e1a6c0218c35001e28cc618858302561a7c9ae40058d36010c00a805700263584025800b0d821ae401282d7001a10141ca83a1083e0c3400f83d10f060c8438387632136)) (q (ReplayFast.packedGroup 2 0x6e00493bc80330024621401580122ca2009c009159100460048bca801f0024477800d80a20d42005c5530111000600087d4800b3dcc000c0210a0e000435c848b0c05000602b805b0002001402b80130096002c006803d04f6003c6a98d351a8a05e4015835b00a6008420285df0c79003e00a86b90ce6) (q (ReplayFast.packedGroup 1 0x44009853f0036002400e801680030004007401d86460532006c021001a001a00ac01d002500362d6801480130024006401d8012013a00bc009002d) (ReplayFast.packedGroup 0 0xc00680210dc20004002800b002a0062000c021000e16b437080050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31116 : (runProg 6 (evenMask 217) (s31116,get4 s31116 0) p31116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h80 h84 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u14 14),Z4795,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u127 Z1598 127),(R Z5613 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6847 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨Z194,(R Z4038 u120 120),Z194,Z194⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5198 u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u100 Z1859 100),(R Z5799 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2947 57),(R Z7198 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4358 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,Z5327,Z1186,Z1186⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6118,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3341,(R Z7522 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z569 u28 28),Z4622,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1386,Z5473,Z1386,Z1386⟩,⟨Z2255,Z6638,Z2255,Z2255⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4823 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1658 u80 80),Z5634,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6895,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z4224,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1064,(R Z5225 u106 106),Z1064,Z1064⟩,⟨(R u102 Z1902 102),(R (R Z5825 u114 114) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3021 57),Z7244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z443,(R Z4412 u120 120),Z443,Z443⟩,⟨(R u57 Z1239 57),(R (R Z5376 u106 106) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2105,(R Z6254 u28 28),Z2105,Z2105⟩,⟨Z3386,(R Z7643 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z597 u80 80),(R Z4649 u114 114),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1437 84),(R Z5492 u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,Z6745,Z2336,Z2336⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z4864 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R (R Z5758 u106 106) u120 120),Z1712,Z1712⟩,⟨Z2757,(R Z6941 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R Z4274 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5271 u106 106) u114 114),Z1103,Z1103⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z3206 126),(R Z7398 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R Z4450 u115 115),Z493,Z493⟩,⟨Z1288,(R Z5397 u114 114),Z1288,Z1288⟩,⟨Z2194,(R Z6362 u28 28),Z2194,Z2194⟩,⟨Z3439,(R Z7754 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4688 u114 114) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 Z1535 126),(R Z5544 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R (R Z6783 u28 28) u80 80),Z2429,Z2429⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z4883 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1793 100),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2831,(R Z7074 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z338 7),Z4316,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5292 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z5994,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7440 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z540,(R (R Z4578 u106 106) u120 120),Z540,Z540⟩,⟨Z1355,(R Z5433 u106 106),Z1355,Z1355⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z4774 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z5568,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2458 46),Z6812,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4804,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5618,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6880,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4194,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5203 u115 115),Z1023,Z1023⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5804 u114 114) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2952 121),Z7208,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4382 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u20 20),(R Z5335 u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6178,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z574,(R Z4627 u114 114),Z574,Z574⟩,⟨Z1391,(R Z5478 u120 120),Z1391,Z1391⟩,⟨(R u100 Z2273 100),Z6690,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4830,Z864,Z864⟩,⟨(R u1 Z1668 1),(R Z5639 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z6900,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),(R Z4236 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z5229 u114 114),Z1073,Z1073⟩,⟨Z1914,(R (R Z5830 u115 115) u124 124),Z1914,Z1914⟩,⟨(R u57 Z3034 57),(R Z7253 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z455,(R Z4431 u106 106),Z455,Z455⟩,⟨(R u57 Z1250 57),(R (R Z5380 u106 106) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z6306 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u14 14),(R Z4655 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5497 u114 114) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6750,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z915 u114 114),Z4869,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5763 u106 106) u115 115),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2766 u125 125),(R Z6992 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4282,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R (R Z5275 u106 106) u124 124),Z1124,Z1124⟩,⟨Z1977,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1977,Z1977⟩,⟨(R u127 Z3245 127),(R Z7406 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z500,(R Z4464 u124 124),Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5401 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z6398,Z2207,Z2207⟩,⟨Z3446,(R Z7762 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z4702 u115 115) u124 124),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5548 u106 106) u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2434,(R Z6788 u80 80),Z2434,Z2434⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4887 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1846 100),(R (R Z5783 u106 106) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2849 u63 63),(R Z7097 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5296 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R (R Z7448 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z545,(R (R Z4584 u106 106) u124 124),Z545,Z545⟩,⟨(R Z1364 u28 28),(R Z5437 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2238,(R Z6542 u28 28),Z2238,Z2238⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R Z4778 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),(R Z5573 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u46 Z2465 46),Z6817,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4809,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,(R Z5622 u120 120),Z1633,Z1633⟩,⟨(R u57 Z2521 57),Z6887,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4213 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5212 u106 106),Z1049,Z1049⟩,⟨(R Z1893 u38 38),(R (R Z5814 u120 120) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4391,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z5343,Z1210,Z1210⟩,⟨(R u57 Z2086 57),Z6198,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z581,(R Z4632 u115 115),Z581,Z581⟩,⟨(R u84 Z1422 84),(R Z5483 u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6719,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4834,Z882,Z882⟩,⟨(R u65 Z1694 65),(R (R Z5644 u115 115) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z6910,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4242 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨(R u102 Z1956 102),(R (R Z5838 u114 114) u115 115),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7274,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u14 14),Z4435,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1268 121),Z5386,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2143 46),(R Z6322 u80 80),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3422,(R Z7735 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z629 78),(R Z4666 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1487,(R Z5511 u106 106),Z1487,Z1487⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z4873 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R (R Z5768 u106 106) u114 114),Z1779,Z1779⟩,⟨(R Z2771 u125 125),Z7040,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4294 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5282 u120 120),Z1128,Z1128⟩,⟨(R u7 Z1987 7),Z5958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3255 127),(R Z7416 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z515,(R (R Z4566 u106 106) u114 114),Z515,Z515⟩,⟨Z1336,(R (R Z5410 u115 115) u124 124),Z1336,Z1336⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨Z3470,Z7822,Z3470,Z3470⟩⟩,⟨⟨Z705,(R Z4711 u120 120),Z705,Z705⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u127 Z2439 127),Z6795,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4894 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5790 u114 114),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z7188 u80 80),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5305 u115 115) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7461 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4602 u115 115),Z550,Z550⟩,⟨Z1370,(R Z5464 u106 106),Z1370,Z1370⟩,⟨Z2242,(R Z6566 u28 28),Z2242,Z2242⟩,Z3522⟩,⟨⟨(R u71 Z751 71),Z4785,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1588 127),(R (R Z5578 u115 115) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2479 u64 64),Z6835,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4819,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1650,Z5628,Z1650,Z1650⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4218,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1056,(R Z5216 u114 114),Z1056,Z1056⟩,⟨Z1897,(R Z5820 u120 120),Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u125 125),Z7224,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4402 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5350 u124 124),Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z6218,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z593 u80 80),(R Z4640 u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1428 84),(R Z5488 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2302 46),(R Z6738 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R Z887 u20 20),(R Z4860 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5754 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6933 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4254,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5245 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),(R (R Z5845 u115 115) u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3200 126),(R Z7322 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4442,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),(R Z5392 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6338 u80 80),Z2151,Z2151⟩,⟨Z3428,(R Z7748 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z641,(R Z4679 u114 114),Z641,Z641⟩,⟨(R Z1498 u125 125),Z5517,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2425 u63 63),Z6760,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3955 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z4878 u115 115),Z943,Z943⟩,⟨(R Z1789 u36 36),(R (R Z5772 u106 106) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2825,Z7049,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4304 u120 120),Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5287 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7424 u28 28) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z525,(R (R Z4571 u106 106) u115 115),Z525,Z525⟩,⟨Z1340,Z5422,Z1340,Z1340⟩,⟨Z2225,Z6446,Z2225,Z2225⟩,Z3488⟩,⟨⟨(R u7 Z714 7),(R (R Z4722 u120 120) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R Z5563 u120 120),Z1558,Z1558⟩,⟨(R u127 Z2444 127),Z6807,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4028 u114 114),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R Z4899 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5794 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7194 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4347 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5319,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6062 u28 28),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3333,(R Z7470 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z557,Z4607,Z557,Z557⟩,⟨Z1376,(R (R Z5468 u106 106) u115 115),Z1376,Z1376⟩,⟨Z2248,Z6618,Z2248,Z2248⟩,Z3530⟩,⟨⟨Z777,Z4791,Z777,Z777⟩,⟨(R u127 Z1592 127),(R Z5609 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2497,(R Z6842 u28 28),Z2497,Z2497⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z4796 u120 120),Z783,Z783⟩,⟨Z1600,(R (R Z5614 u106 106) u120 120),Z1600,Z1600⟩,⟨(R (R Z2506 u80 80) u110 110),Z6849,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5199,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5800 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7199 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4362 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z5330 u106 106),Z1191,Z1191⟩,⟨(R u102 Z2058 102),Z6126,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z570 u28 28),Z4623,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨Z2258,Z6654,Z2258,Z2258⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4824 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5635 u120 120),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z6896,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4230 u114 114),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1067,Z5226,Z1067,Z1067⟩,⟨(R u102 Z1903 102),(R (R Z5826 u114 114) u124 124),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3022 57),(R Z7249 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z444,(R Z4414 u124 124),Z444,Z444⟩,⟨(R u57 Z1242 57),(R (R Z5377 u106 106) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z6294 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,(R Z7645 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z598 u80 80),(R Z4650 u114 114),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1443 u124 124),(R (R Z5494 u114 114) u115 115),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6747,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R (R Z4865 u106 106) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1720,(R (R Z5759 u106 106) u124 124),Z1720,Z1720⟩,⟨Z2758,(R Z6945 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),(R Z4275 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5272 u106 106) u115 115),Z1105,Z1105⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3208 126),(R (R Z7401 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z496,Z4454,Z496,Z496⟩,⟨Z1296,(R Z5398 u115 115),Z1296,Z1296⟩,⟨Z2196,Z6370,Z2196,Z2196⟩,⟨Z3441,(R Z7755 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z686 78),(R Z4694 u115 115),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5545 u106 106) u114 114),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u127 Z2430 127),(R Z6784 u80 80),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z4884 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1796 100),(R (R Z5779 u106 106) u115 115),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2832,(R Z7075 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),Z4318,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5293 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7445 u28 28) u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z541,(R (R Z4579 u106 106) u120 120),Z541,Z541⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2235,Z6518,Z2235,Z2235⟩,Z3501⟩,⟨⟨(R u7 Z723 7),Z4775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,(R Z5569 u120 120),Z1580,Z1580⟩,⟨Z2459,Z6813,Z2459,Z2459⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4805,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6884,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4198,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5205 u120 120),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5807 u115 115),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2953 121),Z7210,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4383 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5336,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2071 102),Z6182,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3357,(R Z7578 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z575,(R Z4628 u114 114),Z575,Z575⟩,⟨Z1392,(R Z5479 u124 124),Z1392,Z1392⟩,⟨Z2275,Z6698,Z2275,Z2275⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z869,Z4831,Z869,Z869⟩,⟨(R u1 Z1672 1),(R (R Z5640 u114 114) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6902 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z4238,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,Z5231,Z1074,Z1074⟩,⟨Z1923,(R Z5832 u120 120),Z1923,Z1923⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7254 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z456,(R Z4432 u106 106),Z456,Z456⟩,⟨(R u57 Z1251 57),Z5382,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2128 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,Z7708,Z3415,Z3415⟩⟩,⟨⟨(R Z623 u14 14),Z4657,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5501 u115 115) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6751,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z4870 u114 114),Z917,Z917⟩,⟨(R u102 (R u100 Z1739 100) 102),(R Z5764 u106 106),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨(R Z2767 u125 125),(R Z6997 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4283,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,Z5278,Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R (R Z5864 u115 115) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3246 127),(R Z7407 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z503,(R Z4554 u106 106),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5403 u114 114) u115 115),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z6410 u28 28),Z2212,Z2212⟩,⟨Z3447,(R Z7765 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z4703 u115 115) u124 124),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u126 Z1544 126),(R (R Z5549 u106 106) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2435 127),(R Z6789 u80 80),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4889 u114 114) u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5784 u106 106) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2851 u63 63),(R Z7133 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4337,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5299 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6014,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R (R Z7449 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z546,Z4590,Z546,Z546⟩,⟨(R Z1365 u28 28),(R Z5438 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2239,(R Z6550 u28 28),Z2239,Z2239⟩,Z3517⟩,⟨⟨(R u71 Z746 71),Z4780,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,(R (R Z5574 u114 114) u120 120),Z1584,Z1584⟩,⟨(R u46 Z2467 46),Z6818,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z4811 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1637,(R Z5623 u124 124),Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6888,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,(R Z4214 u106 106),Z247,Z247⟩,⟨Z1051,Z5213,Z1051,Z1051⟩,⟨(R Z1894 u38 38),(R Z5817 u114 114),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4394,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5344,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z582,Z4634,Z582,Z582⟩,⟨Z1423,Z5484,Z1423,Z1423⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R Z4835 u120 120),Z883,Z883⟩,⟨(R u65 Z1695 65),(R (R Z5645 u115 115) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6912,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R Z4244 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u102 Z1957 102),(R Z5839 u114 114),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7301 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4437,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1270 121),(R Z5387 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z6326 u80 80),Z2145,Z2145⟩,⟨Z3424,(R Z7737 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4674 u114 114) u115 115),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1495 u125 125),Z5514,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,Z6755,Z2402,Z2402⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3935 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4874 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R (R Z5769 u106 106) u115 115),Z1782,Z1782⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7042,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4301 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5283 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3256 127),(R Z7418 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z518,(R (R Z4567 u106 106) u114 114),Z518,Z518⟩,⟨Z1337,(R Z5412 u120 120),Z1337,Z1337⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨Z3471,Z7823,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4712 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R Z5556 u120 120),Z1554,Z1554⟩,⟨Z2440,(R Z6796 u28 28),Z2440,Z2440⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4018,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z4895 u115 115) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1851 100),(R Z5791 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2888,(R Z7189 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z364 71),Z4344,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6042 u80 80),Z2030,Z2030⟩,⟨Z3326,(R Z7463 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4603 u115 115),Z551,Z551⟩,⟨Z1372,(R Z5465 u106 106),Z1372,Z1372⟩,⟨Z2243,Z6570,Z2243,Z2243⟩,Z3524⟩,⟨⟨Z764,Z4786,Z764,Z764⟩,⟨(R u127 Z1589 127),(R (R Z5579 u115 115) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2485,(R Z6839 u28 28),Z2485,Z2485⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4820 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1654,(R Z5630 u124 124),Z1654,Z1654⟩,⟨(R (R Z2556 u114 114) u115 115),Z6892,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4221,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1058,(R Z5217 u115 115),Z1058,Z1058⟩,⟨(R u102 Z1898 102),(R Z5821 u124 124),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7231,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5373 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2099 57),Z6222,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u80 80),(R Z4642 u124 124),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1431 84),(R Z5489 u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2304 46),Z6739,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u20 20),(R Z4861 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R (R Z5755 u106 106) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6934 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4260,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5268 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1966 102),(R Z5847 u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z480,Z4443,Z480,Z480⟩,⟨(R u121 Z1277 121),Z5393,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2154 46),(R Z6346 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3430,(R Z7749 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z644,(R (R Z4682 u114 114) u120 120),Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5518 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2426 u63 63),Z6763,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3963 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z4879,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u36 36),(R (R (R Z5774 u106 106) u114 114) u115 115),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2826,(R Z7069 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5288,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5982,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7429 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z526,(R (R Z4572 u106 106) u115 115),Z526,Z526⟩,⟨Z1341,(R Z5425 u114 114),Z1341,Z1341⟩,⟨Z2226,(R Z6454 u28 28),Z2226,Z2226⟩,Z3489⟩,⟨⟨(R u7 Z716 7),Z4768,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R Z5564 u124 124),Z1559,Z1559⟩,⟨(R u127 Z2446 127),(R Z6808 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4030 u115 115),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4901 u120 120) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5796 u114 114),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2939 57),(R Z7195 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4350 u115 115),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),Z5320,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u38 38),Z6102,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3335,(R Z7474 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z559,(R Z4610 u120 120),Z559,Z559⟩,⟨Z1377,(R Z5469 u106 106),Z1377,Z1377⟩,⟨Z2249,Z6626,Z2249,Z2249⟩,Z3531⟩,⟨⟨(R Z779 u14 14),Z4792,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u127 Z1594 127),(R Z5610 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2501 u110 110),(R Z6843 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z784 u14 14),(R Z4797 u124 124),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1606,(R (R Z5615 u106 106) u124 124),Z1606,Z1606⟩,⟨Z2507,Z6865,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5200,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5802 u114 114) u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2949 121),Z7202,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4364 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z5331,Z1197,Z1197⟩,⟨(R u100 Z2061 100),(R Z6130 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3352,(R Z7527 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z571 u28 28),(R Z4625 u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1389,(R Z5475 u114 114),Z1389,Z1389⟩,⟨Z2261,Z6674,Z2261,Z2261⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4828 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z5636 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6897,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4231 u114 114),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1070,Z5227,Z1070,Z1070⟩,⟨(R u102 Z1905 102),(R Z5828 u115 115),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z450,(R Z4416 u124 124),Z450,Z450⟩,⟨(R u57 Z1244 57),(R Z5378 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z6298 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,(R Z7648 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4651 u114 114),Z599,Z599⟩,⟨Z1447,(R Z5495 u114 114),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z6748,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R (R Z4866 u106 106) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1732,(R Z5761 u106 106),Z1732,Z1732⟩,⟨Z2761,(R Z6961 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4278,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5273 u106 106),Z1108,Z1108⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5857 u114 114) u120 120),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7403 u80 80),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z497,(R Z4458 u120 120),Z497,Z497⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5399,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨Z3443,(R Z7758 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z695 78),(R Z4695 u115 115),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1539 126),(R (R Z5546 u106 106) u115 115),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,(R Z6785 u80 80),Z2431,Z2431⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4885,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1817 u115 115),(R (R (R Z5780 u106 106) u115 115) u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2837,(R Z7077 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),(R Z4330 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z543,(R (R Z4582 u106 106) u124 124),Z543,Z543⟩,⟨(R Z1362 u28 28),Z5435,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2236,(R Z6534 u28 28),Z2236,Z2236⟩,Z3503⟩,⟨⟨(R u7 Z725 7),Z4776,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,(R Z5570 u124 124),Z1581,Z1581⟩,⟨Z2461,Z6814,Z2461,Z2461⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z4806,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5620 u115 115),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5206 u124 124),Z1044,Z1044⟩,⟨(R u100 Z1866 100),(R (R Z5808 u115 115) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2955 121),Z7211,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4384 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z5337 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2074 100),Z6190,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z576,(R Z4630 u115 115),Z576,Z576⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨(R u100 Z2277 100),Z6713,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z871,(R Z4832 u114 114),Z871,Z871⟩,⟨(R u65 Z1689 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6903,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4239,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,(R Z5232 u120 120),Z1075,Z1075⟩,⟨(R u102 Z1951 102),(R Z5833 u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7256 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4433,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1254 57),Z5383,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),(R Z6314 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3417,Z7714,Z3417,Z3417⟩⟩,⟨⟨Z625,Z4659,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5503 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6752,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z4871 u115 115),Z932,Z932⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5765 u106 106) u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2769 u125 125),Z7018,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4286,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R Z5279 u114 114),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3247 127),(R (R Z7413 u28 28) u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z509,(R Z4558 u106 106),Z509,Z509⟩,⟨Z1322,(R (R Z5405 u114 114) u120 120),Z1322,Z1322⟩,⟨Z2213,Z6414,Z2213,Z2213⟩,⟨Z3449,Z7808,Z3449,Z3449⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4704 u115 115) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5552,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u127 Z2437 127),Z6793,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4890 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1848 100),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2865 127),(R Z7178 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5300 u114 114) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R (R Z7450 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z547,Z4594,Z547,Z547⟩,⟨(R Z1366 u28 28),Z5439,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2240,(R Z6554 u28 28),Z2240,Z2240⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R Z4782 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R (R Z5575 u114 114) u124 124),Z1585,Z1585⟩,⟨(R u46 Z2469 46),(R Z6819 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z4816 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1641,Z5625,Z1641,Z1641⟩,⟨(R u57 Z2525 57),Z6889,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4215 u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1053,Z5214,Z1053,Z1053⟩,⟨(R Z1895 u38 38),(R Z5818 u115 115),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4396,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5345,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),Z6210,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z587,Z4635,Z587,Z587⟩,⟨(R u84 Z1425 84),(R Z5485 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2297 46),Z6735,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z4836 u124 124),Z884,Z884⟩,⟨(R u65 Z1698 65),(R (R Z5650 u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z6916,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),(R Z4246 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u102 Z1960 102),(R (R Z5840 u114 114) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7302 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4438,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5390,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2147 46),(R Z6330 u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3425,(R Z7740 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4675 u114 114) u115 115),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1496 u125 125),(R Z5515 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2412,Z6756,Z2412,Z2412⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4876,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1787 u36 36),(R Z5770 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2807 126),(R Z7043 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4302 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5970 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3257 127),(R Z7419 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z519,(R (R Z4568 u106 106) u114 114),Z519,Z519⟩,⟨Z1338,(R Z5413 u124 124),Z1338,Z1338⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨Z3472,Z7827,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R Z4714 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,Z5559,Z1555,Z1555⟩,⟨(R u127 Z2441 127),Z6797,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4022,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1008 84),(R (R Z4896 u115 115) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5792,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7191 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4345 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5317 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨Z3327,(R Z7464 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z553,(R Z4604 u115 115),Z553,Z553⟩,⟨Z1373,(R Z5466 u106 106),Z1373,Z1373⟩,⟨Z2245,Z6602,Z2245,Z2245⟩,Z3525⟩,⟨⟨Z768,(R Z4789 u106 106),Z768,Z768⟩,⟨Z1590,(R Z5581 u120 120),Z1590,Z1590⟩,⟨Z2486,(R Z6840 u28 28),Z2486,Z2486⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4821 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1655 u80 80),(R Z5632 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2570,Z6893,Z2570,Z2570⟩⟩,⟨⟨(R u78 Z287 78),Z4222,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1060,Z5218,Z1060,Z1060⟩,⟨(R u102 Z1899 102),(R (R Z5823 u114 114) u115 115),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3018,Z7234,Z3018,Z3018⟩⟩,⟨⟨Z436,Z4407,Z436,Z436⟩,⟨(R Z1232 u120 120),(R Z5374 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2100 57),Z6230,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3384,Z7614,Z3384,Z3384⟩⟩,⟨⟨(R Z595 u80 80),(R Z4643 u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1432,Z5490,Z1432,Z1432⟩,⟨Z2310,Z6741,Z2310,Z2310⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R Z4862 u106 106) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R (R Z5756 u106 106) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,(R (R Z6936 u28 28) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),Z4262,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5269 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),(R Z5848 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z3203 126),(R Z7358 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4444,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1279 121),(R Z5394 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u58 58),Z6350,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3433,(R Z7750 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z651,(R (R Z4683 u114 114) u120 120),Z651,Z651⟩,⟨(R u126 Z1530 126),(R Z5542 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2427 u63 63),(R Z6764 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3967 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z4880 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R (R Z5775 u106 106) u114 114),Z1791,Z1791⟩,⟨Z2828,(R Z7071 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R Z4308 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5289 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7430 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z529,(R Z4574 u106 106),Z529,Z529⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨Z2228,(R Z6494 u28 28),Z2228,Z2228⟩,Z3491⟩,⟨⟨(R u7 Z719 7),Z4769,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,(R Z5566 u114 114),Z1565,Z1565⟩,⟨Z2449,Z6810,Z2449,Z2449⟩,Z3691⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4032 u115 115),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5193,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1857 100),(R Z5797 u115 115),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2941 57),(R Z7196 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4354,Z387,Z387⟩,⟨Z1182,(R Z5321 u114 114),Z1182,Z1182⟩,⟨(R Z2055 u36 36),(R Z6110 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3337,(R Z7482 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z561,(R Z4614 u124 124),Z561,Z561⟩,⟨Z1379,(R (R Z5470 u106 106) u120 120),Z1379,Z1379⟩,⟨Z2252,Z6630,Z2252,Z2252⟩,Z3534⟩,⟨⟨(R Z780 u14 14),(R Z4793 u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u127 Z1595 127),(R (R Z5611 u106 106) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6844 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4803 u106 106),Z811,Z811⟩,⟨Z1614,Z5617,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6878,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),Z5201,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1862 100),(R Z5803 u114 114),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2951 121),(R Z7205 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4370,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1202,Z5333,Z1202,Z1202⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6174 u80 80),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩,⟨⟨(R Z572 u28 28),(R Z4626 u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1390,(R Z5476 u115 115),Z1390,Z1390⟩,⟨(R Z2264 u36 36),Z6678,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4829,Z859,Z859⟩,⟨(R u1 Z1666 1),(R (R Z5638 u114 114) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6898,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4234 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5228,Z1072,Z1072⟩,⟨Z1908,(R (R Z5829 u115 115) u120 120),Z1908,Z1908⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z454,(R Z4430 u106 106),Z454,Z454⟩,⟨(R u57 Z1248 57),(R (R Z5379 u106 106) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z6302 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,Z7674,Z3412,Z3412⟩⟩,⟨⟨(R Z620 u14 14),(R Z4654 u115 115),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1461,(R (R Z5496 u114 114) u120 120),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6749 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z4868,Z907,Z907⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5762 u106 106) u114 114),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2764,(R Z6972 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),Z4281,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5274 u106 106) u120 120),Z1123,Z1123⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5858 u114 114) u124 124),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u127 Z3242 127),(R Z7404 u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z499,(R Z4462 u124 124),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5400 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6390,Z2204,Z2204⟩,⟨Z3445,(R Z7759 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z4698 u115 115) u120 120),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u126 Z1541 126),(R Z5547 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2433 127),(R Z6786 u80 80),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4886 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1845 100),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2838,(R Z7078 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R Z4332 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5295 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R (R Z7447 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z544,(R (R Z4583 u106 106) u124 124),Z544,Z544⟩,⟨(R Z1363 u28 28),Z5436,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2237,(R Z6538 u28 28),Z2237,Z2237⟩,Z3505⟩,⟨⟨(R u71 Z742 71),Z4777,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R (R Z5572 u114 114) u115 115),Z1582,Z1582⟩,⟨Z2463,Z6815,Z2463,Z2463⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4807 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5621,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6886 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4202,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5208,Z1046,Z1046⟩,⟨Z1871,(R (R Z5809 u115 115) u124 124),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4386,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5342 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z6194 u28 28),Z2083,Z2083⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z4631 u115 115),Z580,Z580⟩,⟨Z1421,(R Z5482 u114 114),Z1421,Z1421⟩,⟨(R u100 Z2286 100),Z6717,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R Z4833 u115 115),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5643 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6904,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4240,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R Z5237 u106 106),Z1076,Z1076⟩,⟨(R u102 Z1954 102),(R (R Z5835 u120 120) u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3060 121),Z7273,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4434,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5384 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2141 46),(R Z6318 u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3420,(R Z7734 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z628 78),(R Z4662 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1475,(R (R Z5506 u120 120) u124 124),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6753,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z4872,Z935,Z935⟩,⟨Z1765,(R (R Z5766 u106 106) u124 124),Z1765,Z1765⟩,⟨(R Z2770 u125 125),(R Z7038 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4290 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5281,Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z5954,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3254 127),(R Z7415 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z514,(R Z4562 u106 106),Z514,Z514⟩,⟨Z1328,(R Z5408 u115 115),Z1328,Z1328⟩,⟨Z2214,Z6418,Z2214,Z2214⟩,⟨Z3469,Z7814,Z3469,Z3469⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4710 u120 120),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5554 u115 115),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2438,Z6794,Z2438,Z2438⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4891 u114 114) u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u100 Z1849 100),Z5789,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u127 Z2866 127),Z7181,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4339,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5301 u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R (R Z7452 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4598 u114 114),Z548,Z548⟩,⟨Z1369,(R Z5440 u120 120),Z1369,Z1369⟩,⟨Z2241,(R Z6558 u28 28),Z2241,Z2241⟩,Z3521⟩,⟨⟨(R u71 Z749 71),Z4784,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1586 127),(R Z5577 u115 115),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2472,Z6825,Z2472,Z2472⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4817,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,(R Z5626 u114 114),Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4216 u106 106),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1054,Z5215,Z1054,Z1054⟩,⟨(R Z1896 u38 38),Z5819,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4398 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5346 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,(R Z7593 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z588,(R Z4638 u120 120),Z588,Z588⟩,⟨Z1426,(R Z5486 u124 124),Z1426,Z1426⟩,⟨(R u46 Z2300 46),Z6737,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R Z4859 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5753 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6917 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4248 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5243,Z1088,Z1088⟩,⟨(R u102 Z1962 102),(R (R Z5841 u114 114) u124 124),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7304 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4439,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1274 121),(R Z5391 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2149 46),(R Z6334 u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3427,(R Z7744 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z635 78),(R Z4678 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1497 u125 125),(R Z5516 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2423,Z6757,Z2423,Z2423⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z4877 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1788 u36 36),(R (R Z5771 u106 106) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7046,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4303 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5286 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7420 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z522,(R (R Z4570 u106 106) u115 115),Z522,Z522⟩,⟨Z1339,(R (R Z5415 u120 120) u124 124),Z1339,Z1339⟩,⟨Z2224,Z6438,Z2224,Z2224⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z4716 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R Z5560 u114 114),Z1556,Z1556⟩,⟨(R u127 Z2443 127),Z6802,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4026 u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4898 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u100 Z1853 100),(R Z5793 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7192 u28 28) u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4346 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5318,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6058,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3331,(R Z7469 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z555,Z4606,Z555,Z555⟩,⟨Z1375,(R (R Z5467 u106 106) u114 114),Z1375,Z1375⟩,⟨Z2246,Z6606,Z2246,Z2246⟩,Z3528⟩,⟨⟨Z775,Z4790,Z775,Z775⟩,⟨Z1591,(R Z5608 u106 106),Z1591,Z1591⟩,⟨Z2488,(R Z6841 u28 28),Z2488,Z2488⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4822,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1656 u80 80),(R Z5633 u115 115),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4223,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1062,(R Z5219 u120 120),Z1062,Z1062⟩,⟨(R u102 Z1900 102),(R Z5824 u114 114),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4410 u120 120),Z440,Z440⟩,⟨Z1235,(R Z5375 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6242,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,Z7627,Z3385,Z3385⟩⟩,⟨⟨Z596,(R Z4644 u124 124),Z596,Z596⟩,⟨(R u84 Z1434 84),(R Z5491 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2321 u61 61),Z6744,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R (R Z4863 u106 106) u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,(R Z5757 u106 106),Z1706,Z1706⟩,⟨Z2749,(R Z6939 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z320 71),(R Z4273 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5270 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5850 u120 120) u124 124),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z3204 126),Z7379,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4446 u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R Z5395 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z3437,(R Z7751 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4686 u114 114) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1533 126),(R Z5543 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,(R Z6780 u80 80),Z2428,Z2428⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,⟨(R Z969 u115 115),(R Z4881 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u100 Z1792 100),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2829,(R (R Z7072 u28 28) u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),Z4314,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5290 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5990 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7439 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z538,(R Z4575 u106 106),Z538,Z538⟩,⟨Z1353,(R Z5428 u120 120),Z1353,Z1353⟩,⟨Z2232,Z6502,Z2232,Z2232⟩,Z3498⟩,⟨⟨(R u7 Z720 7),Z4770,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),(R Z5567 u115 115),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2454,Z6811,Z2454,Z2454⟩,Z3692⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4034,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1013 84),Z5194,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5798,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2946 57),(R Z7197 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4357 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,Z5323,Z1184,Z1184⟩,⟨(R (R Z2056 u36 36) u38 38),Z6114,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z564,Z4621,Z564,Z564⟩,⟨Z1384,(R (R Z5471 u106 106) u124 124),Z1384,Z1384⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,Z3545⟩,⟨⟨(R Z781 u14 14),(R Z4794 u115 115),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u127 Z1597 127),(R (R Z5612 u106 106) u115 115),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6845 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31116 ok31116)

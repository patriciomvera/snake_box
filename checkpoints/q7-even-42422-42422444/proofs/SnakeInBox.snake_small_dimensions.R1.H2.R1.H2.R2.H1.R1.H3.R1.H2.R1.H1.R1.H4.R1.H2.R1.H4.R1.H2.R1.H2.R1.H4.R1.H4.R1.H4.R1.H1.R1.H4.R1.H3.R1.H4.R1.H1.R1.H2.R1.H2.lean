import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s38225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 8486367063997741006900) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 1103478676869480486) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 882787994900561942) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1122437) (lf 94567060602924) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 100063612108854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 8781316786604770230280) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 1071984262045827104) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 125351037157387) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333661712) (lf 126450682986568) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531270608053633044) (lf 8560226073697495678984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 8781560013969997512772) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 85769423847452) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107371) (lf 1103463281693196296) (lf 12685107371) (lf 12685107371)) (node (lf 15772442787) (lf 936825693676175372) (lf 15772442787) (lf 15772442787)) (lf 3391797))) (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1035926877187522612) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 1103496269726875696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 891797393312579610) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000833945388945089052676) (lf 100063074762763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 102262635135034) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8117504253868195217548) (lf 7674539163777948139528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007221) (lf 891803990382542886) (lf 2007221) (lf 2007221))) (node (node (lf 5570224147) (lf 125351842578443) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 8053981256) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 8191020978444014092300) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 18143888236565) (lf 810742498980167724) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1103466580496564236) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229124) (lf 693635710233821204) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 837769594302578742) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077006856) (lf 1103512763743715396) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1067481769849749676) (lf 747687700647411744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253969) (lf 105562445316160) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 105561169920064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 7674584199774221926408) (lf 14027448519) (lf 14027448519)) (node (lf 2007261) (lf 882798990016839722) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 9060679792) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 1035953265466703956) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909938767) (lf 7305604284502109274124) (lf 52232909938767) (lf 52232909938767)) (lf 3178785)) (node (node (lf 990895282651873420) (lf 94566053740588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953509409) (lf 1103489670777962516) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214782563847118798886) (lf 765693304271880212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 112159246352395) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 918834387595395126) (lf 11879620745) (lf 11879620745)) (node (lf 129206509461699) (lf 630578718380752904) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040911055) (lf 111055640920096) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 1026932871938015243) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 105561170034752) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 909801896486043656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195139) (lf 909835981346619448) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 837755297430192156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577388711) (lf 8053981270) (lf 16577388711) (lf 16577388711)) (node (lf 1859683) (lf 8560027917512914272268) (lf 1859683) (lf 1859683)) (lf 3195179)) (node (node (lf 10625612834976808796176) (lf 819754093999734836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 134701180551200) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 6125012669280108625942) (lf 135805726941351) (lf 135805726941351)) (lf 3473749)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 98961818452020) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1103496269055787046) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 999881586957025302) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 221195) (lf 94566053412875) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 864793391090106426) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 6124994647185017716744) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 8560054952304818077732) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 9060679766) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 8053768264) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 5534689831825006821388) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 8560226107782356140102) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 85769960734748) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824091) (lf 1103473177297993736) (lf 12550824091) (lf 12550824091)) (node (lf 55531981545509) (lf 7674728317161321299980) (lf 55531981545509) (lf 55531981545509)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 8634058110177997701172) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 134703328297016) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 6272640667264605274138) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293082253) (lf 100064887242806) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 981886981401952314) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 765686706262507528) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 125353654681700) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 981896876469731404) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867210) (lf 675616912067182604) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 1279039888305635348) (lf 837764096207568940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953542815) (lf 1103478675124649996) (lf 12953542815) (lf 12953542815)) (node (lf 9003074085041038983332) (lf 8191048004439824875540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 864791189785149494) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 1103512763877933126) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 765703198936973344) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385031) (lf 105562445381696) (lf 385031) (lf 385031)) (node (lf 8707709976289488437388) (lf 8486421113790339317824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 7231871349203642138632) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 8560199070791429079082) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 774704905331245084) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574676) (lf 126451891093588) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967070927) (lf 738667307118886924) (lf 14967070927) (lf 14967070927)) (lf 3293473)) (node (node (lf 2214846491) (lf 981879284283686956) (lf 2214846491) (lf 2214846491)) (node (lf 12953559217) (lf 134700240994326) (lf 12953559217) (lf 12953559217)) (node (lf 128108608643271) (lf 1044916484390191124) (lf 128108608643271) (lf 128108608643271)) (lf 3457357))) (node (node (node (lf 319495) (lf 85769960259591) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 100063611879478) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634004080183119200394) (lf 8559919828922833928200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 130849266139168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695903) (lf 112159515148364) (lf 1695903) (lf 1695903)) (node (lf 1433767) (lf 981890279936835648) (lf 1433767) (lf 1433767)) (node (lf 114912791199888) (lf 1071931485487300616) (lf 114912791199888) (lf 114912791199888)) (node (lf 3318163) (lf 1071965570347876408) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 864776896133988380) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 1053962167626055770) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181492323) (lf 8560036924712169029644) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 1297071879269629968) (lf 819754095744565300) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 8338874188302428700867) (lf 134703328296992) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7453178242589612261398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 918833285667848244) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 134701583368234) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249700) (lf 7674737329858134196246) (lf 15638249700) (lf 15638249700))) (node (node (lf 1269899) (lf 98965107114036) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 1026922976333332538) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871693) (lf 7674521149379438624776) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 936838887815708708) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248239752) (lf 119855828041818) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446912544912) (lf 1035953265466703944) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 6124985642184786214924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 8560289160376162697290) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 1026906484464451612) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 1103489669972656136) (lf 12685107381) (lf 12685107381)) (node (lf 1603336999258325028) (lf 7674755338759085572108) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178809))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1026919678603984948) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 134705073340472) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 8560054946807259938842) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112710479093893) (lf 102262098051083) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1035930176930496570) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 909801896485847048) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 8560172046994641551398) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 126451891093515) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1035940072535146572) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 8559964867118130970636) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)) (node (node (lf 86322065875085) (lf 864785693971841068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581215) (lf 1103496267310956556) (lf 1581215) (lf 1581215)) (node (lf 57731273252903) (lf 891794094777696276) (lf 57731273252903) (lf 57731273252903)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8633941017687197483062) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1103512764549021776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1044926379994693664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 128649974579211) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 981890277923520576) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8560036922513145774088) (lf 16040845519) (lf 16040845519)) (node (lf 2023647) (lf 891809487940681776) (lf 2023647) (lf 2023647))) (node (node (lf 12147990677) (lf 8486313007608072929308) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 119854284357718) (lf 1499191) (lf 1499191)) (node (lf 1826975) (lf 882782497342226444) (lf 1826975) (lf 1826975)) (lf 3309861)) (node (node (lf 6375596059) (lf 1026915281094344748) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1103496267982045206) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 8560172037099036901396) (lf 131407277777063) (lf 131407277777063)) (lf 3211601))) (node (node (node (lf 1368199) (lf 94562832187403) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 981884781841825846) (lf 127555161342088) (lf 127555161342088)) (node (lf 1679437) (lf 666607513789169672) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1044942872669356064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 128649974677515) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 1035933475465379904) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 8560172030501967134728) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 999913472794427448) (lf 3514795) (lf 3514795))) (node (node (lf 1237129) (lf 85767544700956) (lf 1237129) (lf 1237129)) (node (lf 1405189058732695606) (lf 1053967664647323748) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779)) (lf 3522861)) (node (node (lf 2885984291) (lf 837768494254080052) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1103473179177041956) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 891795194289324054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 98963563380788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 1103509463463952426) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 738675003700281370) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217707533) (lf 98965107179572) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 102262635036730) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 6051225685288554807304) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 8560226089090658467876) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 119855828107354) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 126451354222664) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522835)) (node (node (lf 8043618172539944263818) (lf 1053928082228723740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1103503963624030216) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132933) (lf 8781695091172493295628) (lf 130307766132933) (lf 130307766132933)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1053941276368257076) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1103492972534120516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 999883785980280858) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 102263910498362) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 105558754000960) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (node (lf 8121147449) (lf 8560226090190170095654) (lf 8121147449) (lf 8121147449))) (node (node (lf 1220629) (lf 128652189499498) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 7516897364) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1810637) (lf 6125012663782550487052) (lf 1810637) (lf 1810637)) (lf 3440925)) (node (node (lf 121506572181645) (lf 918828887621337132) (lf 121506572181645) (lf 121506572181645)) (node (lf 1499311) (lf 134700106776596) (lf 1499311) (lf 1499311)) (node (lf 65428391780423) (lf 8191093040436098662420) (lf 65428391780423) (lf 65428391780423)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 1035927976699035702) (lf 15637733541) (lf 15637733541)) (node (lf 120410282221763) (lf 5534653800828964536328) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 891809487940616224) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 9060679752) (lf 1695889) (lf 1695889)) (node (lf 11142328842871013457958) (lf 105561170018368) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843418185) (lf 8560054936911655288840) (lf 62127843418185) (lf 62127843418185)) (node (lf 991297) (lf 891820483057057848) (lf 991297) (lf 991297))) (node (node (lf 1237015) (lf 819740899860201500) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 126451354222678) (lf 12282388647) (lf 12282388647)) (node (lf 14967087313) (lf 1044912086343483404) (lf 14967087313) (lf 14967087313)) (lf 3260711)) (node (node (lf 14966579355) (lf 1053936878858616876) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 134700509626394) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 8191291198819703324692) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 981879282806915083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 1035927977370370102) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 936859778536783904) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731785) (lf 9060679764) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 981896874993221704) (lf 62125695672337) (lf 62125695672337)) (node (lf 119860928987282) (lf 8560181037701221892104) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 918820093407363100) (lf 32437673631771) (lf 32437673631771)) (node (lf 172627285393450) (lf 1053968764695822438) (lf 172627285393450) (lf 172627285393450)) (node (lf 15772475619) (lf 7674638245168773726220) (lf 15772475619) (lf 15772475619)) (lf 3244337)) (node (node (lf 12013838499) (lf 864790090139303988) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1103490771363348516) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 7305649325995941199894) (lf 57731273498697) (lf 57731273498697)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 8633941016587685855284) (lf 12013887651) (lf 12013887651)) (node (lf 125357547602052) (lf 134701314932774) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227529) (lf 891795194289520662) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187977) (lf 94565516541963) (lf 1187977) (lf 1187977)) (node (lf 90068884532267569981440010) (lf 864793387868880954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 5682272789415183171592) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 747687701855387684) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 126452897726550) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 7516880968) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 8781587002582412951560) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 85769960718364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107355) (lf 1103464381204840456) (lf 12685107355) (lf 12685107355)) (node (lf 8634112179769926238370) (lf 999876089398886412) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565))) (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1053941275965440052) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 1103503966308384816) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411962059) (lf 936833390257373210) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 100064887177270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 102262098280506) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132620) (lf 8559982879317617229832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 909818389160460326) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 125353654616164) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 112157702914124) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 8559955859918876213260) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 134699569905676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 7231817312605183361044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 864791188845625398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103496271203270726) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 90163711868960) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 105561169854471) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 918839882737614912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 8560027915313891016712) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 891806189405798442) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 8053981195) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 125351842578516) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312102422495262) (lf 7453178237092054122508) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3211553)) (node (node (lf 8117414155484147122316) (lf 1026915279752052780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543153) (lf 1103490770289606676) (lf 4362543153) (lf 4362543153)) (node (lf 108203214755541699262988326) (lf 7674611227969055965204) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375437))) (node (node (node (lf 1105927) (lf 85770967580700) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 100061330178102) (lf 15637815461) (lf 15637815461)) (node (lf 129207314800843) (lf 7231754255613330292744) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 114354578456608) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 112157702848523) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8412697187890150195264) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 936823494652919816) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3227907) (lf 936857579513495608) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965446) (lf 837755300114546716) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16577388695) (lf 1026940569861783642) (lf 16577388695) (lf 16577388695)) (node (lf 6913040483) (lf 6272640659568023879692) (lf 6913040483) (lf 6913040483)) (lf 3260715)) (node (node (lf 1297054836638056464) (lf 8043600170231632674868) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235342531) (lf 134701314785312) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 6272586621870053474326) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 29140078338083) (lf 1035926877187407924) (lf 29140078338083) (lf 29140078338083)) (node (lf 47833655337027) (lf 1103503965637296166) (lf 47833655337027) (lf 47833655337027)) (node (lf 13282196222757368004680) (lf 1044917583901818902) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 352267) (lf 94567329103916) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 102260219117626) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 6272568599774962565128) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 8560081973902582349860) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 9329115222) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1026940568519524424) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 8560289158177139441734) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 981870488190664732) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550758555) (lf 1103475376321282056) (lf 12550758555) (lf 12550758555)) (node (lf 57731139018789) (lf 8560172032700990390284) (lf 57731139018789) (lf 57731139018789)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 981883682330198068) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 134703462531128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071986469458690250) (lf 747682204297248794) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112710479126669) (lf 1026922976333217803) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511147) (lf 1026922977138868282) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 74770549047304) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1071947978161717286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 126451354222603) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 981896877006602316) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867162) (lf 6051207673089068548108) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395)) (node (node (lf 1279039888305635340) (lf 837764096744439852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581243) (lf 134699570102284) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 738671705165398036) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 8043645207327418089526) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 1103496271471706186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 91263223513120) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 112155286896651) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 918839884616663104) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (node (lf 134156258083004) (lf 8560226092389193351210) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12147925139) (lf 774704905868115996) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 128650377510996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827035) (lf 747674506507845644) (lf 1827035) (lf 1827035)) (lf 3326241)) (node (node (lf 2214846487) (lf 981879284820557868) (lf 2214846487) (lf 2214846487)) (node (lf 12953551024) (lf 1103472078725873686) (lf 12953551024) (lf 12953551024)) (node (lf 128108608643239) (lf 7305793440084505690132) (lf 128108608643239) (lf 128108608643239)) (lf 3490125))) (node (node (node (lf 581639) (lf 85770967646236) (lf 581639) (lf 581639)) (node (lf 127555161342116) (lf 1035927976699150390) (lf 127555161342116) (lf 127555161342116)) (node (lf 8634058124478226456714) (lf 8781280757807751200776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913457) (lf 891820483057057824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695919) (lf 9060401236) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1026926275673751616) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 936859778536783928) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 8412580074508629049372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023607) (lf 119854821408858) (lf 66524816023607) (lf 66524816023607)) (node (lf 6913024067) (lf 765688906225369100) (lf 6913024067) (lf 6913024067)) (lf 3440941)) (node (node (lf 1297071879269613584) (lf 819754096281436212) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1613893) (lf 134703462531104) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 8781343815899115896854) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 918833287546896436) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 1103489672254357546) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 8560181045397803286550) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 98963563118603) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1035930175722291258) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 8559964864919107715080) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 1044925280483213348) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 119854284357643) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1053967664244621384) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 6272559594774731063308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 8781695136252470034526) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 1026906485001322524) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1103490769484300296) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727093284) (lf 8560199054298754662412) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227961))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1026919679140855860) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 134705744511032) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071985919098699946) (lf 8781415875692177211418) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552835717) (lf 102263910432826) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 1053944574903140410) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 936823494652723208) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 7674737338654227218470) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 126453166309478) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 1053954470507790412) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810651) (lf 8781325796003048243212) (lf 1810651) (lf 1810651)) (lf 3326235)) (node (node (lf 103914386186389) (lf 864785694508711980) (lf 103914386186389) (lf 103914386186389)) (node (lf 1532087) (lf 1103503963892465676) (lf 1532087) (lf 1532087)) (node (lf 61029808365639) (lf 936830091722489876) (lf 61029808365639) (lf 61029808365639)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 864791191529979958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1103509466953613406) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143398363182) (lf 1071947978161569824) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187975) (lf 9060614216) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1026926274868314176) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 765686707202113544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958111) (lf 999895880608186416) (lf 1958111) (lf 1958111))) (node (node (lf 12147925125) (lf 810733702350274588) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 119854821228630) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070927) (lf 891789696731185164) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 6375596055) (lf 1035922479812231212) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1103509462121775126) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 8560181044298291658772) (lf 135805324288199) (lf 135805324288199)) (lf 3244369))) (node (node (node (lf 1630343) (lf 94563637493771) (lf 1630343) (lf 1630343)) (node (lf 127555161325704) (lf 981884782378696758) (lf 127555161325704) (lf 127555161325704)) (node (lf 44535388921925) (lf 6124985639985762959368) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 936857579513495584) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731789) (lf 9060614228) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 1053947873438023744) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 8781532959386884407304) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 1044949469739221048) (lf 3383707) (lf 3383707))) (node (node (lf 1220745) (lf 1035913683047874588) (lf 1220745) (lf 1220745)) (node (lf 1405189058732695604) (lf 1053967665184194660) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15772459235) (lf 7674611223571009454092) (lf 15772459235) (lf 15772459235)) (lf 3408175)) (node (node (lf 2886000675) (lf 837768494790950964) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1103478676735262756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 936831191234117654) (lf 1908841) (lf 1908841)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 98964100251700) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217821735768159698950) (lf 134701986021424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 747682203089240090) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 42334217674757) (lf 98964099989515) (lf 42334217674757) (lf 42334217674757)) (node (lf 26941055131661) (lf 918836586081779770) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 6125012661583527231496) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 765703199876530214) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 119854821228555) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 126451891093576) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 1053928082765594652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 1103509461182251016) (lf 12953559197) (lf 12953559197)) (node (lf 130307766132901) (lf 7674521155976508391444) (lf 130307766132901) (lf 130307766132901)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 1053941276905127988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 1103496271069052996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 1044919782925074458) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1026926274868150283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 105558888218688) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (node (lf 8121032761) (lf 8560289140584953397286) (lf 8121032761) (lf 8121032761))) (node (node (lf 46731190509587) (lf 128651921129578) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387139475112869908) (lf 8053768276) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1810589) (lf 6272586616372495335436) (lf 1810589) (lf 1810589)) (lf 3473693)) (node (node (lf 846763051944411276) (lf 918828889500385324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1499295) (lf 1103475377126588436) (lf 1499295) (lf 1499295)) (node (lf 61029808136231) (lf 747678905762365460) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 100063074910262) (lf 11879637129) (lf 11879637129)) (node (lf 129206375243971) (lf 5682227753418909384712) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 1044931877552914464) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 8053653515) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 981890277923536960) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 792708304966385672) (lf 62127843385361) (lf 62127843385361)) (node (lf 925761) (lf 936856480001851448) (lf 925761) (lf 925761))) (node (node (lf 47832446984211) (lf 8486322014807327686684) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388631) (lf 126451891093590) (lf 12282388631) (lf 12282388631)) (node (lf 1827025) (lf 1071933684510359564) (lf 1827025) (lf 1827025)) (lf 3309863)) (node (node (lf 1302679) (lf 94566053969964) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 1103489671180615706) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 8560226080294565445652) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58826892337187) (lf 1035927977907241014) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495239061920104516) (lf 7674512142180183867400) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13577312605488242360368) (lf 1071967769371164704) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473609) (lf 8053751819) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 112157702848584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 8781541966586139164680) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 8560181070686570725444) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 918820093944234012) (lf 32437539397651) (lf 32437539397651)) (node (lf 172627285393434) (lf 126451891175526) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504007363) (lf 8560081960708442816524) (lf 15504007363) (lf 15504007363)) (lf 3260721)) (node (node (lf 15235063971) (lf 864790090273521716) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1103496268921569316) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 7674584207470803320854) (lf 66528037642343) (lf 66528037642343)) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 864790092018352180) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878448541828) (lf 1103489671985922086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 909809593067438102) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 94567329038380) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 864793388674187322) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301387) (lf 675614713043927048) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 7305658340891777351716) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 128649974693899) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 8053751880) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681532436) (lf 8560289124092278980616) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244301) (lf 8560289157077627813956) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 981870486714236956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 134699301470216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1044912086343680012) (lf 1876069) (lf 1876069)) (lf 3473717))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 98963563397172) (lf 12148121765) (lf 12148121765)) (node (lf 126457663250566) (lf 1103509463866605616) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411962027) (lf 1071941381091754010) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017453136398098442) (lf 100064618807350) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351104630041640972) (lf 102262635151418) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 738665108095631368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 936839987327336486) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 125353386246244) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 112158239785036) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 8781316788803793485836) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 15944730714125) (lf 819749697698054188) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542839) (lf 1103473177566429196) (lf 12953542839) (lf 12953542839)) (node (lf 9003056068993060733092) (lf 7305604288900155785236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 7527136373262611120182) (lf 11745419427) (lf 11745419427)) (node (lf 50033081294923) (lf 1103503967784779846) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 891802890870751264) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 105562176946240) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 918839882871832640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 6272640657369000624136) (lf 16040730831) (lf 16040730831)) (node (lf 1941725) (lf 936842186350592042) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 9329115248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 125352379449428) (lf 103915996881045) (lf 103915996881045)) (node (lf 1576312102422429726) (lf 8559982881516640485388) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244321)) (node (node (lf 990895282651824268) (lf 94565516886060) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362543137) (lf 1103496267847827476) (lf 4362543137) (lf 4362543137)) (node (lf 108203214782563847118569510) (lf 882786895388934164) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391821))) (node (node (node (lf 73735) (lf 85769423388683) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 1035927976699134006) (lf 15637717129) (lf 15637717129)) (node (lf 129207314768067) (lf 7453115184498247565320) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 122052099375136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 112159515082828) (lf 1695879) (lf 1695879)) (node (lf 1433771) (lf 8634058116775067467840) (lf 1433771) (lf 1433771)) (node (lf 14027448525) (lf 999873890375630856) (lf 14027448525) (lf 14027448525)) (node (lf 3252619) (lf 999907975236206648) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 837755300651417628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986125593821334) (lf 1035947769116541018) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181475939) (lf 747674507715854348) (lf 7181475939) (lf 7181475939)) (lf 3309867)) (node (node (lf 1297071879269629980) (lf 8412535051706494795828) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14161633475) (lf 134701583253536) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 693636809745448982) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 98963563282484) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 1103509463195516966) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044872) (lf 1071939182068695062) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 614411) (lf 98965106901044) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 102260353335354) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 675614714654539784) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 882795691481956388) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 1026940568519524363) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 119854284357704) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 666609712812425228) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 8781650087062056714310) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 981870488727535644) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1103478674856214536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1603338648727339076) (lf 7674737324360576057356) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 981883682867068980) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 134703730999352) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 6494019610548032061466) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552868493) (lf 1053944576715079738) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1026922977675739194) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 882780298318970888) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 126453166243942) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1026932873280389196) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253801626) (lf 6124994649384040972300) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 1279038238836817932) (lf 864785692092792876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581239) (lf 1103489670241091596) (lf 1581239) (lf 1581239)) (node (lf 61029942616135) (lf 81367618813972) (lf 61029942616135) (lf 61029942616135)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 8412580088802280210486) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 1103509465611436106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666995278) (lf 891803990382395424) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 647215) (lf 125351037042699) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 918839885153534016) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7674593206973476683784) (lf 14966972615) (lf 14966972615)) (node (lf 16577847519) (lf 8560289142783976652842) (lf 16577847519) (lf 16577847519))) (node (node (lf 99516339626131) (lf 6715425576528734748700) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 128650914381908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070879) (lf 765688905285763084) (lf 14967070879) (lf 14967070879)) (lf 3195173)) (node (node (lf 6375612447) (lf 8486529189186280128556) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 134700241190934) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 7674728321559367811092) (lf 135805726957799) (lf 135805726957799)) (lf 3539277))) (node (node (node (lf 1122439) (lf 85769960259595) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 100063075024950) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8634058123378647646346) (lf 5534689829625983565832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211025) (lf 936856480001851424) (lf 7584211025) (lf 7584211025))) (node (node (lf 7600842271574581133446) (lf 125351037141003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1958063) (lf 1026926276210622528) (lf 1958063) (lf 1958063)) (node (lf 5839167571) (lf 7453367386077380771848) (lf 5839167571) (lf 5839167571)) (node (lf 3416479) (lf 1044946171204288568) (lf 3416479) (lf 3416479))) (node (node (lf 10134659209) (lf 864776897878818844) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023605) (lf 1035953266137808996) (lf 66524816023605) (lf 66524816023605)) (node (lf 6913024035) (lf 7231889365801174908940) (lf 6913024035) (lf 6913024035)) (lf 3457325)) (node (node (lf 1335331) (lf 7084387492795500675124) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 134704133701664) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 738672804677025814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 918833288083767348) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 1103490771766001706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 8560226081394077073430) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 98965375549492) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 1053944574500208698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 8781325793804024987656) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8560172045895129923620) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 119856096477274) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 125351842578504) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 1035913683719208988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 1103492968507588616) (lf 12685107357) (lf 12685107357)) (node (lf 128108474425541) (lf 8781559983183671934988) (lf 128108474425541) (lf 128108474425541)) (lf 3277113))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035926877858742324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 134706147213368) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726117) (lf 891797393312776218) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 102263642062906) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 1053944575440011322) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1044909887320227848) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 8191246172719034187814) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 128651921064042) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 1053954471044661324) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 693631310576697356) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 103914386186381) (lf 94565516771372) (lf 103914386186381) (lf 103914386186381)) (node (lf 1532079) (lf 1103509461450686476) (lf 1532079) (lf 1532079)) (node (lf 61029808365607) (lf 999880487445200916) (lf 61029808365607) (lf 61029808365607)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 864791192066850870) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1103512766159634536) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 891806189405683744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 7516782603) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1053947873035190336) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 7305676339897124077576) (lf 1712209) (lf 1712209)) (node (lf 16510730462) (lf 7305793455477668479024) (lf 16510730462) (lf 16510730462))) (node (node (lf 99516339626117) (lf 810733702887145500) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512781245968695334) (lf 125351842578518) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14967070879) (lf 936825693675978764) (lf 14967070879) (lf 14967070879)) (lf 3211559)) (node (node (lf 10671579287) (lf 1035922480349102124) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 134700509429786) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288167) (lf 7674755343157132083220) (lf 135805324288167) (lf 135805324288167)) (lf 3260753))) (node (node (node (lf 1122313) (lf 94567328809004) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1026920778115612726) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 666607515399782408) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161841) (lf 1044943972181000224) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473613) (lf 7516880907) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1053947873974894656) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 7453376393276635529224) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 1071971067906097208) (lf 3178761) (lf 3178761))) (node (node (lf 10067542152) (lf 85769423749148) (lf 10067542152) (lf 10067542152)) (node (lf 1531963) (lf 125352379547748) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 8560054939110678544396) (lf 15369789635) (lf 15369789635)) (lf 3178801)) (node (node (lf 11208532131) (lf 864790089333997620) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 134701180715044) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1044917583901622294) (lf 62129454243941) (lf 62129454243941)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 981883680853770292) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 1103489672657010736) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630361895557480490) (lf 84666153697306) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 98965375615028) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 918836586618650682) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 6272586614173472079880) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 792724797640802342) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 119856096542810) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 128650377510984) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224209946) (lf 7453151215494289850380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925)) (node (node (lf 8043618172539877081226) (lf 85769960947740) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058221) (lf 1103512759717183496) (lf 12685058221) (lf 12685058221)) (node (lf 128108474179749) (lf 6051225691885624573972) (lf 128108474179749) (lf 128108474179749)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 98964100481076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532530700077023300) (lf 1103503967650562116) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676909) (lf 8560172040397571784730) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 105562176880704) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1035933474257174592) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 738665109437841416) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484920) (lf 8781650069469870669862) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 46732801122323) (lf 128650914381835) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 119854284357716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 693631312187310092) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 918828890037256236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864793395251757214) (lf 1103478675661520916) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 65427854647335) (lf 7305658332095684329492) (lf 65427854647335) (lf 65427854647335)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 100063611781174) (lf 15637815463) (lf 15637815463)) (node (lf 129207314784459) (lf 630578716770140168) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 107756703383584) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 9329115208) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035933474257289280) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 882780298319167496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 999906875724562488) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 819740901605031964) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 128650377510998) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810641) (lf 6125057699778824273932) (lf 1810641) (lf 1810641)) (lf 3326247)) (node (node (lf 14966579351) (lf 7527091336166825705524) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1103490770692259866) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 8560289130689348747284) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 1188989884648439812) (lf 1026915282369413164) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 58827831877675) (lf 1053942375879884854) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 8191020976244990836744) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 1044949469739221024) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 9329115220) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 112158239719496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 186922681647172) (lf 7674755336560062316552) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293449) (lf 7674755369545411149892) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 85767679016988) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627285327898) (lf 128650914431082) (lf 172627285327898) (lf 172627285327898)) (node (lf 15504007331) (lf 882782497342423052) (lf 15504007331) (lf 15504007331)) (lf 3309873)) (node (node (lf 11476983971) (lf 8043645206227906461748) (lf 11476983971) (lf 11476983971)) (node (lf 125358017388738) (lf 1103503965503078436) (lf 125358017388738) (lf 125358017388738)) (node (lf 62129454243913) (lf 747680005273993238) (lf 62129454243913) (lf 62129454243913)) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 864790092555223092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358017388676) (lf 1103490771497566246) (lf 125358017388676) (lf 125358017388676)) (node (lf 66528037642313) (lf 936831191234314262) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106507) (lf 94567060668460) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 864793390553235514) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 6051207670890045292552) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 7674593222366639472676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 9060614230) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 7516897352) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 8781695088973470040072) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 8781695121958818873412) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 85769423863836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 1103472077786349576) (lf 12550824107) (lf 12550824107)) (node (lf 57731139264581) (lf 1071933684510556172) (lf 57731139264581) (lf 57731139264581)) (lf 3506485))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 98964100268084) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1103512762401538096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 6125057707475405668378) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95117487743109) (lf 100063611633675) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510409228) (lf 981886980865081402) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 747672307484590088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147479) (lf 999890383050047526) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 125352379449355) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 112158239801420) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 5682272791614206427148) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 18143888187405) (lf 819749698234925100) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542831) (lf 1103475376589717516) (lf 12953542831) (lf 12953542831)) (node (lf 9003074083391570215076) (lf 7674539170375017906196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 864791189650931766) (lf 12282290339) (lf 12282290339)) (node (lf 50032947060803) (lf 1103509465343000646) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 936838887815544864) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253963) (lf 105561169854475) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 8412634137495366893632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 747672308692598792) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 8560172049193664806954) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 8486276978811053899804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675319574692) (lf 126451354222676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1576312102153994270) (lf 8781343810401557757964) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3277089)) (node (node (lf 1302559) (lf 94566053756972) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 1103509461987557396) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777123) (lf 891794094777892884) (lf 131407277777123) (lf 131407277777123)) (lf 3440973))) (node (node (node (lf 188423) (lf 85771236016156) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 100063075008566) (lf 15637815433) (lf 15637815433)) (node (lf 8043708269824413548682) (lf 7674476113383164837896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 127550328602656) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433759) (lf 112158239719435) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 981890279399964736) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 1044909887320424456) (lf 14027432081) (lf 14027432081)) (node (lf 3260675) (lf 1044943972181000248) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 864776895194464284) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 1053962167089184858) (lf 35737953558581) (lf 35737953558581)) (node (lf 6778806307) (lf 7453232280287582666764) (lf 6778806307) (lf 6778806307)) (lf 3375405)) (node (node (lf 10625612834976808796176) (lf 8486322028001467220020) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 16442130464) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 7305604289999667413014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 98964100153396) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151028807) (lf 1103512761730449446) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 8560172038198548529174) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 98965375336500) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 981886979388538938) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849485) (lf 7305586267904576503816) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 891802890870915108) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 119854821228616) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672326) (lf 6051198665889813790732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 8781695123058330501190) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 134699301666824) (lf 12953559227) (lf 12953559227)) (node (lf 1603338648727339044) (lf 8560181039900245147660) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506487))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 8486529193584326639668) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 134704133701688) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 765696602806763546) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293049477) (lf 102263641997370) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 1035930176393625658) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 891787497707929608) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7674728331454972461094) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 126452897874022) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1035940071998275660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990912328639266970) (lf 7305586270103599759372) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 1279039888305586188) (lf 8633941012189639344172) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581231) (lf 1103490769752735756) (lf 1581231) (lf 1581231)) (node (lf 61029942616103) (lf 882786895388737556) (lf 61029942616103) (lf 61029942616103)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 8486367065097252634678) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 1103509466014089296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143666995246) (lf 936839987327189024) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 81605370723245044590002182) (lf 125353654517832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 105558888316992) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8191102041038283653128) (lf 16040714439) (lf 16040714439)) (node (lf 2023663) (lf 882802288551723056) (lf 2023663) (lf 2023663))) (node (node (lf 10537312389) (lf 810733700605444124) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675319459988) (lf 8053981268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827023) (lf 76969572302860) (lf 1827023) (lf 1827023)) (lf 3260709)) (node (node (lf 2080595991) (lf 1026915280557473836) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1103490770423824406) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8191237155624174780436) (lf 131407277777095) (lf 131407277777095)) (lf 3178833))) (node (node (node (lf 1237127) (lf 85771236081692) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 100063611895862) (lf 127554490237064) (lf 127554490237064)) (node (lf 8634058124478159274122) (lf 5682263782215928414216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210993) (lf 999906875724562464) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187857) (lf 126452897726548) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1035933474928508992) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7674728314962298044424) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 1071967769371164728) (lf 3482023) (lf 3482023))) (node (node (lf 1237141) (lf 864776898415689756) (lf 1237141) (lf 1237141)) (node (lf 1405158271937331252) (lf 1035953266674679908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 7181459491) (lf 7305676342096147333132) (lf 7181459491) (lf 7181459491)) (lf 3506477)) (node (node (lf 2617548835) (lf 837768492509249588) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 134705744511008) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 747680004065984534) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 98961818550324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 1103496269324222506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 8781587010278994346006) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155085) (lf 98964099989511) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 102262098165818) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 693629111553441800) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 8560181053094384680996) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 119854821228551) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 125352379449416) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 666609714423037964) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 1035913684256079900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 1103496267042521096) (lf 12953559221) (lf 12953559221)) (node (lf 128108474425509) (lf 8560226075896518934540) (lf 128108474425509) (lf 128108474425509)) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1035926878395613236) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1103490773510832196) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 936833390257569818) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 102262634921995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 102262635364410) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1071931485487104008) (lf 7449731147) (lf 7449731147)) (node (lf 8121147497) (lf 8560181054193896308774) (lf 8121147497) (lf 8121147497))) (node (node (lf 7748434236364146507923) (lf 128650377510923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 112158240014412) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 103914386137229) (lf 94566053642284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1532063) (lf 1103464382010146836) (lf 1532063) (lf 1532063)) (node (lf 56631493189671) (lf 7674584206371291693076) (lf 56631493189671) (lf 56631493189671)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 100061330079798) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943847) (lf 936842186350477344) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433745) (lf 9329049672) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 105560633147456) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 7453250292487068925960) (lf 62127843434569) (lf 62127843434569)) (node (lf 991345) (lf 7453367408067613327408) (lf 991345) (lf 991345))) (node (node (lf 810733704834072708) (lf 819740899725983772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512781245968695318) (lf 125352379449430) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827037) (lf 999876089398689804) (lf 1827037) (lf 1827037)) (lf 3227943)) (node (node (lf 1302683) (lf 1053936878321745964) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 1103475377529241626) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8191264177221939052564) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 1188959098322862084) (lf 94567328825388) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438747504683) (lf 1026920778652483638) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 7231790284410349322248) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 1071965570347876384) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 9329049684) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 105561170247744) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 7674737322161552801800) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 1071984262045827128) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 85769960620060) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1053968764158951526) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 7453277316283856453644) (lf 15369789603) (lf 15369789603)) (lf 3211569)) (node (node (lf 11476967587) (lf 7527136372163099492404) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 1103489671851704356) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755045) (lf 1071939182068498454) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1026919677798563892) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 1103490772168654896) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407546245323) (lf 882790193923620890) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 100064618741814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 102262098264122) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 693629113164054536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007269) (lf 882796790993584166) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 1053967664244621323) (lf 3422740499) (lf 3422740499)) (node (lf 12550840499) (lf 128650914381896) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 7674512144379207122956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 1286173) (lf 810742498443296812) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1103463281961631756) (lf 12685058205) (lf 12685058205)) (node (lf 130307497435301) (lf 6272586620770541846548) (lf 130307497435301) (lf 130307497435301)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 837769593765707830) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532526851584983048) (lf 1103509465208782916) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906480301) (lf 8560181047596826542106) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 105560632983563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 105560633049152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 7305649318299359805448) (lf 14027448523) (lf 14027448523)) (node (lf 2007277) (lf 8560081977201117233194) (lf 2007277) (lf 2007277))) (node (node (lf 46731190509573) (lf 128652189565034) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387139475112755220) (lf 119854821228628) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1826911) (lf 7231817308207136849932) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 990895282651873428) (lf 94565516869676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 134700106973204) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 7674593213570546450452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 918834387058524214) (lf 15637733513) (lf 15637733513)) (node (lf 120410416439491) (lf 6124949611188743929864) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943791) (lf 108856349229088) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 112155823800331) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 105560633163840) (lf 1450159) (lf 1450159)) (node (lf 101553901283135817486237712) (lf 891787497708126216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 1044942872669356088) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 819740902141902876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282290327) (lf 128650914381910) (lf 12282290327) (lf 12282290327)) (node (lf 14899970256) (lf 6272631652368769122316) (lf 14899970256) (lf 14899970256)) (lf 3162411)) (node (node (lf 1826975) (lf 819754093865517108) (lf 1826975) (lf 1826975)) (node (lf 13624729795) (lf 1103509462390210586) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 6051225692985136201750) (lf 135805726941383) (lf 135805726941383)) (lf 3424597))) (node (node (node (lf 1188989885118226438) (lf 1053936880133685292) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 58827831894059) (lf 1053942376416755766) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 8559955857719852957704) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 1071971067906097184) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 119855827861590) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 119852807913544) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 186922681647124) (lf 8560199052099731406856) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326217) (lf 8560199085085080240196) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 981870486714220572) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 1103458883646619656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442819) (lf 891789696731381772) (lf 15772442819) (lf 15772442819)) (lf 3375413)) (node (node (lf 12013854883) (lf 8412580087702768582708) (lf 12013854883) (lf 12013854883)) (node (lf 112163408068740) (lf 1103509463061299236) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500755017) (lf 7674593214670058078230) (lf 66527500755017) (lf 66527500755017)) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p38225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7e07d81a1203e3f7a837c7850edb20ec3b6506d81f63f7a0dec63b0d9506ee0de86c903753f4631f82c08ec718fc24f473181121cc2213c073084d1cc60c382830ec61cc27dfc3531fa11f063d287c08e5721643954709859e03d47df829b0e1141ae26284a2a0d3021c07a829f008a027a833c03308093ee636d81e8819f033c3388fb8847b01a411e47138e26033a832c10f098203b2831c10f20c3130c076505f92a2028a82ec30701d9416e0328fe6a0b319c426f505781da041c0e250558f521bd2375c065011a1bac81a50538e5a1eaa7b5c0651ed54146002904f80ca01da826c47109d1412e2df9049907e2052823c6f52049406e80d81e8a05b0f4c8164ff19fe2033a822c2d31f7d410e087870ca0831eac3dec85b0f791c3604982db01d911ae04a846a80f70194067870d10b21bd403d80071f8540c603290309fe7033c7f98160a06340c420a446f812a11ba81fc07105ba03b281ec43709b940ee0329030a07300ec0514f6b85fe3dac7df5035895601941e99034a06f019481ac431082d40ce3e784dea063002403c47178e2e033a817c06502c140b630a8450a0571be43e946e580ca1b92814c70d019d3ee67dc82fe9f873f0c11e483f90ba20fc343475b81f63f42384c09f0e121d6a811c06520453f9637c877880ff3f9403f502781f24096032807ea04700fc03b501381f20b3c7e84ffb80ca404a7e8c0651ff6200c3ad823b0026001c7e84ffb80ca1bf43938ffa9fe33fc41204fd98032033c7ec86e08ecb200c3b247b38f4a1eca810cfa9202925464a880ce8e1f1c3c0674f43819e138c7a1870ca03f402c0f0501d8df21c123c0c85d0f011e6e42e879a82bf019407c81cb03c2057c80dc7230e891d8e4178762a0331f643d2870a8e13200c3845007811e041c15a90068dd31ba43ec4fb7819e3edc03c46f18de21f8a3f8c85d0fe1213e428884e8e2b1c5406747dd90ba1f7280bc31706753da618b837a8ebf1d7c7b482faa02b0c5c19c50138872010403d5011898a03b23d6c1050f59403e0be8ff7862e3fda806c8590ebd1d5e4248756a0171d1437cc8490df13f7e0348fdea013019c0678ff302c93fde19c8fa106f51e6642f87988ec31d847fb82fc8f031e0419c470390b61c0a7ddcfbb05f93f2e3438fcb1011401e02b80b6a003216c3b04ff19fe21d5a7f6c0692001263e0e481a3019e02844a8c70d10b21c024a3c0f5053e0bf23d6c08f009e02da3a9c94712a208444c746eb8f661ba606786eb0e2d1b7e3a9875b0dbe1ba437a87b11fd91c4638880ce8dcb033c38687110dbe1b9437a87ad1fdb3fb403d500590921eb2801c75b10061ec2800c1f304793ffe1e9850b08353ff601d80f11fcd3fee03b800502bd3fe63818ff790b61dda7fac095097e03b27f7cfef019d1c8e42487229fe71c8c7f8c8490e213fbe3898f6102bd1df6374877c9fdb002420b4feb8f221c7e42c871e9fd3019c01f80f91fcf01dc7f2c0cf1f6f3edc37a4fe3905e1cc27e6cfcd0ea53f860e7815e9fbf00f403b4fdd87820bea7edc8590ea51cb642d872c8f5321643d44fd990b61c3a7ebc74103c53f563a988590e813f4e0678fb70e81066604881988e4b1c9441787589fa3057c03b8fcf8e3e3f3642c86f48e371d0c42d871a9f97217c41e4fc181263f027abc0951ead3f26033815e80930cdc02482149f8f1ba43ad482190ba20827e2c10103c13f0e3ad80cf0dd21c527e0c2e505210676048819c9f7f07cc11d419d825a06727dec2fb1f77033c7dcc7751f6f2164386483984c60f2a377c6ef10713ed629f855e9f6708b47b74fb1812206727d0cfa10f3107fe0ff82010d3921561cd8f828de31bc442a4faf8156129a7d6c0ab0a7a0fac2534fab86763ea64268fa790ba1e027d1c6a11f453e9635584110a1d3e8e18e83488f17217c3c54fa190be1dfa7cfc4ef09fd210642086868e731ce43efc8510fbd1fbe3f7885f0e691bb628d87f10dda1fa428846f38de61fbc28c4f9d8a363e6e1bd8f998fee201c3d04f978fb63e5642f87ee9f2705f41bf4f918a7607027c7c51b0d0e1fcc42888409f1b143c3ed87e790be1f9a7c5c33b1f131e1c37887e309fd1e0e42887829f0f13c428d4f85806200cc2c14f838a7a02ac0e04f318d163cc27c0c39b0d953dfe172828c9efb0b8c1474f7b8c6e14d422e849e9ef313b427e4f77803e00cc1ff4f75871a3dce04981f705ca0a3a157c1f7055e0a3279fc3df1e7d3dc604a84c707be11ba7b7c6a1072e0d1a7b6c2fd1ed71d4c7b4c8590ee93d9e1c9838c9ecb0e64365441f80e6107a7b1c7af1ec320bc3924f5f8b92174c34e4f5d87220c7c1a34f5b81be039401b41fb83f207ec34e4f5980e6131c20f4f57899211ba7aac9db07262ada7a9c4d101d93d4609584f89e9f14e42514f4d895613823fdc8590ff53d2e29c84a69e9326cc1c98a889e8f13747a2c7a91e8721643e74f418d62184279fc095098e119a2acc5590d953cee04a83d91e753cf6260842180e60f5c2104f3b890612fc2334f398982107a79bc63f0d1a3cd629e83a10d953cce3468f3187363cbe29e86ca9e5b07f41464f2b8892186a794c84d101721744054f278d1a3c9631f8f238a721b2a790c4490a3d3c7e2f18f189e3b04ac09a81be9e370c6c1bc4f1983fa0b8c1294f1789e2146278ac4110879) (ReplayFast.packedGroup 6 0x15cc31551698a6a117429451678a6e458a8b2c4590a51458e0c8852aa2c315dc01b515f8fe645763ef84fea2b715dc2ba8036a2b31a4c294515787261b2a8aac76d0f3d454e084855ea2a305040d649318ee20a92495c9311255453e273855ea29b0a24316514b8f921fd28a4c31706fd451e0fb828ea28b0234045914292631b5c49851438aca18728a0c4cb0cc944fe277851ea27b01a43d890051f8e1c44007823ca277023425b880690ab14f442a839b01da023c0e051398d8e1b2424f51378a6a14ba824c3d7083d170682485c0a26b0784860809ea267016405c513188d611bc1ec8f4a9af303f407880fb1af144be1e98433223d44b6033850b10823d8c0b2512b834e027a894c04101f610e403c51278af218aa892c0f508ee011c42f51238a760712890c041085a447e20b911da0aa01e288dc04f017144661709117898a199288ac63f0949444e04f90c103c54446099831f032942de31a90b6a21f06540cc81350a511d8614c81f10ec1443637a8078a0e300fc03c45df8b0241c22ecc5d90bbe1a72885c1bf0a7a02ea884c6b30da90f8e1f183e10d39441e1cf8346a20b3f3411e5103a06e0ffa880c4c1084d422615c9088a1ff14f40df50fd85be0c4287dc4ef0a3143e635d8370a1ef07bc8118fcd047543d62678426a1e70c741a350f1899a109a877c4b1095a3bbc77085cf084d43b62578806a1d70f5c79c50e980de076c07650e7807610dc23c807921cb407405050e385c20c42870c6370c61437e32e86d49faf1c7c7eb50978ae616823b2c2d303e6022c03487110e2a1d5c3b29096a1bb0efc03b50a581e2429286dc2d50e21436628a8186a1af077c1de50d5820e0ad418843a9875203b2869c3c90621434616f81df20c5433e0ef8f52a19b15e431850cb879e1052864c12502d5431e01e904ea18b076c037901ea187078c05090c18e061d0a85fd037080542f601d81a300ed42ee1a98fe0a1730d8c1ad869c9ea70bb47a950b78ae618c285ac71d0e0942ce1a98fe10e4a0902858c6fb0e8e07a2857d00b03c542b61eb90ab899a107a843d087208942a618b8378a14f11e405050a58076413a851c1611ec200627b6c2cf0b5e19ac7b6823ca143142c0b2509f900e3f5a819c807206542763d18686a137067c0ab508da11a0ef284cc1f31fb6403484bc23b05060d441ba83bca12b1be403c5093899e1082848c59d04e1423e373877ea11b0bb436a508b879e105a844c4990175421e3ac879506dd421617682c3899e03b215fc2c30d8e0afa3b0c2cd0ec20a02841c353208a1c947f050818b3a100a83fc7ed0ee541f638f8fe0a0f7027c83ccff10e0941de37c9024a0eb042424a80baa0e71674832c3d70805417e31c82c48ebf022c14c81f10ebd40f617e86db05f540e67e7904ea06f0f741ed869ca05f015c15e849d017540b615e9072a05307444035013a09e3f3c7f05003893a1b2a7ffc78b0efd3fc637c904e9fd313bc7e1c3ef09f93dae120898fa006105a3afc2cd0ebd1c26043870890bf021c82f485d80d23f0a42dc0691fe12166079898e8dd712cc3754851859e3daa36fc06b0dbd21260e58fe8908f03f481e4845895e138a421c08d2059210625a8ffe907b01cc832483b839640ba419c1cb202520c62569036905f021c81c407d80ca01f203cc06500f1060e0448182847701a411d40a3810e028a140c08b050106160448184830f02240c3441780d6105a04fc087013d1136046844c882b01ac20a441b80d6106a20cc06b083108fe034823e848701a4121424180d209020b2c06702c90586033816082c7019c0b1444b811a112a227c08d089d028604380a0814b021c052428381160a0a228c08d08a120ae4288840902f214440b47eb90a21faa406c85110191f1642e87c48ed321743b4473790ba1cda371c8490dc5206e424881a8f2721243c9471d90921c72403c85920511b7642c86dc8f77216441547a790b21eea091c7a702451e8e3d387a28f131e9c3c447718f4e1dc239fc7a70e7d1fde40387f68fdb201c3f647e3900e1f8a3e5c8070f951ee640387b88e7b201c39e48259076209240cc83b10311f2641d87c88f6f20ec3db480f9076203a373c85f0dcd207e42f881e8f4b1e9441948058f4a20123ecc7a50fb1200e4018830903b200c40e479790061e5a3a8c8030ea1200641788008f2b20bc3ca4747905e1d1a370c85b0dc11d3642d874c8d0f211c3434773908a1a1a38cc8430d0d1b9e41e868685b31dcc16c41238e32048a00cc6e700311b8e37180188dc31b8400c46dd8dba006203bc0f900ca01da822c06920893f8608e80671fc13df60498f7c9eff024c7bf42af81260aba79cc0731e71119e04a8466817f023c05f40bb811e02ea2d1c69f0b450d2e350834a869b1a841a64f1f80e23c7a234c09508d111b604a846c84a701c4129429581260a52146c09305190a3e049828e8523024c1484f2d81263cb2149c093052505ae037816a8173023c05c40b7811e02da05ec08f0179168634f85a08b531a7c2d445a58d3e16922d3c69f0b4d0d263508348869f1a841a743478d420d1a0cbc091032d06560488194833702440cd442380e6108a212c07308493d763508f5c9eb30f7c7ac4f1980e23c62839c2bb0d95407e17690108ebf1d7c1404fdf83920f1c7ef4077a03e01da838c57f006d)) (q (ReplayFast.packedGroup 6 0x69464b5297834e068462d52958422164a85ac0a1216a051a430c06d010e02344308c61091a33827d2d28d19bd31fe2b18fa50b1a202c3f44c7980e601b463f842f18f1447e00b8007223d4a1e1ca9286a527168c2b086e6a523158c2c6528f89da3e92946c431086e3b626e5c06f00da05d263bc07318ee10c421b8dca98ef01cc0368c79085231da945c0290036166420152898c7a3d92890c63d0d953c3681186f50472201a75ec3cf22413aee84783389bc7378c8cb47259fca0bf2121c2430e4a059275acf0d1d763ad42d68ebc9e1b4a2478585af1e194a262d885bb1e25466e1d0919aa50f14dc0c881bea50b1f74282528387221b2a797c39f1e5d1e3e3f6878ea50314dc365527fa432405a93ed213202d49ee31e823124f346041a352778ae217b293ac6ab20fe3e92818c6fb0f5e10c48185273859e217236fc6df047949c634b869b040d49be29b81c4a4db07bc935c2d7047949a626e9095a12a1f4a933c5790c65499632c85790bcd498e246926187b2119a291c5231f61497e1ca8f2e830f145c0c3525d80ce074c38a525b87ce1a7292cc5251e7d495e16e82ad03fa0a3a92ac1b32321494e1d092518382448c0938fb0a49f2bbc32b8af2a49b132c31183e708d1492e7959249904a1fd2923c81f0efd491635386a90dae1b6453683ad15bd161e3bf87890dce215c2c386bc9f1f0c6c0be8f8e835f02740d75243871e1b2a920c6b10da948fe1f9867f8aca163233ec67d0cfe3e2a91ec53b0abd48ce1f886050b1948861f9917a89f71a0427d8590a31b15cc85b918d0c55487e23d91ff8f9620428c1c5a30b42017c8c244078aca101c30b51058aca202440f86168e7319142b48616835f06bc39c8502a0cf007c83350cd80b202fa85ec09501264332719ccc71d3e10b47504e319d363a8c30a8eaa9c5f15942c78de3a306204a693c08f012618f411882c697af023c0498309044a0afa433c867116722cc45c48f7811e02440dd4885a20a01e2433d22b110a219c8ff888b10de23dc29c8bd7244224725ebc88b128a14e4915886f06360374049802d012205f448a893f04fa38bc6f183531c52094c5eb8e310ba20974719866f1c592f5e049809104fa2f5c33a86671c5a48341e485650d9618ec49449158a72349a47bd1ff01ba02540478093005a0244474809d122a09f449f9235123a05f447b8253127315e432b8632922b023c04980911a7605f491a891c91cb22740a0886e9153025404885370a59228e0e490bc910b22a4433c8670dae228a433c8852456219c90f91ff2442239436b80930122349c48a893902fa09f47178de306d21aec1a988951c6238a41cb825d0795239636b80df01ba0254047802f012600b404888e5122a02740be8d3b11ee09f412989390cae15e48e7862e9a4f025404990b7011e00bc00e86372465219e442922b0a6614e4433921f04fa1b5c47286d7012a023c049809d1ae2112448a4867910a48ac29c853310cd23de69e8d2706a634e2433c095011e00bc00e809301221b5c433893911ee245447290b702fa0274202892307ea34fa91dc77324731f8c27e52378fc61dca6d6c53d094536866d68da10346345a91ac5332441221636b8884a467100c25252318b1e48be4078784a45b0c5419d522b87363e42914c4b70ca6200c38a52279b56068c6875225888a111c7ec52238aca163a910c0950122152c296521f8dae219a90ec4490c2d486e2248518a4331e1c3f19194a42f159413e921588921872909c7890fc948462788f20a41f14fc28d45c78b8e1a72903c39d240d483613e837f0c32482e412879ea413203c2c6512f896644ba8aec4ef22ba1e72903c225058d48162b4882aa2eb1a848ba52039fe21d12900c02b003a1a840ab4fff8d520c6c1b4833b1ffe0d5a7c8c08f01223e428ffc02b01b605aa8fec6c9079522ce36b88b2a3f7080c102869ca3f346241d080b8a08312cc1e9841b208211428fbc06903de1b728fac11d1fe547ce04684b5100d47c607a80ff18b908560f78214a3df054c1a751ed820e0ab405d51eb83ae0e2c0ca51e9899e10928f3c4c109d1479616d82a923c707dc14651e18c0a180458c51df8bf617fc2fb8b14a3bb15942c851db88ea11cc68c51d98db2475e36d8b7ca3ab1b6c5b551d38dae2b9a8e8d11d0829473e319863708cd473626786d4a39712b4218911d08311d8630a8760a39300ec8e3c4750141471628b844aa24b0a6c89251c38bc6094a8e0c6150899060e0e7811d030546fe16f83bca37b024c17280eca37718dc31651b9822a047468551b782663ec27f9c0671fe546d62bd86b50d3946ce18683990c7e02b416251b18b4e18ec31e80bea35f0b340f88299050146b625d85ad082d46ae33882fea3530754096816aa34f1334212518b898e462a8d2c31d073e0d228d1c1d707160b941de51a187163dfa8cfc2b9233b041c05d519b8a7a02d40e2519989d2157a8cbc5630b1d465627684fea32705441a45191824e06528c7c3eb09f9463617382aea3170f7c21344078b1a203441143fd87fa008c2035189821202ea8c3c059091a46161ec83fea3071e2419c51818d32169a8bfc7c908fd45f618f838ca2f71f74405858d0d0213f28bcc22d069545de1cb822d069d45d61cb86caa2e70c741a551719f42405a8b7c2891ecd45b63ef879ca2d7) (q (ReplayFast.packedGroup 6 0x180c3008b1a96232c5c8ef8b10a4f7362c678907b807641ea291c1350a453d4e03681051ea5446e082911aa4d715f401b525587a211cc22551358196030c0d1829d008a44d2884c5cf21e93df60fe8f7ca0f703c483d50d3a2120ef2861c39d24f542d631b857f08b618aa84dc1f504a5420614482c0a0a30ab402c80b69fdb16ec9354f2f8a7a07126e5c1a71b953c361678fe69de313bc27e49038086240a76dc755047939b629281969c73157436542af87020aba6eec1cb01fe3fca6edc0f32269359e043808d1acd1bc627786f09bb313e434e4dd783a6373628581609b970a7c04f4dc39b8610dc21c8f089b873be421d8efa9b7f10e461b4db9839601da6dac0f9209d32b629a84a280c7018c09c8dca98f7072c07c8db498e3069c63846e1811607cc3704c7181e60282397c71d0e5d240e0d390c28a03010c07990b4870b32b46598429195d0d1604382cf01ea1c5a031c063068a01b4655406392060d14280838500e601b40e68b8f18ea337c66e84b90852338c2ae8db900c6318463d8c71036e0e746e740638e160394069806d00c6009404380f3008e1c5c16984e919a611c4050819f034647ac64f4cbd81c6034c65e4db980da01cc66f806f191a142c25c8db898f71b2c07280d3093213a263cc42f2561240e1a2807100da331a1a2c07300e2240c7508c7b0082240c1c280e100e631e46df855d1b8603e40e68dc718561b2c6e68dcf068a3d741ce925518e236d471a81a31afd373e012801b02ad373607c819f1b69370e0398e5e9b7f31ec21b890300e63b8a6dad0af209d31e663d8041086e240c280838501ca038c069807300de018c01392a91c0631e40e984e91dc2397c31f8637011a12d407c828f1d860b4c7f34c818dea413a63ec29f014531ee481850100e63b62487c5ab0c21240e21683850a02243c2858902921f01bc700490392121b5c48346e98dd21382475c1ef0475218613e8f1a8a0321840398029003636d463d8c7d07fe11c424a85011b8e23ac6bf48ff8fca1e2419f48eb80da01cc66f80f11cbe1b2c95189031c69140663d802900360ffc2418c7d1b6a01b443083850a7e01bc2808c75191a338428586cb2546327c296851711fd14061c2806f086623ac705850b0a0123ae6e5843318f600a400d83ff0906100c63e8db510c20e1429f806f0a021b2c208850b254638146f2852d0a2e183c487450187d623ac48485011b6d31ee036838500e201bc0318c81097231ec6718e071d4a10cc0e9850b1de642047488e63007e03e482786f50f521c7c0b1883b001a0054786841a98f70e146408db500da10c463a806d00de323428581d3097231ec43086cb2546327c08e81610e5236e64028546990301cc6e38ee300da01cc66f8c811cbd36de92286bc9b6b00a400d853907fd1bc637884fc9b6703ec16788071fe61bd48284da9988610dc61b4da783e621726cdc2d31fd931f607280d3092613a2638c0d300364a92430c0290036102e34f8402870b01b420583850ab633921c2c40b00da33941c2840b18e231f407180d300e201bc03685571b3610a46638c8d171e33746558c7b0d964a8c64f811d10c20b4c1678cd319b632f615590d290c310a40368cdd0052006c1ff847110c201c46638ce7210232f40f7810100de32340e584ad1fe6104442e4d9b881601b46714d8399fa11dc6334c7d80da10bc6714c71881601cc0368cde881731c42054c7981ca034c24384e898e310b421b83eb00e631c42ad8ee498e301cc954440b870a01cc038806f00c600a400d8c710ab6155c63c80f918fa100c63d869f0d964a8c6408ee31c0e38dc75284330112047477990811d2200fc0f790230dea1c7c36e840b10753206014801b0806161407c807300e201bc01284310876380c7738ea103964204747803f03de408c37b86fb0e9a1d1c10c81e30662426a63ed28d1db531ee014801b080618ec1ff4c7980e631de73184311cbd31ce73584311cd931c673280731dca10c4778855d1dba03e4014801b08060ffc34f863b08e2125436592a31c72240c6c14c6da15e408a497c69f0c763cba1c2c38500e6371a280d28510990e16280843108660e146ed855b1bb90e16280842d255610c4069807100de00a400d892f0ab6366c6df8dcd0aae36cc07c81cb21024a2c2018db70d96161401f81ef20461bdc37d874d0e8e086410b81e303d20cc414b819f077e02dc1d18d1f03460a746d383851b8524be9558dd91b9e36d407c8c6d08e2124c241892f1bae36a425983d318e2145422587bf21021be48118db898db039406984e8925f03e423884951a42240e0d192a08a0301b40388c7318fa01bc63680730052006c2ad8c7b18ee31e42178429080616543698c810b761404477c6b10be1140649788ef1206142428685010de21af2958c42b19dd4abe2b885a290b31a8479745ef811221622f5c5ef0d2217aa956c63f1ec94aae014801b0d3e100c5e04e1b8396386a954cee3254f10b476d50818052006c84052a5836e02da951c0e1004a006c0d992550722055a950c03b20f2028285ac1a7216938869508e21034a354a950c1a70342350294fc48d03754a7622e862aa53718fc05a84a6a53307bc939529787a6112a8fac1cf23e931c60708025032e497c7d84925910e2264108892498df4a5c6388c57034631ba94bd29718ba) (ReplayFast.packedGroup 6 0x496a988c33b25f61e1a987ca7706ce2bb2986c09d08fd4c2e29593098d1a1b2a983c211013a0a92982c78906794c0e349852aa60348bc19e46859022204c3c487e30d0a0cf28e1c36d23854bfe11482c08d0b1a1428152fd821202e297dc7e30a094be6139911b05914bde27b81930a554bd625f8468a5e70fd47bc52f1864a46d2977c3df098e11a2976cf6703ae065a3f7c7ef227d4b5e1cc92d6a5d718043028a0ca5d311bc25f84a6a5cf18043018b1e94eb0da453a52e59f320dfa971c56925494b8651d86d914054b7e4129142a5bb484c27e52db86da0da452652d98db22bca96bc30905914b561f3846ea5a71ac42b885f0a5a33e8485452cf8fc62042966d2490a3d4b2e2b8860f0bcd4b260ea812d032d4b1e4268fa70fba0cec962c68509fd4b0e1f585a691ff23fc27f52c1861208a416451f18d5a47c27cbc4ef227e3e5c27e5033820640ca3f7c7ef22a14afe34486caa57710442df5237862e48da952c82b1046187294dc6ab1f954a2e0a09194a4d30fcc7bc525586ce48b2929c3fb0466169a8fcc99d02822d3a8f8c82b104547861fd84a6a3971e8c1bf51c386d229428d5c8ff0a094696301923ea32707f41718294a31b049c0ab516b8bea378a8b1c0fd24d1454e29d9252a22703cc889512d83ba05aa384c0690e11372e07f8dca920703cc481503181fa40c2895c1032355439e07e91ca9fbb03fc7ee50a783a644b23adc2cf0eb51bae07e86ea90a303ec42850898d4e4a92840c4d525153d4e0478f52a0a318e48404c7d808a31f21a2c06906891b8603486e098f310cc63c4f2d8d8e46320c3c1d1030d085601f82149ae717dc8f04d6f81ee429a6a3c10f23cd350e021912a9a4f03dc873484582022112421c4b310852106035884091bf14dc46f4c7189564952498c1d91cd9247e0839050921b010c63849058a7a4a6a480c0fb23e123561cf9192919717d48cb48ab85d6470a43dc10923f121e60849088905f03c441748738c6a45aa291c1d90a450abe17282ae90e30e74693461b82a2469227dc2e31e5911b623684fb0c6a248495d887b010e0234045863911060844152861b0edd1f3602b823488db13ec95d887b08e202240468087011624dc455846d1ae2350c3e688830c8221c43cf88bb071622c2236c8ab257613ec439893710f611c436280870116232c441864110e21cec3cf88bb11622404432887911b63dc4235846d1ade12fc1ec8d731ada10a446a49018112021c478c1ad028223d243cc089010e3df447680eb0996131c1478291006a081423681910a5634e46a38d410d2621e2476c46b08d200d41f291630525238e36286d50d260e2c29548e18b761b7a455d2bb09f621cc36288ab22a624dc3e6887b08e21b14044808d017a220c32088710f3e1fd445d88b111be244c89f88f491bf064429648aba57613ec439893710f611c4044808b11c20364235846900461f3445588df017d238649b887b08e2022404588cb017a02ec010802308da11a4075828f11bf236c4418641116221c418b879f06fd236e36386c511a30644466c52b0d360e32465c9370f9b1f3443d48bb8112022c8a448ab81ae0364147803508d121ce27d8937257613ec43948798b7617c4495487390f614fc3e6847101120234441864110e21fd428e854b122521c6046808701161db43e48825054a11fc30e820907d615842b485a50c1e24aa3e6c08d010e18f44909145104e186e3e5847f07e2235227dd2bb0c3613ec29f8089011a1f3428e87f50f9221c23e6c6350c7213ec95d8087011621c43e687710a96237c33c887890e34aec43d8635010e023423f88710dae23ea30dc61b10f621cc478487187ea21c227dc4fb257519e610882a489f7186c43d867909f621c431a887391a2023404384d907de11f43e387df1ef22412438c08d010e233426c83ef08fa1f1c3ef8f79120113ee30d887b011a021c1fa847f0f8e20343ef850509fa1a0427d858d0422180c30088710c7224f233cc87b0d8a0234043808b11e218e431a887311da0844152876f0f9611f426a855e8c3721ec33c8089011a021c04588ab228a186c39c861d0c8624ac3409241117619b423e854b0f8624347ca851e917718f495f48ab90f6023404388270f9611f426c86d711b519e60468087011622ac30d8829104e1dc43e58679054522ae043808b115619bc15148ab811a021c3b787cb0cda11f243dc87b0c76238c36b88e690f7232c04480870116238431f863710f6248448f893105460bdc45d92bd10521e8c1d5837d115524c6044808d01161d9c7ca881f0c361ce430e864312561a04920851f11bf152c48648cb810e022c46588df11c618dc49b8883228a0844498882891bf18fc47148cb91be4b0c960863f11954b0e46f8087011608441528767103e4514465863711a14b0646f8870a57f1b5c44448df91be1b5c444863f11cd237e301808701160844152876b0ece203440f8593228a0fcc36b88df0c6e24f233cc67908f94af6046808b0cde186a95dc8930dae226a95cc35311d5447e88f823ea56f15cc31a85a2a39f473c31652b584823f3482752b38d360d92958c10901794aae26582e70c4e199236fd11f0dbd4aa602d8156a54b13b428952a3913a24a443788e902820fd45e052a18c0617f43038b6ea51710c46e15285871a0aa47ba51df8bea)))) (q (q (ReplayFast.packedGroup 6 0xeac014432589de13b45a840298052236c34d831f064a280c36c8ad52786161a501c8db064a0c7c34d802914061b6436b8a53140a4f0c75d84ef15cd280e9c78028935f14fc91e458794062b944d78a510422470c18a84ef0d520ce43c38587279d3aee2b293d891b7236c46a8029279a1b649228a0515ae2b9c57989b1042213bc2b28ebb0766294a9e6c6d700514f2e9f18346a78f1b6436b89b095b713bc2768adaa73f1b5c5a5538f8dae4d8636c8ad6a68f0fd49b0402980520eac192831f0d364f0c9a391d6a6b31b6c57a5347a6ae4e7c2b2934727da4d649c7534796a613b49a3539f967627045a68a6915b22cfc278939ea787152c8b352bb8c8a4aea9e0d01909c14ede4ed821114794ebe9e68ef0a71f2ba457b93c71581475e8eb8af49283231436d8940a5c31594108831527852be62768af880530eac01451438a9e48f2014c0290d621acc35188db23aa4fb48a1935915ea1594970535986621b6c9c752e19366295457b8af104220c5496ecfcb1195450e46d91d527da4fc435892dd0db6450c57a52dd91aa28f28a1caf715e217d49ac933880530e5401493ef27da4b849d783b32286276457a8b3514fe0fd496e9318a28715948a18acd137a2c9c8478a60a75f2cec4e08b4d15b2159484783b314d14b8601493ef072a14ec9f892e10d424f2a9b0c3f315f94b8650a914325c1483e7ca920e8afb0fd42be4029a7de4fb401486a126ae4d8436d83b3271d4e7e2b2908ea71f2df44ed8b6127be2a042b293c0a11f1abc8479318a6c34fbc9f680290d424d5c56c8af515c215941d98a550d5e0c5491d935987e62b029abca0709431b6c51e4029a7de4fb446d9357072a4d849cf80290d3a0ecc1da856126b20cc425086db13b62a045b093c127bd12862b0818911b60e549b089b315ee29544628ae104221abc18a93eb0e32128440788cb15e14d669f8839526c24d5c46d939f00520ed434e818927de4fb49d786db128228f49f593db26b207ec9c753af8d3a15841ca83b5031205dc46d93610a762bdc4628af5140e4fac7c193db09424d6457881fb0bea19141a69339275e06c49db53f195b21b6c5a753ef91b647568ea8ae8a68f29cc9e0934695f30fcc2fc93388afb0fcc57c44a183123e0c1ca857d26b202c491e854f25aa3cbc02e84a0a7db13bc2788b3aa7d740dc1f384a0a7b705549ed402983121a4c27c8029206e0f941da84a18a763e0c25080ab247a4ece2a780ec9f07139c27280ec91b70e549b0853b0322152c9a083b711be4c2c1da802711b63e0c9d980eca4934924790451d8c2e492428e526b8af649aa9ecc6a927b14fa62be82490bd94f9e3ec874aa6f714fc9bd53e595d20d9c53953e3843e08ac01b53e1a03213729efca3d26322a029eec7a70e014f6e115834ca7b30c541b486e72476161c42583390b161af275dc31506d23aea9ebd2130a054e1e9c3877e8ee71abc18a8772a7ab0fd41f98afaa7a713b42b2923a8ddb13c437653d190224f3e3f18ef0a79b4b3c8ee514ba29611ea379c6f310114f2e32086caa7930fcc55f53c789de4f16301923ea6af0e540189356a7871b9c4049222a7831abc847c315211d4efe0588f2ea77b0fcc91d53bb862a1abc41553b982ee06fa3dcc7b910214ede1f5844309414ed62b28618a767154c22a852ca763132c92d846ea75f44fc9d6d2490c2d0b0e03982c2a75700d427c53a98a064b3c33f53a78bf2465a9d2c44908f54e8e1089322a28711241fa8ef11f2e1f840bb882522860e329cfd341071a00c49cf53a187c6109a9cfc03509f247ea9cec3f51de24e6e9678592a7330fd499c4f8b862a13bc7c5539789b211ea9cac31527271aac9c8c4ed24754e3e0a8834ca71b1fcc9b6538b899211aa2d2c22d0b494e2625f846aa70f3e5428d53858fbe3bc29c1c56907de48ea9c0c4c908d14dfe1f78f78a6fb17fc577537b8c861b529bcc2090b494dde2b885a4a6eb14fc28c5373909a1af29b8c47b26df1f243f0536d89de3c829b5c021006a0ffa9b4c3f90b4d291e1b68a4694cb1aa43528a64a3c314f431d80b123c14d9e29e863b004602c41fd92e8a6cb0c543548354a6c716ec93949df943627e41b589dea6c302440169340a6bf15a43228618a6bb1aa435389e0a6b7181c2fe8a369417181c5055359872a0cac01b9357831a4d02195c32b065a00da0e1c091011e070a974d2e909494d5616d828e8e37051c38d81e2a6a70f6423453518d6a093c2b8860f0bd14d3e2f685e9269b133c20f534b8d3e18ec92f48378fbe20da589d34b0c02181c589534b96e2181458e534980aa02da9a3c9cb15d24c6453953458afa1a729a1c055020e02da9a0c38d05ca0a3a794cf290d794cfe1b389a6a67b03fc94c5339a67219fa99dc4ed247f0fcc91f9339a472204299bc4ef266b13b45a94faf8a7a3eba999c3f51f2d4cc61298268a65f200c3d8532d89de0fcc27e532b80be100a994c3f522f523b6344868b0bcd238e2858d2091b71b1446d88ed0996238a8a1c27522854bee97d8810a4ab0c548479254a64f0c5435686e6a64b1a944f351618b52168c1fd9160a6470c5419c5321a45e0cfa98fc6b506c94c2e1ca819126154c7635d858ea637181491f5319862a0d9c1088338a62f11fc8ff8590a62b015c05f5313862a0da419c48d18a6e0e54468525b87ca) (ReplayFast.packedGroup 6 0x1a840e188e511f9415e36086c320ad25a64fd814112d1033e08180ce8a3b14742248f2b0d024b3228ec4490a39543618b950b84fa0dfaa84c6390af218b2a83c5792a0b195c31643e587ca14842375503a80200daa80c6570bcd53fe02a80bea9fb08a431e85a2a9f713442649126a9f31ac432b85e8a9ef10f4a7ac7b51de14aee2fe92baa9e70194033806b191d53c60e781c9190953be03280fb059a1c4aa76c6c50d8e07027f2cfe520451c6e08a81cb0e355396299853b032d51560279454a437015c8c446f389de15941fa858d08921bca7c6cf7909da3e3270ec4f1243534f6a728d3d034a387281ec29f01ea1d5c3bc903ca9d718ec2d454e9824e04ac29554e78d861b040df54e5834e34f2a71c6a10d3953862d894b2a9bf189c14748e189762382a6ec0f100f1536e17382949c3f13042124db1849e09aa6d7c3f10b192e866d78bd5034e2e826d7c1a503422e8a6a8cdaf034a06846a84daf9a7e069c70f4d4f9a9e346a6d1cda3034636ba6a7cdb10346369269ecd4f034234f2a6cc9291116084444e50c181e6069c48690c103d51dee3a3877a881f01ac2078806a9af00bc200409f8076027aa6ac39b0381534e8fd828ca9a313242929260a99f075c1c5910ea407480c0f554cd89924982a65d1fb1efd3f967f282faa99312fc27454c78d96124c08784e8a98b0f4c2598416a987035407484e8a6a712fc9a954c186360deaa5fc1d9032952f63968742819f0b4406746e185a61b823afcd151a1e1d7c68954bb806a00cc1979036a037072c80d8fc8a9730b3417f54b78b5607bc11e54b5808a0282801c059016e02ec1cd9002a96744f420b949b8022005c42e538187b24e02a46c63529193b6e2b8949a8dc31b8476d49f78a66152c29549dd93ee29141b689dc93ef0dac1b489f6a963050491654afa95e26f2392c0fb0e4a01e2a57c6d7137552b625584dea957017c11a54a99c1200dc0a58348a94f0e441a654a5845a15c4a51c3470d8e168aa50c6970a5614bc1f39380a93f1324233549d872e43caa4dc60f0b45526623285289f333e6428d54978a2e38aaa4aca7b15e20d9c51b5059820641627dbc0651f6d061601e8117034203e40c2944f00f1524e1a99044a0c3043403681df20c10b8e04982e301d9524625983d30829523e08b81c903090816148828d040a18aa498c12d126142860e990a0a91b15cc31647b58fba1ed2a45c0fb00f152262bc914ca2cf1a4c368916689e704542798510931f12ec0f7898ea90f189c234548589da143a781c42d1e05520e18b86e6a3ef331c2dd8cdea21b00fc8fb910ca903142c818514d8c724532960c3992581372e0218dcaa2570b44895475b86a61d6a88ac0b52229500e1cf9402a38714dc8e152538c7e494a7a9c1df1ea541461c9905098fb03d463e4d4381e6350a0c7c537031d50be1c8942ea5471a7c9515225811a4892914c08d24513fbe0338feea1df12ac877509985a64262636c0f918d9263e2dd898f1fd951fe0e59428a8fb10dc0208078a8f71d6437d91d1a09e001c11e5031a06210c47b0883b002a00148e84305861a0c1407654678a66519aa3cc57b083d51de1ce8225068d51d60a09016a8e70e74365547180ba0ffaa35d46b14fd51be04180eca8db15442af546b8dae29f2a34c3b1075e03b2a33c54b0abd519626286d4a8c70b2416383050529518602c805d0375517e31684fb0be1292e0478095094927f68c59101093d278e4f18a4b13f951760b38364a8b7095c1b24a4b86d2292a4f1c36d06d6278aa2cc6930d2a04daa2bc6b5049e4d3aa2ac105017539561e28e54a8570354a1554538b52168c2ba83fe948f291c4ef5451848e081aa27c72d0ded51360dd944ba35205d2a24c5e10d39511e1cd9122a88b13bc281544385a61b7aa20c6b50bd950fe0418110a87b13547da543b872a0ea242bc78910ae1af2030c14f00c150ae7d881c0a7f70254a15418f831e4feaa1cc2db052150de16d82e10c5950d616d828ca86709f41bc4d6f808e35baa18c1f7052550be18f8348a85b075c7d848d996a623645af542b87b200daa14c11502c1509e1728294a84b502c4d054238c2a0a02a10c3e508cd507e0ed941d826205aa7efcfdf19d5506e13e89d4a3eb142c8fa4c7798ee32aa99ad3ed266a2cfaa0cc18b0a55505e35a83270d39505616e85e8a82700f403c5411a25a05d2a07c365281b04c434e540b93e609f451d5409885e10ec66f54078b461a641a35405829a00da83ac1b50d9538261908323006d0c9e1938e089da7016483a4e09865200da6d9c0691b6533967538ce51da638244198e649b5b02d46d6540382a20d3aa00c12902561a729ffc6390d95445629e9114a7fb03b40549152a7f713dc29548cd874215cc31c82890c5a4fec0c885370da623329fdd34b0ae618e4144862d0c62132c23383d90452169a9fcc63927ef0e841d4c53b0d950e9e1d383a8a7eb18e429d8f64a7e70e84054830d05894fbe8b388df226313d423444539e9e44c42298f56948f291c1b489dea7d7121c36553df96c24f6e36d8ae0a467159491953cfa35206fa9e6c5f70c0228d296cc6d725b128e636b8a38a38706442974ebb8ce21ba25a8c9d5042228da572c47322c52b561eb842294a328f43018a0e9407159430b48db8bf22dea46cc449164d161e03188d88053)) (q (ReplayFast.packedGroup 6 0x1e9432786130c2a3474abb8f708c9f19ac2d782cf0c9d0a4633585af059e4a640458089001e344c6858f6d047a0e2c17282970eba0a443d286130ca14a66167806910ba1c5494c8fbb03da07cc4018d0f052e344c32882af23423dfc3098387268155f640187d6aaef55dcabdcd0b2af3072468655778a4a55d66908885839a3432416c003001e221203dc08d095601ea3bad02518ad18363ba912b0ce20b442d684ad0c1a20b4329460d8ce216b4217881b0db218323bac5ad05a219c42568774a07734541688671095a040c21895751a4655dc3d886fd207646b2abbc5ad1006194aabac2d1020610c44708d110ce212b412c8d0f007e01e437f87d909c555ce7ee957182e2315a7eec4310eef156c68f428183e60a047f68d1a850307cc16b82651a1e0a6411e85ab2316347430a828120021ddc6868fdd1a2d55be46786690cd6347c68a956d85be20f28b8d1711ed155ae1c083a11efd55a615a8ed28b8f17342e35567874202a40e24da19a7a368284dd09b04e5559607c81e0aac72b644b78141140d55861d186caa83314dca0c54ad8a7a127a6ead4ad1baa11dc68f54ad88f211cc68e509581fa4254a56555fa0463f34936555d80aa055aa90c0590d3e5482aadc05d02ad54861ec9520a95b11cca565559a032137aaabc1571701555602c9510aaa72874217843b1725554600a84149ecf075c7b3515f89de457c28c554f82660652aa6c03f20254876218842919e124b62b4921c924705f490648cf925a248c46752c189de3e267c4833c9c43093c138492d9c422304aa692c10756219c710802f0be6235c2ff892d049e15c435a934ea5833884460863d011e4b02903c09d1ad5248e71086050c0e248a467ce2111ae18044674d7182fa34d2456c27d115934ee0478093240d22b604a808f0126024404e8d711a7611240be88acaa9b1b5c710554b8c7a4b02460c6d90dae2302aa1c6650da94eb622493ad0a313cd631f8f3497af414c5eb8866a4cf02540499266aa6b1a5434c85e6a2fb06941524e219c4245f41d688c89c4338849dd5501813a1202710ce2129cf0e641c78866a44f0e6c710d4bf0795386627893269b8717cc2198dc29b3b489c6ce4dab9a9238640d28daa82f714fc7c3417982f205ec7ec40dd81ba03441884d4f9c42353aa5fc3ab0612219a06dc0dd01b6219c1de54a39a1e162c68c546f88563322a2dc1a303c54eee464917d8db62512829c09301220e448be48419082414c0c353b38d6215e4a8051618c7645829aec6910d2a528a9a2d18b2202128a8aac03500660cba82bc63b0b4141461129402a03b13c422493bb1046185a5f0c6b126892f2e01984f5226e52fc2944a6388aa15242944a478ae600cc144832d229a42dc7b384cb0326119a50fc093012a42da50bc28907264144504c2c7111f041c05c488d911a223c1b4836d14122b3c1d68a6294132234447836d2a822234447836914121b5c5364a09911a223c0a095350d860e9450b8309111a0cdc44782ef02721b040e294e7012e05dc36b89c514122a8a50bc6c307962234447836d2a8123966b98aea911f1b0c44788e507962b82472c2ef111e223419b81390d821b0c472826102ea291c57081c529ce0c2404b81772352271c1d28aa514130a9c8aa8f6891cb223419b888f02721b0436188e5037e291a472c8e5075a2b82472ca6f235205d45e5825b06a62fc2447c139111e291ca7381d705be239448490570d82253e2a7855e911f223c446833726ba253c09c86c10d3e1b0c59d8b57148e2c240e283f300ae282480e8431142e0f045f4906517d5285e34f8c1d20ca307a504c6890d1e05c4a2d494f97e60f045f0488f911a0d9c537488d8d42289c4a786a10d860f2c4fd836b13c24d74446869f143e285c44786c114120fcca3783c117d2157c0ef90ad27662faaa37c6a1142e1a7c50f8a0907e61b0c1e589fb06d627849ae888d111e1b0460e855f03be42b460f93b38862153c1dc946f20394d765f683c11841253e36c894ea0370fd433f494f8d82253c2af4ba18d3e1a2c3448611144709742f84a1d9736550c62749ef86a6406a4a7c1390d4227ec4a793b302e9253e16f86a1111a1a7c50f8a17111e14fc09c86c10d161b0c35f868d2a9606fc4a78ba1020e433c87484c90c5614bc5118a1d07560eb42b284ef13de27849ae8f8eaa970eb48d453b383be0b7c350888d111e042c9d95549839a07a280ecb8507822e32417d01d105d551e36d8a06aa7b54f450d552f886210dca97554588622fe23ddc6d714091dd63ba87bb0ca554bea978c46aa8710c462353cd86ce2972517d3cd145e17ec51855418dae2b7aa9fc5f10c2154f61fa8a14aa77099c5c3553981fa03ec610553783de08faa9ac6d7130d1e3624091ff0b250ce634183388f031e043c65533a0aa5242a64c48902125322a98c5631f973f2c2c6552f987e017ca88552d95b254ae36b8ad6984f0b5c1678c26aa5307bca93c2cf0479549658186d71609548e24a83fcaa431234202551f892a44caa8ec563264d546e0a08a14aa331c0c050551581fa51f2523c6a12a29277e52389df14d20d9c56c5517828225daa8aca27167605044c4551380a64192a88c69f20c9543e34f8b45169e17d45a452cd8db62bb25a0c69f259a17ec3008b40a59b1a7c5a185f7168d239609c86c10d86) (q (ReplayFast.packedGroup 6 0x3f9a6d9cdcd1a46077c69081d71a1a03e46d98d1b2bf2342c04481611a2201a40e386fb2046343c7fd8712abf312f425a8d252bee34727fdc1611a220b3c7fd4db383ae342c0448d0d01f2077c69081db1a1246e46e68d2302c234440e384b90a16375c6d98f611a2a1bec81195daabef0f7c88455db84c6343a7fdc2631a2937366e68fcf81f234326e6cffb1a3610cc6e68fcf20493fee7ac8d1d03be3484aed80e92bee3fecaec55f7838e1bd43fd81d71a16145c2a255f5a3f60a52af9c48309d1576e0ef8d210972346c25a95aaa1b30a54237837521b144a621c84331a32346c2f18f3c91c703fc6864161a2521c7c1dd81c703b6075c6e68d092372346caed81611a4a238c4554dcd838e076c0eb81df1a1246e46e68d20a253071c37a87412252315c12d8d0d1a2e34541e080ff03d1577e16895dea25344a4691825d04b2345468795f181f6408a894d1291a2a0954687803f2bdf36d4686512981d203ec89490251a3210ccaf6d0491a3557ae0eb8d0aabd3096468755e7abba3422af2c4bb096e56ac68d44198a161062aedcd0d03ae077c6858d210112576c92ec4bd04be096c6918d151a2e0b4433580ff078249743be82feabc7178c8f455e1a046343aaefc66b05fd57760ac8174abb7076c0ba55d9a0923462640c85d100e001c640464f80e6233c07691bd05d20b7c6898d111a2a022c0f9824301f6193c93955c785ae12a432948e383fa344c0fa8d0f005a009cae385e30bc2238c68d55c7806a43d4ae38d1aabaf076c0b555d5919e030c165810f207e20f426284bf1a36349468e85ad04b6315c12a95931a1d574e12a8d0eaba312b401f843b2b1a1bfc3ec80fd0ce6138aaa4c0fd2a9135e626a825f04ba09642e88c571a2e34546bc8d0f007e572468d84312b1a1bd437d900d0f521c7c3a395d109a2343469081cd2b31574668a82eb0cca184c8d78d131e324aac1a88d1d29221824038850b1fc2348468581d902220b8aae4c03f0ba2135426784212b92346430984372b1a1bd480687a7235e344c9558d1d1baa573e25583d10899573633486711a46572e12e8d14ab930bac2678664a1f3096c12f8d150c1a348a393cd0d03961c9c68890610eb23d840b1850b2b1141860f788eb047e0b3c2d88d150f2f099c69147279a1a072c174825b04be345469183c1119e4184690850b02c61c9c3cb90f8801b00347e454a38bf64a8455e5085887240ce21383d71a31090e46785b10b5e346c8428d24801f003400782429f77022c0f99272903b19c4819460986be34222f0c08b0bc6346c03585d11a4603bc06c80d501ae03442f08c57021a56e468f8d0d1a2a12b433b82cd053256847dd45e183e208242f18d1b0ba2348c2d580ef01b200fc2198079225e1bd437b86fd1a3a40342f0874d0efa34541668299235e085c17e8613294619dc1ec8d1f090611a22f0c10f1a3e178425684b11a36178c69245e19a1a043c68f80ef01aa00fc2d5808b173e182468d90e7103a0b5469285db0bc2570c68495c78a1657163698d20ab870d7c0b5812f281920760328849100e34240e48d0b06be46a2304c10f1a3e036401f85d71a4610ecac685ab04121bd437e8fdb103a570468885e30bae3494691843b0cd2182482494a2ab8307c4169823cab533f3403c5031821e347cae0810b18ae043c68f8d0d2b52344406c80d7173e40c468d95c304a60d641b093a0a06334340858c570396022c032810f1a3e03bc21890310a1641c469086f5100e0b54ad355c3806a036421355c1895612b468e918b1a3556a604582d3109212bc25895a8ab7f142cac855bd8866348a7a1c4af1e8556ee3098294ab7301b408580ecab6f0d441af8fe11a11402e0778d211a1a345c0e695b7085a10c42198d191a3e348c08784e707fa34542ce83c11a1e07a48059022ab6f348468681cd1fb64ad41a8806501de0d7c68890250df61bfc3a387d92b6e201c007823aab6f073407780d901aa034c8218d1f1f722112adac19f032951f60878d1f01de34648ed947d086e1bfcad9c7d909b956c668a8075022203bc6da9023000e343cac5927304b23442ad7c433082e415682a9024ab5b199412c86130ebd4ad60b88c57018a03342548351256a347c25684ab0962346c68e8d252092462c68c85ab0bc651f4ad68d10a56b05c462b80c5019a12a41ae8d1b097256221aec351173e412470f841f1a3216ac35a83e300820d7495a8d10ab5b3f3412055ab9eb23472821c2cf05a634548218d12ab533484ad3c6d31a4956961ef8f38ab471c44ad0c1cb2b29567e1af8d10ab2f565c690559b811a10bc69182671a2a563c6868101095a01acacd558f859e563aacec2cf095a01ac08184d10996348468e808d1a1a566e0e688070e82345caccc3c103d1565e285959582e23422ac9c03f225d56460b58d0891c7433c4714f6d89723db4690558f84be3442ac6c0fd00f14106081867709c5210e2d683d30c2a210c82087bf0a16401468491ad086655c21f2c4c907c9369e0458da6ab170734ac4c55b1a41561ea3d87471f7e0784684819f2b0a022c0448d131a1604b48f55585900e217437a80071b69560e120885b1fb6000c6404017802e3fb2ac0c60d1a4655dcabfc26518ad55de08182d726a710c4470529989064d4a7b6c4b3095a347468f809520c1193e2d78d9b0eba) (ReplayFast.packedGroup 6 0x7c228844f07a211c42e34f638952044c01884cf09a2132c68d8d211a3a145c0c383d31ec54a1622883d32509512623784690a6a14aa942d0f51a3540e631190138d9a1a72421c025005605840778db301da131468f46e590021512195c033096212ec68f8f391a35059e0b3832a8bbb12ec87c8c57207610c412e86e50b5a348a195c131025e00c45cf82530656346c1c0c5dd0bca1a72195cb9f026204bc01882530bb634942d5812d1a16033420483810c4a315c421832b03a2348426484c31a3a347c942903a908712ec08980311b6603ec68f8d15097e130c12e8d1d1a42348c1e985170866105c42187ab1a261cb43de81871ec71144393c3752b750cae5cf85db0c4a315c69284bb00d616ac044832a8c4b349425d806b08120224b01825f1a1a345468b8d2303920f0407f87150efa577a1c0cb9f026204bc01882530bb63494012802b02c203b41c08c5721f2043468f4381805600940b080ed01de2e7c098812f0062094c2ed8d25097601ac2d5812d1a160224066957906571b947f38433007e56d2066c2cb065640e469280310702033432b82528403347c0868c5708664092066c32906a240e46928f631a360cac3098381019a032c06181130066007c5cf82011a2a0b3468986250c4e0d7c1b0869d1a3a342468b813507a6342c8098c5704be095c68792b72b6e1c843de8727080611348ed8d1ea0273f248098f61007e1bec687902504b256f2100c25b040140e67b18d1b0702033406182d11a2a40e468e83d304b6097462b8d230b5a56ba942cd1b04a609542d5960304ba343c62b95931a4540e61688d151ec60cac1c082cb006240e4129825d276540e619582d51a2618a41688d150702030c5cf835106520d7c1b0869d1a1204d4685825504b6343caa68c569ec70e04a248d2500560b2c0b08f631a3a131c195838100622e7c16a95fb1a2618a481c82530bca570c0ba50399ec634742638381173e0ca41b0824f27413d8e1c080cb0186044c7b1835106be4a1468494491a4a0b541688d131a2a4794687825b18ae00fc81c8fc8a89300cc2f190f4a50b0ecc7b1c44306560e041658033003e00ac018816104a622ac89385d71a4a21cc31b8d2305a23454ab7883d04aa096c68f8d0f18ae10ec01f90950b8f101468c432b87020b2c0898025005605841958d2505aa0b446898d1523263df41c583750552342c687825d0616096c69180ed18ae575401f8d1f08765744ac68d1b0dea1334263872b1a42061c68e41659ec60592195c3810596044c018832b098a133c26884cb1a3e346c6908d1d0b8e094c1a885e1250a342428590a11ec73d8ca48528580620e0416585c706be094a2f0c4312b36315a2e3c66106570e041658025005600c40b080ed06560a5468982cd1a2a19942f095d2865700ac1658025070200cc00f8b9f0656171c33285db8bb651222e3c03306ea0e041658113006204c427b81351a1211bc6858d1d0b8e16ac2f18d1b108257122e3c3b304a50e0606182cb022600cc00f80250056058468882d7059e0b4c6928d151a26584c68f96152b72315ca40837506560e2c1c08d0b2bda4a1468786d30cca00fc69086cf0b8e13dc2378d1d2046513c0c345c78b5603340618b9f0d3a17642e38d1b1a4610c489791631a3a11c492655ed9a220b5c69295c51a220b4c68982d71a4a189c68e861329020e2c68583752c2a0094b098d1f019a044c28b81870e661f04228844f07a657b48ed54819a220b3c68a816100560b2cb0a95b918ae009468680ed2c26347c1698d1305ae349406680c3006600c45cf82951efe0c341de83290da6584432b8d21026243d468494811a35585668882d71a4a132c68e84d11a420b4c68980cd01960b2c08980310cba0a541ba838b1a16145c0c38733100a1512b09c2d71a4a05842629042ac231b3c312869cac1f1b54348862aac0f00d42114f43839a3d0aae3c5af05ae08f43ae87a52b8d564601881612b2216acb0382491a21581eb028db303da00b40b082d72c0e022c0468d131a3a0b6c0fb84c71a1e56e462b960d847a582e7ed96098dea408ab03c2d7096236cc0f6885cac0b072c68651b980ce01a4acf8d08a25334340778d1500ea044468b81cb06a205841e083b323723f247b086fb204a408c89495b59a1e096469151b98396044c00291b92b6a01daaf3c0750403579c1758161173e0d7c36795c30402176c12955a184ba348aacbc4bb0b76105a3cbc4cf02c20b84adc88cf0f2d00564678d22801b34440f78d1b1fda1d643ae8fc71ec21ecc00a95971a22346c0f78fed0eb23d843ab84bb05ae01a4686855b1a3e36cc0b895a11a2e342438883530019005625d82d70b7601a4686841b00220054b028d210ab6347c6d995a10e2958166eb9594a0230b84808560384ce096c2f54fd3877e36cc68681cd1fa65522a11c2d528455806afe95ff84ba3442afec5bb2b4d57ee0b082cb05a256e468a55eb9eb2346a830c6db108936ce0808d0c93df10a48654161abd627bc68a8db318ae058468880e904c2345c68781ef03b634241a9823f20c216ac2128d1aabd7058468887591ec257ec6848d17217657aaafdcdb32ae127be68680ff02c234440ed81d71a1246e468b83c113dd57e625c95f91a353fee1a98d169b67058468881db03ae34246858db31ec242ec68b4dcd8082))))) (q (q (q (ReplayFast.packedGroup 6 0xa46007841884030094015816101de36cc07684c31a3d003e09b8d0b0a7e08041a88031001e34441748253173e04d409985db248108060078d1105d2005c68481d302ce346c28581371a1604d409980cd022600c45cf90a10e521ecc1009009011602340088d131a3a106c1c585ab2326094c31483610d3908060b38d1b11c6210c1008d151a4a16b4ad0400f8bba0a4468a81671a36172469285bb05be005c68481d30a1603340898201001e40222eec0171ff634222e4c2911a2a005c68481d302ce346c28580cd02260b844218ff3065704dc68580330062022c0468d13065634722e3c62729b50a4647180171a12074c0b38d1b0a1604dc68580cd006600c414085bb1a4a0a44045808d1a263474173832b8996189c14a819308dd0a4600b8d09019a074c0b38d1b0a16044c7f94281a27a526c20d4137826e0cac69280171a1202240b38d1b019a0094015816105c2210c14080ed021e347c25691f52b890a061958d25002e34240e7808902ce346c03380cd0952132c26884c50e2e34746908d1f0f660f4c28585e1082904de00b8d09026e34447fd8d15050204dc68881671a36005c68482911eda315c4198d0c85233454471829085030a04195c1371a22005c68481cf02ce346c06685bb0976171c19543819b661dda195c1671a3604dc68885bb002e34241958ffb04010cae00b8d09026e34447fd832a8403059c68d80171a12044c012802b02c203bc6d980ed1a3e130c25f8d21214e347209bc1671a36005c6848113004a00ac0188161026e08040778db311c6347c68a82dd207e40448318253097e3494690835104ba347469185ad214d080617483811a4a022400b8d09039e0334033813704021c4c7b081671a36044c018825306a217748508419ab12347a1c0c089002e34240e780cd00ce04dc10087131ec2044c01882eb04a60d447e4420182ce346c00b8d09004a00ac0188161095212ec25c84ad1a4a348468f82eb20c6094c076810d2252315a09bc17705d20e0400b8d09039e02240b38d1b00ce03341008d25026e189425d825918ae201cb048d0e8403106468f817705d20e0400b8d09039e02240b38d1b00ce0334012802b02c217442628d2301da080437a88070972571220cc17705d20e042d580171a12073c04481671a36019c06684ad0bba1c5c69287b30ba2348c21784192b890e060b3801711c6210c68a825d026d0cae0b38d1b09760a4600b8d090112073c08980cd1fdd04dea2c95350bce1a5c09b4167802e34240338167173e0cac1488d110702342c0e780cd0112175c69185e31a4a09342f285ab004a00ac0b0956f0b91193e2608d1e8b931b5432984cd0f4a03b40778716870304cc09a83808523005c6848ffb0521171e16f82e51a2a344c4718da682cf12a40b3432b8066108a148c167099a348400b8d090952074c2608d1f1b66044c06684c71a3a02347f7413180f2001c11d4017802e04c4140c2ed1a4904c600b8131030f0b7c68a4131802e04c41748d1082cf00cc20f4131abca01a44718187002e04b46858089026204bc06680330e2a3f1c47180eb01ae0b941488d131a4607cc1408fed18ae059c68d4187825a55ea0b3c161173e193c6918f5f084d005e68685c71a4a0cac0968d0b039217240c38d1d0b8e3494015802502c2005c07680ef02ce34440348089019a044c01980310e261c547f188031b4e1954689861321b117262e48d1b030e194668e85ab231517260c38d1d0b8e3494015802502c2005c07680ef02ce3444034812d1a16022409880cd006616ec25d8d0d03921c5432888032892184c32a41878b8e3494015802502c2005c07680ef02ce3444034812d1a1602240668113006212dc2e48d1b0b7634340e487130e2a19446d38fe31006348468981870e4e19522e4c5c71a4a00ac0128161002e03b407781671a2201a40968d0b026204bc0668033173e109c2d586b10d3a1724691956f2af248a2328d5732965171e015802502c2005c07680ef02ce3444034812d1a160224098812f019a044c0198031173e1b3c369869d1a4207442e38d1d096a145c38987171fc61f040c383750ca20a546898da70b561992328c6130af24a122e3c6232891005e0b38d111ec6005c68981f3095201a40968d0b011204c40ac80cd022605843728d1b099a131c2678d210a62347469281d10a2e185438a87170ca21cc43b28fc70f8241142e3917714523ffc5b446e5aae2347c0b38d111ec6005c68984a900d204b46858089019a520469284d10996348468e81d10a2e1b94389548183e612a40968d0b019a3fb42dd875d1b4e1ecc0e894811a420f4c2648d1caae33d8c00b8d13095203640b38d11025a342c066802b098243142618d1b1a4a34842dd81d11b4d3d8e0b388431ec6513e7e78c569ec7349468680ff1a2a36cc68f84c104c200346874017825a342cabc84a902ce3444034812d1a16022406687130e2a1c4438b8fe31f8e40143e08f631a4a513c26384bf1a36347c2dd8017290320c4ab8544f825a342c04480cd0952059c68880690e263f8c38b87c11ec634943889005022600c468e8651052a0dd40c38d21099a346c2dd83d32ae6105a328cd1d1a4a12a404480cd00d21c5c3e08711200a1c54401861310e6171c28b8d21099a130c68d8d1f0b760f4c328841709b211322e3c4a90066) (ReplayFast.packedGroup 6 0x1ee16b88cf001a315c0b080eb09520bfc2a38d1b107a13342638d1f1a423474334843b00f6571c0e881f31a16344c1c591e503de343a2a3c4330dbd0bfe006944e8487233c0068c5702c2003c1708d1f01da36cc21d84cf0996346c0fecd1d206a1ecc37f800d0ee9061e1688710801b18a469188cf02c207f468a81871b66347cab681fd1a2a0984687825b02c218a469188cf00da061c6d98d1f001e0034692418783fa34541308d0f04b634440f7810b0c52348c467806d001205840c395b909520bfc065961305ae347c69287970bca13441218d1b1a3a348421783d3082e1ebc3d888011f8e08fc1a895bf0a8d0bfe3148d23119e05840fe8d15030e56e4254825b1a22343403682ff1a4a003c3cb84d11a3e346c690842f0b620734a5942ff8c52348c467816103fa34540c395b90952096c688806904c2343c68685af24da1d5cad18d231a2216bc321808d1256347426385ea830f061c0fec1fd1a3e04343148d23119e01b40b082ff203e3492180c2ed01d90bfe0fe8d1f0c52348c686866b05a2156c6908d17039a0bfc3bd862483fb34342ee8d111a2e0f040b88d09039607f43728d1a83fb18a4691867711c634340f487450e921c8c3be94b90602577c68982971a4a07f478f91a12b6e342a372cd0d02e234240e58d170782238c3148d23085e12b40f493e7208117762ee959485ff238c17f8d0c8bbb0b3c47186291a4634340e585dd1a3612b421794e08bbb34340e582cf00d218a4691867711c61b9438987150efa0bfe2ee82fe8e2712acad546e5811a56aa314cd0d02e234240e5826704be099468a8d111a1e345cac7835311d61d643a3862591c656622f2c4cb05c256e22f0c4ad0852422a098cd1b1a2204c468781ef2b3a34947f687570ef2343489585dd8782345a098c2cf00d636cc254800902c2560469284cb09a23474690808d07a6178444294b30e2a201c38885b11f8e1bd48028d23082a56fc1a881312afd176e69284cb1a3a134469085e107a602340358db3095200240b081fd1a260b344428711200a1054adf850b0c11175668a867711c6133c2638d251a3a17540fa81fd1a1e1d8468945d5898e347404684cd1a42133c69288e30012094c2e585c918ae343492e86088b9310ec2e445cb83a618222e4c065011a0b44254881d1f6e476c01c83d71eb5005612a8d0f007e005426784c71a4a347412e8d23087619a484a841995aa346200ac38104ba00521c0c161207e0954687803f1a1a043c68f80ef00120e0478c825d2bce344c8278d231a4a40c437f843b2b9a34243ec8845225a34821c0d5a10c1203bc0878d1f0876095468790250dea1c7c1a890311fc2344c68581fd061646821b0c5730b4d0cae01f82d111c6238403c8d110dea01c4806816105a246bc4708d1305c63442100d2ab011a34720b3cd1702ce345469184c50402034406980d7021a343462b832b1a220e04689836108320734ae244198782238c20c8d19008242c46da4419859e238c1a890f71a1e07dc03283c10012017c9fd80371a3a0f5c0468d1b09663ef414b83b305190d8668a8d171a1a315c68883611a1200240b0816a8703059c68a8d171a460804686810d18ae13141958d1106c23424004816107020d440b5438182ce34541e0904510a21d643ca86d706e10d861a988328657345468683c101ae238c2e882590cca184c3af8f1922521822100c2011a2d0a461eb9108840313142748d1502c2156c6908d0d2bf207341e082911a2208042d5832b05da199448a80ec865701b40378c570eb63422148cd1511c6058403882eb0ba20b8cad642018782238c0b08069059e3eecac38d1318ae024c173806d01d9059e69184c502c22e7c08782010b56099c2e885cf18ae344468d806509d2157468b855b1a423434afc81cd01f23af468c8483298e34740b3808d1a12561403790428403345c0b08d23098a043c12e8d1122322e7c27486370ab638e46908d0d039a099c62b81671a1201bc48a800e82cf058407c8fbf20860b4c65e8d12822740340b381131a25059e25b95cb03fa0ba4046800905de238c0b382591e320d7c8dc8d09100e073c68591eb07164684ab582950c720b220b3c08d02c22e7c2eb85cb0baa346c03588072b86581468441138c2a044cae541379f62342a089d1af2bd1033621991ac802f07348f9400f821e4042004cb9f0066059c68d81371a1604cc09a8009095212ec25c84b31a4a348468e8525207211ba004c00f1a420e0400b8d092c0a002468881671a36033416f82e505da34546898d25011607cc9b140cd819a0cac0898d24819b0024688820106a2059c68d800f1a4257f40048d11026e342c00b8d0900ce03340188da710ba344c0f7838b2342468c68791e5052e0efc7de8d148403003c69095a7001234440b38d1b019a16ec42d811382ce346c0048d110b76190c0078d21026e342c019808b011a24ac6898d1d09921494237862911dd00261748291001e348410081371a1604d409980171a1203340898031173e002462b8d0d03960d8469285db0656094c1a88fee86c3059c87c8d1a8013059c68d80171a120a440078d2104020334089803106c25814004436182ce346c218800f1a4204dc6858033011a000c68e80790992149423386ff08e256ca004c0671fde1c5c82d83510f66002412985ab1061)) (q (ReplayFast.packedGroup 6 0x3462b88e300ca3202098c0712bd5048e03d800902c2048a038c00902c201c403d8123a56a05aa089c4bf2be501c60388d1f0226562c6864113807234440388d1f00fe0054167800d18ae238c004816100f605ac1a8958280ff16ec2d881671a4901ee684800d2bb901c6204801500723444167800d18ae238c0b09577026210c42568d250dbe16ac03d8d1301260b9c076806f1a1201fc100807080f700e4688800d18ae0054abb8d25081204c4176807b00fe342487480912af501fe0e995c480f700e4688808b095a003462b8431002a0b3c471807180ca01fa01cc2e900e2058401c8d1f1fea3474089807b1a35044e01c8d1f00e2058426080ed005e233c69185d7220101ee01c8d1f00e2058403d8d2109860b8c0768d13119e059c6928615119e059c6928d23098600540068c571fba0cacaf4407b8072347c00a800d18ae01ec2198d2302ce349444282d111c6003462b806522761bd412c95e080f700e468f8071002a238c03d8d2302ce3494168800d18ae044c823407b87a60054471800d18ae058446780ed098a349482a80cc807301c400a82ef001a315c0b0807b1a46233c21d80ed0072175468d860d1a4a176c26884cb04a6348468e83510b9618242858165292200143d986ff042900e60068c571a460054471800902c2048c68d85e3099a131c6928d211a3a093c124816b00721722091c5ab001a315c21d801511c6183469284cb03f901ee03d8d1b002a0bbc0068c57207635e4692407b802a238c0068c5700ca175c12c91a71a1e348401f84af00f63494b0382d104a6172c8c58d1d011a3f9a03dc015001a315c12c95c91a1d00e60e98d08802b048c68f8d1500f601cc01c80151a460584131825d1a1e344410b86f51fb657049368d131a4a133c3864217801a315c6d990228247345403d807300720054691800d18ae05840b384c11a4a1c3468982d504ba34440f98263047a343c7ed803f042d01ee00a8d232bfe01ec0918d1b001a315c1218d1d2be634642168d1b002a348c091807b04863474af98d19079e059c1408d248487003462b8fcf04850a064c795da8487023400a807b02ce349416b8d1b097600e40068c570012058436f8fdd1a4234340e6885b05020d44adf407b9a3600e468f807b1a3a003462b90350f661bfc2188db3204901ee68d8d1f095a003462b84311b66048c01c8161012a40fc688824300f6510c689407b8072003462b816105b61c34188806f0552342468b8d0f06a601ea121c12302c2025481f8d111a3600e41218d2505c203b401382ff1a26189c1d5829485ff12b40068c57086236cca21424385ae090a091cd1b007200540914243801a315c6d993528247348c0068c5704c609746878d11007e048c692926d1fb6085e37a95ee842b10c4ac64123801a315c01f800902c2059c2688d1f1a4236cc87384312b7e0d4403d4039802a348c0068c570012058401c8d1104c6345c687803f04860bfc68d85bb0b7a16dc1c08d2502ce438c68f82971b6610c42569601042e563469086f50dee1ea47ed87a70e9a085419984190996347404683d329224434283850b2b7e1c643438351104a048c8228450883316ec69282e10b5605845cf86650c2618e484c86cb0556344a17fc5ab05fe387c68f42ff801a315c00a8d2304c6343c01f85ab05fe12a426384cf1a3a349420c85dd89aa10dc6ea909507a2563432286f50f4e113217fc5ab02c20b7c0e84243802a00e468885ab02c20bfc18382431a3e0e0468d81d1001a315c03284a9099a131c2678d211a3a349404682d71fa50e0600a80391a220c1c1218d1f077e003462b8d2304c6343c01f84312c02563469086fb0e8e552468642ff8d921b140068c57002a348c1318d0f007e345c01c8d1105fe03ac25482431a3e36cc1888297058e09d41c08d1b0b7616f42db84312c023494ac682171a42132c37a86f71a3a1ea43d3874d011a0f4ca488215221a141c28583330e321a1c412812308a34ed428b84508703347c6d9800d18ae00fc2678d2505ae131c68e808d099a3484254800d18ae01944428fe685ff1b2436280151a46098c0b082ff1a3601cc38682c721f90bfe2ae8d1f0d921b140068c57002a348c1318d0f007e00e468885ab02c216ec21896011a4a563469090e30dea0b1c3d4870d255601bc68e8d090a16524210bc1ef007e563410b82c38ea21bf20e8c07303a203b2121c5ab02c2059c69285bb1a36130441e81d1805e109a01cd5a1002b003462b8161119e00e42d581d11a2201c41c082551a1e005468d85ad1a4a003c2ee4015801a315c00a864e83a300e446781610b5e16c46928d1b05c20b0a01cc039001a01bc0ba407baa6e00fcad440398486349446781610072344403d82df01d900e60e882431a4a233c0068c5702c240fc01c8d1b08660bfc68f84bf1a3a0f4c06687b30dfe0954687803f00f90bfe6d985e52ba500e616e88cf0012058441e84cd083a347c69082ff00723d6c128959085ff003462b82dd119e058441e8d1f087619a4ac686ff0fb2211468641d1919e003462b816103a234441c082dd04aa343c17f85e51a3620f400a8d1e8bcb003462b803f225e347425f85ddaba2347a0e8c2431a4a003462b816105ae01ec3868d13289e366c7ed86f503a2346c25d854683a3003462b9085001a315c03c80412065) (q (ReplayFast.packedGroup 6 0x42163cc8f68a0e7158c9de435d8d921b1c1ae506383b2066215dd25307420acc15d91b1230e43827fcc857202d251e63e8ff9128d416632b9126a0ab0074a6b504d811e0afa823c0330046055a822c17d09de3e667cc94c0a0870504819503b80be41ca4a6c94d06da257a10ec21d044e00da81ccf772ab540d636d8ab6a06749f47cf50318f76281a80fc79b06fd29469758a50995b117465650118d921b1c2d383612941258e54f8963028227c2806c1d7211927764ee8a15159a0d9c530500ba23609a2804cf1904a60baca464fffa49a14a27fec5051ff7484c46d4ff1a4260cf27f7c6950d1e1a6cafa412f825e575a7f3c657239d3f8e3ba852e9fbb1b1431547b98f7210f26b9c1c91ae52c462bc8b10830b07240c24fd3885e48725e5c45917953f3e0e595649f7f022ca774fbd81f640927ddc60f29493ede2589058805316140144fa589664a5a7b6c4732b9d177629c85dc93df12b44f74f6b821e438a7b1c53314c53cf62bc94f896832d04a874f1f80765372786c1a1291d3afe29c914e9d1718d484b419d83aa0672744c1092a3d392635092a29c5312e48fa4de38652503a6eac39928c5373625490ee9b674b6c9874dad86d24d926d3c537261535ee7ac90eb0945278e4f193e5145935e60e581e89ae703cca2d4d618f661bfc827409f8536027a69cc1d7237934961e486ca973f0b5c5cf4d238d264aca690cfa51dc5346e2b185f71a35347e9678f789a3b0e6c40e4d1b9a163de2088c0a9022134662088f8c9a2f342c9344d15848e0d92689c24b049e1992688c1392771343e31f915694774dfc1f787e10f6e3c5251cca39147534362fb856307ea4bcc685d2090fc134262b185f90b7d33be31e839906124bfa65ec1410a0906a60a081a899530ff420180591e9d163e2c7922f11b532066408a05147a0dac4f44c819902294c1b68a8099030d9c1b48af698af021c0328ffc973f12ec2dd8f6a8aa751a42a990de9623195c89386330c7213ea514c12f065d23ae16482bf0726536a471c05d0805236e18b833c910b4c8446546e185d2094a0f9c1f30dc1216e22492490c2d21460be94c0908718dc92f43618c6a0d82419c31b107d0ce6108880b1f4e0ce42c7482da7aa2c0c1f88b22903b0c3c1e547a581e603c465447978396078a3bec5630d561a1a3bdc6b10a9e198436a47778bee378a3bac195033607642944073896e01ca3b2ccef08ea33b23b0c3e3083d1d7e17490d68eb700c401a936b22c2100a3a8c14123551d267208d4b053a3922398cd391c520a747134727896a471238bc1c100aa06fa38ad11d29211c4e0328f0c8e1b09f49af46fd8512291c46692ec8dcb186490583788dbf049c0cb465180aa4bf2327c055017118a61f184228c4b46041a6460d8c620b1c265926280e301c495085db0c0a17fc5b645dba542176c5ba46098a9a50622f2c6372539177634492ac8bb7161495088da8bab00d4146829305ce42d22e5c63905120e4c16345c9a9ca1b2a2dec39d1c120d322dbc3f50b19151e36385a68a0f0e5c1a74451863a054c1a5444f874206fa20cc5a30d8e43ca1c0c39d044a43ca1aec4a709460f642374123824635ec6b082991ae90cce34f9120865710442e243018af215cc30842ff8c7e13a2171c44922963872154c2d31b4d0a0e18b82112a1a09f433c81a506790a060a0927d0a09090e3509472847718f42d34217a21606ea100d3cf02e907f63028592830f18e4144863082cf11748704165821202da0b0c63f1b5904de31e82291db504c607f81868247048c75f829d1d15048e14f829b1d11031e0eb81ba80ff0404876407b872e3e8a039c3d1238101c65888d7323be2c8201cc05927f5005622b800d8c6e449a003c00700f5002618f94a6800f00240b0816b2b3e00e400a8d1b000e0034038807f022101c601c8d15059e003462b80151a3600240b0816b256a0d4400380ef0482560c2a38fdb018e348c37a95b11a1900e600a8d1b001205840b592b506a2001c077800d18ae043c68f843106be344481286f51fb6402cafe911e802b00240b0800d18ae05ac95a800701b2412400a811128fa56aa00ac00902c205ac00380ef01b2034c0068c57173e0d7479c8e1f208615ec35a95c31a21001e0388d1b026e001c2669574800f01c468d80391a22001c684816100e646f468981650dea3f6ca498d16800f04c468f812300e2346c039801500723444167800d18ae00240b0816b06a2059437a8fdb208a08ec1208d13000e16ac049918b084203b468e8d1905ce177469241658262347c0388d1b001a315ca8a95d8826f04c468f812300e2346c00a80391a220b3c0068c5711c604dc68c8041086e3edc416808d0ca104de0388d1b07ae01c468d841f00e2346c2638d1d011a108c2d58164826304c40388d1b00e613040b08167119e0c02098c0711a36003462b801511c604dc2d58f3d1a3201040988ff10f7d04c60388d1b098204dc2d58427079a04c468e8d2502c201cc8de8d130c2a048c826844c826f04c468e8d2500e2346c260816100e607f48de8d130c2a00e468881f30246005416780091b361d5480087bd05060dd42748471089e14540bf813683fb04c468e808d02ca005401c8d11059e238c0988d1d011a003462b8065024601c468d85ab1e7a373468c41658246005401c8d11059e) (ReplayFast.packedGroup 6 0x23bc127825d0c413bfe6d3857d2a4a184403883fd126a0fd471e8d171dfe2a5c0be853b12e93dee63183f51c7a3bfe546817d0dae14ec4bb458189aa26ba2becda70afa3cfc2c08eff0af23cfc32b88ef2766097412788910c5a1b1c1e5875e9dff15e432b88ef27660974127862109f5373e9c287c68c434904740875e8b0315f479f8d172a4a1604308807107fa13bc3108a9716422c6458a882d0d4a158c71e8ec706ee3f2a310c4ef0b02184403883fd126a0fd471e8efb1d8e18841bb817d1b9e3abe36b8b1a9b9f30fc2b18fcb150616e4365861f1e0d18861fa8a9327a24bf22c0c6270c4254942c08b2116322c544168d1b160d1606308807107fa24d41fa8c3f1c7a3bec783858109f63ac42dd8a9302fa2a0c365458187ea30fc4b3817d0b021b2a5f0d3d125212c2e00d92b48cab006c36392b48afb15f46d3893907fa345c0388611126a549430984ef07ea3b1c49d8e3d1dfe111454683770da618cc78385610afe0b547e590f11df616e432a94c4951b0fd454c8a931a362a3232ad32f0ca92a0e36b86db12ee0e6c56049678dae2a622c0d09707421b5c4ba457d8afa0b946d38a83051a080c4b385811a2d259e5f086bf20b11606172828d0b02080c1fe80710c222c2c31586bf29a61b444b34b0b8da658445ef8c4d0a2e314a541cda70c722c2c1cc90591a2e0ff4a92861100e224d41fa8e3d02fa2a5c36d8a82961718e41fe93ff0d1618ac32b865d00e218446268c3f08ee11cc5da8c4f021213a22bec2e50afa1afc31c94d30d623d043688b0b1b4f2bf436b8afa96172c2c68bcb0d18c71b5c5874b0b80e20ff44b3c93b11e6259c57fc6d71605259e1fa893492773c1477f85171c7924d658b89258dae2c522bec2e507fa2494146820504061b4c32b857d2c2124961fe89250d1618ac36986570afb01c43088c4d17be314c61f8517161615f457f4925850e3d94365956b212e1b644b34919817e433402b8360922332a47bd4909a4264bca483c21122d523e629a845d02ce533c29648f3960a4d1c58b48d3803646e4a4c80368c4714cc2a586970d2214a431188a491a3237c6d3862111a1177e00d85de917b545c58248b58296227a457c657291122962a586d4913f006c9e548998a9e437a30cc6b10daa190c1bc86830c31224632b9240910f0e2c0cc488180360554a0247658eca318a435c42d1d5d218e2b492ba83d7127469241e5846218f4a0340e584620b22071c63b01a5038631b80d38a7245d2037c39b079501b631c862c80c707ac06081e4804f10b4739402587e6158c68b401b917a038c069806f00da006c01381750272018c47c890909da13fc3ed87e50f321e241d683ab114a22d4357831b0dce158401288991b9e236c1cd853b07960c24a608379110e0a34492817704fa1a7c0e0893b0d9602ec24890e0804b22f41d688a5075622d418d88f900da01bc0ba8139121213b427f87db0f32039407080d3004a0e5c0a883cb10d60654184888729820de40be827d1232234c49d42a7813a0a9a031c6d700da01bc03188bd02ea04e407280e101a6009448388f3075a0eac8ca889f115e1f6c1b4831b0f3222441cb81510796218c0ca830911020dec1bc817d04fa244449a88d38a9614cc296858788ba4662031c0630b0e1b5c46953398d3e18d43655333895a1052990c51508cd4c3e3228a38a6170e8405a863f059125060e681e2917b22f436c8940918b0fcc7e548bd918a1b5c45e52ff8af2195c47752fd8ac617d42c642839012204c3cc87710f120a0a180c6b10602195c92090ab0be14bee2f68070a5db1abc58452e789961b5295ac81d28d13c268f491a70da93c0e6d58d011e063c22959c3970795420612c953e9fdf18ac31882e729a53f4e1728fee9b5742047e98cf89b3b36ac6ce52a3a2361eb429c876296272c4c5b992e716f936ae6d581a7034234da950c62b1ba9033e25880cea53b36140d38e66a52f1b0c1e55285813a001a93ec40307fe49be31d92aea4c7283c92fc6d71419497636b8b189fe332f40a08ff0a45348a455f86d7158148a636c86db1641148629084c9284101ce3de8072a43b23049dd520b95da1b6c5ba4653a35a55f425882d10ce2194a904c44926654066255847509ba406405151f58892457a8f9c6d715d5476e40788531b6d38a60448e2895a313c456851cf8dae2a6a8e2c69d237313dc8dc51c18a76113a8dcc4f5006d46c636c86d7159546b6258867109c53a061cc83ca9ca33a0473a85bb1ca146ae09592a8a3274aa4aad85a6a2e3126c8995163830e132c8a6514f8ae6428270dc0d501ae152c8694def96c210445bd4de19bc207240e78dee9bc3386c6f0514ba9e2325c0e58c829bd7452c6fb81c91bd5452e0e781cb1c4944f61c9828920bd44be2659486a0530224814512d807e458a895c1d70712553a894c0d701d64662810d0210d7944862fb9338a23f3c1c76386151dfd37d60e681d31be9014603680512a0544760a481baa21b0d7c370510b8a964902876d0ed037544060dd81c50a6e50b242cd02f10b143e601e8db4a1df0e74112834ea1db49bc0ce50e781160b3438845b787ea4bec2db50d98d2a1a642f450b189e205f442d50a79ef21ed421e50a1845208ea6d7c5f90ac636ba84cc08304d1425e1d0839912de1b6c4ce50958ec217c2845c17d22e1)))) (q (q (ReplayFast.packedGroup 6 0x503e1178221006d039631e80e48a9b14cc2a6855e92e313f44b85405919e17cc2d483f91f414ff629986caa7f7007c05d53e78e2e02eca6a462f840a18ba9f2cfe3024e14ba9f1c5230d394f661dc80eca7ab0f5c9a653d18bd617a42669478a79f053c0ba53cb89821d829dcc1df01d94ed636c8aeea75f049c0cd5365a6ca4eae3028300a7331b6456f53878db228129c2c6d912d94dce50c836d15ad4b7696e9016a6cb0eb49a9536382b2144a194c32928b94d4e36b93478db22baa22fc5490a523d8c91e845f08c64bd2997c6630cc203b28b2c4f522c93e2627681411f1111461158450a6531e2c6d6531d89de4f5c80b42438a72090a32dc3fd07d1196632c865b01d9499601f8c7a898f196493284c7224d2f865f09126a5db0c6c924c27d249147ee8fd8292a5cb09f495252df862a1dda924c44909e205f4972851ea397492490b4687a3961a1a96ec17d270d4aee3bd8654a56b202440f93b4a53713c4a8e526b86060c2c0764d838abe530c84647658eca360c239847918c9487e1d680db21bd484e91580ab093248f42a790dea4133ec4a6a51c5875e3fda063c0c7211946f68aa8760a37309acadc826ea12b1a5c34d9094a2eb48f40768109224545ae0eb81bea0bb0c3c82e430186020eac91451618dae20b28adc1070179006e00d91c4a2b3006c8dc421d8036087269cc01b1a71154e00d85528b7b006c2de475b80361d6a898c01b24d53fd600d8ff48073006c01c400f8036003a890c01b282d43c600d915aa0bb006c82e430580360c1286fc01b28d1434600d94a8a19f006c9fd43a780360e9a704c01b1c113e0e00d8f82864f006c1934ff780364ff27dac01b27c53e8600d91609ef7006c8de485580362152780c01b219d3bfe00d90d081db006c0764037803600da77ec31f28ed090e31f82429daf177c8a64eaf8a9645a2740cd0f108600a26d3cabf06da2832631c54b13ee44c42964be19eb217c258cd15911492c46189834a92cf158c35592dc926b09f430c48dda21e14b246bc01b247a003c0374407a98648f2180c301080e235c914854b0036237449a48d78602152c91486d7080e0c0400d88d7126b3afca3384e528d1101ea929229126a259c180854b246a0eb42038afb164220b49228a5b06362c4458b807124822a544488643061e2c74a3385650dca042491d827504fa13ac4da89f717c20afc0bb8a0d04123fda58bd32926e52c461d68a5b06d228341cb881d160e2a5468d8b18880f0c04914854b075a48d449a89670dae2bf44798a5d0636101c0388667152a22441878b1f0aca1b9413e8e81136d101e299854b162249044488643163e101c9cc844309d614a2588c3ad14ba2c6c2b186ad1f9613b45844a9580361deca344a918ac64a6c8cb4a51842205047cf87e10fca203c3c4833d067e1a0c98e49258af2517a45ec6372a091bce8b694c08b130e645884301aa4a48a418085890de62c3c54c83ad14ba2a444db8b17119e01c44928a51042213bc45e4a9195320e6454a492589de1ac41d68be114ba26dc18d892512ee05f4822853f0daa22443218b1f0aca4832492c3ad18c62972379c071119e2a444928601161a13bc1d68a5b1b4e25d40be9045298214fc3ce88910de6159458e4da7875a318c52d4be1872e2c4618483ca95232a443008a968b1348a4180893512ce16245878b11141e2f844db84ef075a297410888dd117b22f4631c01b075e0ec47c18c62917b25dc45e817d11b63e84a604c6380360ebc1d8923d0a7e153c7cc817710a92f861cc83ad14ba2a5679288dd161e2a544bb801b0d820ec41d790451f063ed2588c6a1072e0eb452e8f25136e13bc29c86cb0c6e2c7c2b2827d06360de43ce92ed105516261809229126a259c58886d7161a28342c483ad14b5162627786a906d24f6435e9021109a16248bd4a95816a2a52588c9670d420e5c36b8b0d09de0eb452d831b1e4618dc31f8b1d136a159413e86f30f3a0de254ac01b22a603540749468951f093c79e46f386361aa441543778aca112427783f524124bcc91d87e106ee4b7a35bc449080d0c066d383012a4918860bf81811fb10c0618086210d622a3c49a83f5152a2c3458e8b2109de159436c8abf0de61adc9d7923b04120c4c18b8f6f14191bce22483f50de52a56631801b06020ff4310893507ea2a544678b1308921dec23586730cea199c77e8ed71e02530c0074a9587ea2a54224867f080e19b490f4a958dae2c7a379c6f326f6101a547ca9515222a3c54b8a9909de18049cc4621926a0fd43108b0d163a2c8458c84ef22412a361cd8b0a86030c0454686570af21ac436a81df0a4650b48db80330d3a527c35f862a951b369ca928071126a18841fa8b0d17c22c62310ceaf07ea4bf49e88c628afb00c49d543018afa1a6c34b86930d1a188432b8a8b151a2c442f883e306012a3634985210da9259e4b38a9695174ecc79e8f3f162118866d386212a4924ee0be809d035918862be80710c221a5c1fe86210d8a24d41fa8a831ef618ac58686d312752a0e34994210a42437a310c57d00e2184431084eb07fa24d41fa922915062c8458c86a50ac63f2c1d6831b14b52a0e7578e3d25fa1b5c4088b0f0fc605f42818a8312ee04e40df462195222a34545457d8afa1b043628eff0d6215e432b90590d3a18b479f95352996) (q (ReplayFast.packedGroup 6 0x2b3a44fce09113d3ffe29d9447024e5352675c2010a7a33aa7c0c6b10daa0f2c330830f243d08061cd82009b871dec358854b27de318c0c5908c99d70e6ca26881d017531e618d950a913f4344018889e96db152c91e4b0d856a467245ac391116a50ba283c22b02a6141a580c7df1ef12bee2619464955f0c5451f4841823a2102549d09b04e129662b4920c940315a42248a6a93cf0c6c90649d38d524c924dac6a514b125ce4b9836906d628024b9ca4f06da279a440d12b03ae194e8c883488bff194c115821f0bfd194e1cf9107069e055470445ff873e220470483488bf7040c32945a980b600da149c6810b2107962f989b50b5201c40f289b50b5201c41169403052626d403885a90d4217cc4b985ff0bf63ffc58e89d315f6027435d92291f661a6c34a8699063e47ec2d28b0d1525274e038822d280a0c8c7d992288bff26d492e8293936a01c42d485f3052607961ce81e4852726d42d4807124be181c2ff89b513a626542d4807116ee2c04597809d0be61b645778fb30d320c7c19085a5155e0a4c35d8b0da19a49ba580c6070bfe08b4a0283231f664ed2535c31b25c9296635386a914d5282e3b682a48b5326d42f98b0d16da0c045058b010c7a08a42d483eb14b225cc63c8309245131e61d0863d18f129664da8a59062a0da467546978a661a5a5b6cb0d136a10642f986050c0e17fc5b68a3514f22d1c34f863d04520da418a85a907d633ac4ca853b1f024ed2675c141262131e698582c9015e514a586cb0d136a0eac9be497392e617ec4ba4b0d936a282c63c89b519d62c044da8a93060248a44da8a59062a0da429d84190be60e6c92e85fb1ffe2c74a498dc10736524c29d9311067640cc1f587850efe2c343b687990d2e4de4a4446978d221a5a675cc79136a2c044da8a9314b20da492e85fb12ea48645834a93955e17ec5494a59883229642fd8a5a98f331e44da8a0a98f317fc3038605136a1064675853b18f20da418a8b6d168e1b64577839b29262cbc1f793111b8304e4a2381bf28aa512a63cc5ff0c0e26d463c4ceb8bfe181c4da8ceb06d226545578b4724322d62675c5ff0c0e31e620c8a7896032c042fd8b029617370c63c8ceb086a33da57fd40919c610cc77149ff82fa54324dac9ff026e26d457f89b513fe233c2f98607161608b495786d90ef6195456b4b0b936a181c9b089b50c0e26fc50c841914ce0da45a589ff0be63704585820926461e143bf876d0f3214eca44917c9b8326d430389bf143210645338369169627fc4c0920f04124c8c3c2876d1b822c8c04e82a504fa45f61d58a9e9b831ac44df8a1914ce0824991877f0f321e143b68315169615c434f88cf0be618ec86a85392486503c54f9431280209f41bf917d1b81483e303841914ce28641b48981119e17cc9bb92af0d8e18ec81c90cd079620746d082df03ae1dec07649b5936a483c91454938d3e51a631d8f22936b26d44ff822d241e17cc4ff89b50c0e4ddc957863b26d61b6435d93c7280651a2a47d42d0316152c846546995962bcc866896d013a3d741498a8724df09f46b5525f845a500a907c9b5072e233c5aac3cb061e2a52555c22d24dd26d64da9229136a27fc20c85f30c0e32045aa8aab136a181c9c34aab8c0e27fc2b884190be61b645298315241e082499187870fc62aac7bc9468a41f14ec9bb92af07d61b1c31d9311027206fc0bb912315be01648c484ed1ef2519c91e87db241e2b9a5aad387190215c436c8a5312da0c540a0931115570fac1f79057159526d6555925f0dae2d5455589ff083217cc58e8a5b136a0da4585853b04124c8c3c2877f0eda1e64a4483ab152d522613e950d054a05dc04b94d496ab2aac20c92630dae2d529a3cebf15292d5652d897506d20504a5887870fc646545834aab93fe1a7c4678aab07361dec29d86550d952c2e358869f26ee4abc31d8b0b075652ea585d27d28e20164a234aab8c0e1ac44ff869f08321aec5858953133e2aac1178b55142602fc1f7809d075635f495dd4bb07fd2d56110877b133e28e435885710d3e17cc31d905721aa3c8c1c789f1052609f420f945d04ae334c2198ec2961717cc20c89ff0c0e1aec2b88aab04122c2c99187870fc62d543bd8571119e17cc1f586550b412d563a88f79130d2c2e4ae875107d60fbc82b8a5e9557233c2f992bb255d2a362998fe293ff0c043028607268e0c04303860516862d54303860507562aac30386050832233c3bd8b0b151a27fc5184a8da4322a344c85219a8ea050490c4b0b94ea27fe1cb8b0a93cb4b6c4f2836b13fd29d653a8a30a90f44c42f44aaf955e17fc54b4fff8bfe17ec4da46978d2e152c7ff88a4a9030e84199547d8abe48f43649171058d51ce35386a50db22b7220cc41928e551e62a780eca8e70eb49bec6d90dae4df49145365862e46e636c8a86a1ab0fe482b4419a6ca17cc2b890d5045a106286ad36526a2198c33088cf077603b42f986b3049e49dc2b8869f0766020c8dc8de31c420eb4a0790d5107a0f5ca3385a1285a53b495486bb1b424e1636b9384a8d32aec3038adea8c7523485b865d08cd517e02b805b038951762b8927707ae4d3aa02c63b2809282ea2e85fb1415517650685ff1469516e17391e2a8b314ec7c0544fa2b214a2a21c22d21e55066184806ea82f284c51c84491455) (ReplayFast.packedGroup 6 0x49042ab833310ce2d5241bc98311fa2c9486f84d9021e041ca0142df872e0f2c94683ab075a0ec432988c529260bbc16f8b3b16b6262459385fd0c8a4c9426c83ef027219ec41b850485bf0e5c1e5928d07560eb41d88653118a524c16f82ef1216190c8f491190da619942af80d90d8a3754283822d22ee02dca03813902e617cc63b893509da13fc3f088190dde218c33d84d9166124d64c18b2509b23602485c3ad0756242c276893512be25944cb897b0d5e0c6c9c1493589da0eb41d58397264a04e40a5815309fe1f843ed88190f32218c4998ab114f643c418d83792542506a485cb49164a191420884d91dd2351c77a48c5a7ca23144858b54918b1dec1d88f8f0c861b4c9f7944b09da24d44af896513261abc18d85650c06231249acd3d278a13fc4948aad0fc21f6c18288250f3224d44e8544b968a23f45508a690aca0c1418d86e504fa27027c7c6b12482229429f8f8f09da4f144c98aad14ee41145b14f8f93062d145508a69167e159435793ed1f1d4f9603886111c76512c59d8aa516ae26240be923f27ca2d4aa25d44b0c8a104477b91e91dcd512e5a4933b16dd4a361cb83cb133a2d845a7932509da04e427f87db0f324a32950c397218618f4118834d061a0ccc1ff83d922e24dac7ae92a0a51b2d3c2768b2107560eb455b8a8106360de4357928d04fa2dd44ed93bd861a3752946c56527793376946842919b9502693a937b209537561d5839721860ccc31e8231069a4dac8b88dd4a807398c6c0ce37034636029f7c08f020e19829cdc4371cb93ece7d98a38a6d30b843324fb39f662bd29aec7c9263713641f795009f674c6c4cd8b4d072e2d7c27683cb264a04e427f87db13f2510c7d98799156a29fca60817d0b4a2da2992d42f069e22048038da0a6372c7c5a68b7316262d7c0128b79127e0e5c5aa52c387e64e6c9344a3b89b228ea940c5fd09b248ce1f790a6a3031044853512187761acc29983b30a96229446e84cb08d2318c888c0330329426e35988a4a03f0eec1dc8fab9f06519a56ed1b5226244824d6c6a50d4e2b722e1c5c326f121c6116918122f10d361ce834d10e208c4861834702a626b2794c5711b87183c82b4b118ad2520a569c36d14912b3e1f98d1a8b87170c96c4ac58ac2169a2dec093011e0b1a1a6c2310c7e0d342de869926d116f61188871069a16f434c92528c4b3e7c778813907d61892329d1110ca52af656b8abf15963fa45734a858c7a1a7c94045c38db2170a4fcc22d1eb9202e08b81f282bb05741ab45c3957a1aa4542880b03ca01ec36b922915ae2b7c57784ed13f215a420887e9102a170c1a98512957b1aa4542880b03ca1b5c56b8adf0d7a21344fcc07b045a2bbc2b489f89017202c35481e50dae32045028ad712da1af47d494b0950b47cc0f286d7213527e63ee84ed232a20fc09c8b1090b32b6c567480b8a76202c0a8839f0692500ca178f91038a06fca2f869b0d320c8c70491a902ea041487780bb00f650b422c8f63084a21641f4480b90160da43dd49ed8dae32024d6c3f91c11202e405925f03ca202ca9586a90d7a21344d68a8513f24d2c4f64abb84123b6a4f6c9ed03ca1aa435e884d0f361b5c9e39433150d2ae6a078eda93f30794a9586a90d7a21344d687dd15724a1c4f695410a761aa46e189f895732b6c36b84fd24520fbc5654a858a7647041d08091157607124fcc7dd09da20fc2b48abd26fe2b224d6c6a90d7a04e44268fa70fba48b49f7480b8d5207944d686bd109a202c180931b23e526b629d86a903ca27e4562839f037e05dc55c8ad300521af454289ad109a0c6c80f4ac583ca1aa44fc8ab90d7a21347d393249573466c7948ab915a527e6354813902a23eac4fc4abb812e1f14354863d233602bc114923315762b7c56283ef26b948ce3ee84ed1ef24b0c2b090f1107e06344f64ab9958648cc55c53efa32a27ea35bc3f50d6d27b618a89eca7cb13ac4fb490595ae2c5c5654161920a433c0b053b58ad220ca9bcc6d90dae294a9bbc09d26bb136424049ad950a09f44d649ed863627b2992cad3135a4e8c4fc5311885a339a16ec2dd04a522d618f88b4a43f0eac90f4e818a7a3a028d6c1032359027e078809e8eb700b43ad41e78202079a7d0cfd31f41221e0eb8886a1ab00fc6da4bcb8a6a2f2a7e9c57521a90e1e1c38fd2825f0d6c097530b80d256120bcc08902f140f6167903c8c1b1834316471381f61c4a901c1db2b85480607c92029c934804724475b80421d6a03fc1cd00fd4b9621d952e942f18e450b4fe581f63f92470c2d711c1079e0e681e692e725cca4a48638d56218a957c6d90dae2bac19c93c6a4df1b5c9c34fab862a3eac35e525d9dbe3b9c2148ef2a12b183c9bb4aab8c1e2aaa785c63b0b453c1634990949a0b3c14785842d1a0902ce059921985920b1c907c303052947ee181826aa3eb075c29645a58d3644ac4fb407b80f6183c2b8822d0b4a4abc36286c70c76510c92f8fbb1eba4d741a7869b06420c8c0a990cf27ca51c401783d7259647d440e86618cc2437a8fac60f255e18ec36281391b0614fc36b86d915ce4d8457991f51595434681b947080f747ec35a831d049e0d94868816f00f547ee868919d872e45f65eb8b54a1a31b5c0f286d915d62bcc84dcad715be13b491f830095a33e0c2af4acf95a2))) (q (ReplayFast.packedGroup 6 0xc7c70485d5111d086610c8caa9333039c06a831092cf0c4499848a389e2259a447c69910823822435c4651519210622d90e090730fd45a747918c8a29623a7c3f107e626e23a4c2730bae09a232dc1531c11196616b85bb216516be73e84311ce90e5e8c590f510e50dbe24f918b1615034e019840280fb01f41b7839701a60d3a03ec15100f90dbe03e815106dd141e266855e883b174413443739eb247a443940e38e92331a03ec39700fa3b14071807c85bf0b7c2d785b11dd10b7e75085ad1d5501f6959850705be52745eb8f6f1c120c8419186991eba01f41878309060e50d4230841d0cb209bc129830101c20dcca6181df1616157c7ac85e30d8a449a32cc07d0a0e0b7c7b7832306423d7418494351d6611861b090cf216d10761fe90cf21c10b7e1cb82df07950dce2bf82e90dc203b432c841d08c2179c85a86930cb50b7e116830704aa0c3c41c821f0a0e01f41cb86a101c20dbc1fe814b068605bc1d68bd7113e0c042ef83bf0e9e01c416f8b0b1eb2469c8f48fdd0abd0b7e2ef900709d2387c2ad855d298613142308d0511a61b7c319837323ca0dd43c882df19f2324c67f8d07194616ec4204791885a39d471f88a31b1d1d3e2ef8cc90d261d3c5858f590bb2107431983a723c91d3e27494c3107a13142f547499d4210c4752473185ce0a32329c56927210dce7388e3d1b16228c678436f872e36d216fccd128de332a10cd39b1cc503067688ecf085a336a03ec21901820e5c03e949d1ede09bc5eb832106e501f603e839707960c1c40e85890d4208b41d68bd706022d541d8921f18b6153c2af853905be4e7c5a642df96260b7c36b8b5d16e22ddc4168d1a85bf2d7c5b9802516f10b0e4358cc481830e5c41c8f6f0d2a52745eb8f5d00fa141c44f83cb0b12207469088811d66183c06085a521be153c36a91e905861b5c4cc8b1d16ba2acc4eb8b7716ce2ccc208817d013a3502161c07d077e0cc469b8fb284f718f4667423182de0d9210dc5d30ec101f603e8219872e3b14071c39701a709841e5407d85be0e5c0698f6f21e60c8403e807b04e609bc1838252818318ec1fc927880fb0b7c3298585072e034c1a7815302723dbc34c86951eba43cc1df83310796038c0978387225608c4447807b04ba20746a4921f28ce153c2af86d50d8a47a493c83eb1a8a01f48a580c10432086c1a98c83190a316464581a3008a0a746ed421b86de421c3c88c8b20fa327210ccc991976420c64340c1993632e203ec0c1043609ec01f81ef00fa0b0c10c427b8e620d4c6f68ddf114634aa10dcde104f600fc03e86f70df61d343a3821b1b2e1d2213dce411c4e228c6ae40c184f6357c01f81ef04321d343a786f70182413a6afc73106a637ec2188df88e630dbc84387951abe1bec852427b9bc238a401f874f0432086c13d87490e62228c6b1474f8e9e1d343a386f71b2e36026a4c55b22321b526a2c1e51b6e21343cd87dd0a0a1b5c5338a9f1302214459e40d3845a034a66cc6a120a60c7c00d4aff8dae297a17dc0fb059e0bec3bc86f90eae4742069c22504560b7c1cb86a10796401c12a8db51ee60d0c57f83fd217e034c29c849318af1b442af4aff872e36d40b783cb060e207403d81e50ca61a841d6830117ae0ec490f84a90a9e316c5858f5923d2336488f8aff1b1210dc6fa8c571d960b4c75c4c5b9c723e0c320465380f618421b9cb550dc10b7e1cb82df069e05cc1cb82df21e63dbc1908d4904e609bc183919d04a50b7e11683970456087c11283cb04c209547b98397077e0b7c6da881d016e0cc41b987950df61e4c3a28d4902de3b3403883ab0762194c62d90a51a8a35a469890831ae93b361cb8db502962074766802f16a93b367ad921e999333242f64d4985be20e49598d378a0e3dbc1908307061e099c12e8309051e02dc1df833106e61e5437d87930e8a3dbc7ae8397110204bc62d8d49214a00fc69b8d5d1abe420c6954eb38c220e5c879917c999f0d3c0a98f5d0d420d3407282c10172035cafa4cc987c63d6c3b04cc59992333264dcccf1936331462f9135194d38a674284311d0d37568829222999333242148cca9b6b0d24097817490d721ac21b84311d5921ae4358eb2999f317c66680f71912326c6658e29199d365e07c81e896172c2c7814d4986e61e443ca8fdb0df636d482790a50186352469492b91a9536068528dd498b7452c1b987910e3e360462d80f303d136266c484370876362a6c4cd9708723622762c173069d316e62c8c5f2176316a66cccff19b218546834dd59aaa10c46a94d81990a329c85d8c9690730e5c41c4d6ba14a431c0034aff9e263b3430a8f10926b2bfc49a4d21903a02da66ecd2119ba4a9c6714d3d83de40f4a93493599ce3bcc2188ee6921711249b848c5882213641f794f6906f14cc6314231911e0e5c861863d04624a849b58f5d29b60b1a16fc39707960eac16f830112ee2a64a4993bd264a2bf44db8fc102a609f404e888f1ad50b7e1cb83b10756194c1d6928d07962314a4982df0ef620dc9de8fc1243e242c4e38107154a2624593827d240d242e7e08867072e524c1d8865309da242c36993ef001e24d44b2897b1296136413e8ec4926b34f427f87e10fb61f24412879910ce003ca338935153a2aa426c83ef274924d630c827d134e21444e5490b872e) (q (ReplayFast.packedGroup 6 0x45b478d401b834a231462c86b3063a052c0a9807b00fa1a849dd85df0036091c1184c59918a069403e88e98a9614cc6a2852b0d2623a2497c92f060120e641c8b3696bb2dac4ce8b3713b62adc04e817d1a7d231603d81a502a6052c46293af29fe0c041fe892f96ce01c43088d8b1a7638f40d18e70918b316464c936b16b9069649788c52242231418e8451098e43bc05f91790349231603d892f118a32b48778d50995b08b48bc834f0d361a5434c83230d8e1b242d38fe307b211a49c092e6918b43bc462892f995a114469b90ef195a131c4978451017e069603d83fd060218440388b671a76374471e81a51b1532b665690ef00f635461808b6707fa184403882531ba2362c69d81a71ce134ee4cb8989130600944c94cada1de01f435085730c6a31646da9178993718c4315865f23c523a6299854b1b0522b649f886f1172222c47488ad1239231603e807b04db231436d826c993331645b8d46307b242da545c9c1164a02744c149f99aa2368c003496789e23f2a462c9b312de29545668ae115122ba49768af4911f427443048818db62bc2136cb7d166e2a045b089db133a2dac9768ab684a74c548ad87ad017a02fc13680d70042094a06dc0db006d196e5788acd15c22b0457488c515b1070e0e1888e8aab008c010865f0cba0a342338630898f075c0cc40e593b61b6c4d9407b80fa01ec1c08225073a170c31c8d3b01ca195c1a390ef098e42d432d44c780f60e74112807d0702170c31c80e520b21ac432b88af1a76220479e93b3098e2a2c5b892f90616155481f488180f601f41c085c30c7203942bc86b10cae220412e8be0910301ec112807d0702170c31c80e5073a43bc32b9509050a22bc16488810c9e227e06a83bc910301ec03e83810b8618e41ce86a1075115562aa924081cb01ec1ce8225068e0c8487780e5070218440b982dc87c7285c02a85ca840f1b6447240e580f601f41c085c30c7234ec62c80e507f20fec704947681cb01ec112807d0702170c31c8c591a760e741f1805d1eba0d1c34d83210646402423090cf04ea21cc32e925f01ca49ac1038555110214c2103c6d71bc245b410340e5873a089480580e487c743bc03d42078db22af203dc3e3040e326403d420787c608b44b38207113e510c36486c7063a441c7ae917313f2169c2ba8d8125d201540b280b7093e036496a49f987c608b444f9173040e259c7ae831d02960fe402e910700fa1a844fc86b30d3a360427c496787c608b444f917328861b1c03e89670b4e11440a589f9918243c24b3c89f0d660f8c1169173063a1a84868420787c608b444f917328861b1c18e91071eba01f43508a1f18b215cc49783f90d66017434e94010baa091c6c4820709f2326c48f810f195924be116917318b201747ae814b26d63dfc230489f87c6259c497889e842b00fc10a489f80fa170c1f18c5912ce0fec50f83f91c1245e40a5889f0d9215cc31a86a111f23764367862b0906315a4b3c3e313f2259a6f0c6d70db24de46af8ae712da0c6c7c94ddf8dae1b6423d8aca9bb340dc6ec4db58d361a547f783d90b4a119ca6680e92119259e1f1822d00fa170c62c936b1eee259c1a5805d08c22d76867828d0cbe21ca4b3c07d0b860f8c1168c5926d63ddc2b986a10d361a545ae805d00a6259c64545d58bbe175401b4d97a13203b26bac5df1aea1a7401a8f509b130d940b682689aeb177c01b925b0c5618c432f828c959f05f471f43e3959e186c1f14d0ba6c22b9c9ce8aca87c72b3c1d98acf08a20c7435086b31a16093c03d86570af2499c2f88be107c61b1c44f4d0b9aea2b3c20c807d0dae1b649a98ae715ae2bbc2b193c91a163bc269bcd371b01241636b86d9248a24149a94d75959e35d46c0c3bb0a96426c29983b9228223726bacacf08a234de359831d0d420eec2a5909b246a188c29988dd00364aac10f9450959f01f45678d371eba170c829831f0d4222d463986d70db24d4c56f8ad715de343456545ff8a76152c91a818f0bfe00d401188d2959f01f49a9807d0b86357418086d70db22bbc56f8acf15ad358e1fa95309abf1b5c8dc4d5d8d62195c2bc92411a9215442f883bd1eb20b9449c4d498ebe2242472d4a311c935168c894c328cd34de03e85c30d4234ae1c88d069a4318dc3588657001a3d6449248f98a96188c47c4b1d8a9614cc58e88d29a0f18dc7914c738afe1ac432b83e311de09642f34385a68233c436f4027870a31cc21b802699e3039c1478cf09a0b2c7c57e8449161d33fe30480ec99e3075c1c64cdba316424c3154ccf81d6094a664c10f21f9331635083911c7132ee71c855b090e14a2651c34b06420b7264ecf4b0f5a0dba64dd43706213266116860f256d2c4e5898592991705ac0ba48a99152456429549b9995626e472e488f8646071444781bf017603547d84c83832214dc27a84650a5d3166116836096e302541ef85fe941315fc2eac5d510810d36a2a81c484f72f5c112834d0c7a0b04a3b83210d2a1a6c907827a883b107413942c194120b025b3cb6716e22d12589d1dd16252f5e11591ee85bb09cc16e826e96ef18dc87087310c552dc61f783f316592d9e1f883f316492d761b08635219e3fba58ec53325ed2ace31b8f4a92cf039c06a8966951b18545894a5981ce26644ebc611152526e62168e5e911f) (ReplayFast.packedGroup 6 0x8c2a3881c8a3b28e41b4946a88c7267ca0b930c82a30f8c50f83610b964adc307936b20120eac28e85330a960544029846328ce09a408791988bbf020c90f45cb87c60eac14645c987260a24306457b88ba17940b38287006e456489b91690266404a2aac82f214914767bb936b07fe45644354461942e01642e54451968e2ce42088b0287c7170c1b083eb00360f6c36b8c811b6e21343ee82c18db22b7c7bc8ad6851b18d41b0857326d63ddc1c8865f0aaa0a3423042958582193c06b829487b717cc95b81e4873b2c9404e89c0868b071c1a24391a91a21cc14680eb24c107fe2be81fe870b2a742248aa887031b5c577434f8cae52321a5ca1f05ed0d261dc8f8281cb4f1c072400987c600221a0c57917c10c8e95a9222863b2b3457a844915d10bde32f865d01d90a1602b8b0c84f705f428e426d86fe44fc122c2750487110c85b422b845625f4278897e845713bc2768984843f1b6c52a41db83b629bc3558a7a83b71ab43578b5a82ab271c04e8b2682a70ec40ca41518a66152c1d888dc80f717cc74581e48037006c358807b063e0e4482986a11dfa22d446a8bd71eba50bc01a857b18e633641c2407b8036054403d861b029748d484d901f0cae448203dc1550d42006c0a8824f063a4c7c35a807d0652054c1dc84510c363eec1c0807b136625bc57688c915122ba457a885902fa052c8e58acc82ab05441c0801b0d6a0c74350824f263e01f419481531f820ee4228861b033a3eec03d815502960344437888b117224fc48e894521fa05f413e82f71c59052e29c81db1f06157c0b7814a82ab22b405f8add09f20f6c0d286db16b9054e2bc8657217223bc1f084f882a3087c1cf81550a72006c358807d11aa05440a9421f82aa006c121807b00fa2aac358821f0b4a519c91a88a50a962f2c7b5908d03ae27dc27b8fb5069605cc20e421f9a4208c4905821f0db626cc4b78a5515c22ba457a885904fa05f418d86af0aca1a1a10fca8116c22df45a7827b063613b435785652139055603e801b00f608ac09b822d02aa087a116c6572a12224414290d6845701f400d86a11aba0554115839f0752497c32041558ef61ac40aa422b80f601f400d8d5d04d9087e905821f0db62adc5408b6116fa2d3c41c831b0d5e4f4a10fca55159a2b845448ae915ea2b6435783768387352479e41558a9614cc8068c628297156c3508349217e052c92d913882971b1c7ab855b195244e206dcf831e9d006e00d86a103863cd406d81c3029601ec0aa807d0052482a0e1c0db03861a841c88f250035070e0aa80db063e0e44829801b0a7222d41a48035070a152c8b241558d42006c69580da8297036c1c894930035036e06d861b01b6054400d80db00fa0e7c1a483230d2a14f40a541538646052ea4781be81b7006c35080db073a3c9206dc07b00fa1a8406d831d0d6611441dd8d3703324eec91486290386052c0a980710c2205520e1c3bb08a20c741dc86b300361a847d191790d8e14e47c183010c2242fc64e415380f6114418e801b00fa1a84116863b02a64eec87841539bb2169a06dc01b00f601f406d81c30a6a2f2c0a9821f0456152c91a88f90b4a3ed48ac8f8513ee14a4a71817708861a8c11882450db626cc5768a5515e22bd42b1831b0c8a4832122cb7b16c22d3c4ed8b7515022df4276856314d508c681a8a8882a7006c0e18bcb0a6a036c03e823102a6052c2a5923502e6157c01b861114b23e0c122826e8463036c308823084f7267455b8a8110a22daa0e1c07b01b601f4180807103861b6c5768af115c2009456c41c3969e2dd41f981c284630d2c19086e100fa328c135808321f9036e00d822d01b608c429a814b02a618ec2a5923521e2157c2d3848323ea2372118c01b0c7601f4116807b0d4214e4a4980db02a6052c1a094050462169c52590f084630fac11881c304f61b6c4b78a5515e22a245748af5063605f43c84347a66e140a13dc3eb0386287c6ba86a324521b6c5788ae115b21044123d0a7287a3e320e1c99d16c22adc5a78a8103862daa118c9a71356252c4e089c71396070e7bc817d0de5036e00d863b22f221c4190832307f20fec06d415582aa1b6c4ce8ab716d637bc567415592de2bc45708a8915d205f42088e3e829b0fec2d3401b8036053418f88d4829b006c82881c300360e7c35083a9029a510c320414d8d42006c1cf83a9038605341168640829b006c29d839f00fa1a841a7834702aa053434a83210dc2523c36582310381070e00d853b073e1a842ff83a90c7205440e14231a8aa467c13441c3873e0d241a7822b0385006e118801b063e51dc7ae822d043e0e4435082471eea33c40c986410b91091e00d82311eba08ac10f9053163908c600d8f5d063e51dca179315045a01ec03e83b302960ff4497819702e62962112cb3b1692104458241a596ce23ca00dc01b034a01ec1188381044a0e74a3b827b064216949d782468a8f1b1c80885a7012243c2118c1a529fe006c03d823122424ebc45686b3063a052c0a9807b0d42440c497822d288643c42a3423180f6006c03e81a511d209b200dc1a5003651dc2d293af064208941c0807b0462091e1fe8611125e446c16e4231803618e41ce94770b4a069403d815307020894160827500fa4adc2f982310cb62bda118c6db16d62a0455b8b4f0c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c502837714a24b644d886390681196600d82070832048c2dbc6d7271e2bbc1fa85631a3625a42db451d87761acc17b86d50a9e4f62287c3f50a050d063598657049e0d021c0c28d0246081c20c890486f7145479f422d915e08b2103c01b024627b4103436b86d60da4569436b93f60dac4f04207824646c410385ab0036048c2e186130db24de436b924f140a1aa492086b1114a14fc56f8ae709e20dec2f98f3d276608dc2048dad0f1e143a1bdc12326f21aa458b938e840f048c8d88123051a081c091837b0db20e021bdc28d0602476c6d742538f320dea091c3ad051a048c0f2865900e1048e00d8253051a147412981230bff0da42c486d714ce297c4ae89a507ea050410886852529048e00d8253051a048c28ec6d714e9048e36b828d0036048c50c86590602289499d8a3884a70a3428e85ff0dae094a2ffc28d0a3a162436b828d07fa49144168e8d0bfe084458b89be8cb31624358877b0cae0ec41d59267243e24bc32a80830e92249228ec01b135a1b5c9228a19162e284a129cb430c1a2642091c58914fa006c146861104a6147409194668a3b0eac36b851d0762066228ec28d07fa29d432c8d8b1ce23a5471e81a3129208444a9412394fa0a3400d83ab10ce184455383fd0ab61574a618e1f09d244a426284bf15f6443c344869102460f2462d86331e3209bc0b8851d0dae19664168a748a3b3c1c7588efb1c7a19647074123803629f4146861104a60ff418083cb04d61b1c78c960f0246147436b89cf0e9e447a553c083061e09ca542c10d09d129f66db884d0fba0efc146861106023a4c1298d85008a399c53e81cb0392382c8d48e3a94fb361473380f303d21d1437c871d0e464294673817102e6382c6e4811528524a74860937f028d24be1878307297e03b245ec585125d22a629b88a8908315e445e457f8afe2102536c3ab1f0118860448620857715cc15d48d782023d0a469d22b11ad009630180248de71bcc4694a598af23f9a510d11125e90ae632982b928b1285e0e28127285927fe82c89390d7e532a4e2d3030da926ee10892de935b1b5c5184985a45614ec22f8cfe92ff061c8b1846692fb48bc94a492f87e20c0248ec2d11d7523168aa925a8de7024404a852c851b0a3409b815182a20a34231843e85831b5c160443f8c1e1bcc127935104de042c871428d8036118c146836111890a3621f828d11e70e84477c63d0d3e0ea2146c01b08c60a34462c151076622b436b86d9118a1f6c55e48e9a19e513a146c43f0a7623a450f81511eee4dac35983bb051a22942a582f7247a234c041810f279e443413448e9887e235634f863528752326a2a81ba80c302bc03048c58dae4b6436c92451abe216450288b996222bba45ac6d5222e48f2456d09b28ce0ee488b4871a8e61af2428c0f720310a5602a8294887f118c0a8801b10e210fc43083b30dae4b649c286d91abe44845028acb15de2b9c18b856902fa4e3c192882b271910fe231938f0036118c0a888510c7a22b41b083eb0ae60d441ed86d7270a1b646af83bb15be281457783171ef205047f887e10fb61edc3f38cdb1eee40e4914819508223c54844843f1b4a03f4aa648ad88c20d82445c4ed290521c6231801b07b621ae36b93850db22b5c3068a0490a32144231815122421b5c9e3922925b24e1436c8abd15ae2b2c57387e107de0274224917e90c31a9c35289ad06da2882428c4630036214431a869f07464ff4146485187660542417d3fb0ca51fc629d839b27cd1e46a0091928de7183c6d8465b8d3e1b2a1a6c1730699194e29d8fff241118a6134835f02e9118e1d6815188c6054431494190b85118e314801b02a2118c329865b0a3a1b5c53389e914be269451f831704fa0de452d879d07de2c04536465b8756170a329c3691472170c915839b07561b5c1b486a913e2284c50c8b550636283451a8a2507de194a314c15108c6006c34f863528b227b2231c1510de6170c34f853b251218a423181510de6170c00d83db07561b5ca3585c313d2491451f8ff91b6e04e432d884c88c7054437985c30c520e6c00d83db150a1a1c6db8139109a3e9c3ee86d708c627a2379c6350c52054434f945926f11bc62b088328c53054434f8629074218f41d4465b87361fc43cd853b037e05dc1d5865b2a1a2a9c54d92111545196e4dd89c924222712314c1510c52170c1ed86a90d7a213400d83ab0d0e04e436b879b1f4e48b432d46878a76511c33ed4550401196e4cf8a3910c227c2314c1510d3e18d431483a9072a0a32314c63502a21a7ca2c83610c52152c1f583db0d521af442687c50a76360c349923d0a5213542218dde8c530e549fe4625954e3bc454f461b8dae284a306c1410cfa4b1c35e45cb8de21af21f1c14127ae52c20a8c3e302a218f496b8cef026e151e184911b1e3209a2231d22d06764b1453341518dae0f8c0a8801b07b6118c30685ff0a8e172a2ffcb2314be17fc4bc460d94b62c0c4ba85ff86d252c47d48db68b97172c53e8a6712ba269453883ef08923bc42f2d36f2619172e1b48db7109a3e9c3cd87dd245a0eac4b185cb130208ac7e145cb82822cf45a589ff137d118e50c8953133e284c50683ef08c628949bf87e128ce1f2426a950088c7284c5158dcf08c5151e29983ab0a96519c89494c311ba4bd494c8ff50066) (ReplayFast.packedGroup 6 0x16de36383ca8a93152422a88dc8673093c359834125fe195c31c8f591e0a27fa030c3f3067100ae2db808f005600740168091003601842c288412456162443794d9046a055c6ce4841a43a16de1d685b68507084414145b7876616da408c6db16f51fc651e85f5146d16de2db80610b0a1acc18093f110820fcc5b0833916f516de12785b700c216141dd894906021dec1dc81a524d603b40418e2104d217cc104859310221f8c9f8926927bd16de00d80610b0a0c042db807126ae018400d93f10fe20184420c6db15e2009457047f196f64edc55b831716c213b454845b780c2006c9ab8585060201849f887f10c061b6c4d985b715c11fc62c2830107e6006c9db8b6124d24b0c3f085f3101e2a3c58947bb8ac6163a19cc4110d563de47c687e10a7e206419c86d48f2b0fcc18045b784224b0a252cf591af612921f4c7590f2a0dc21b7c24f263d01861d6806080b7016c11a42c188ae18ba030c01b0b0a0c041b7806108320b021b7c6d726e50ce63218d0885830fcc93793c705824b3c94a406180360eb41b786b5049e0ca419c85850b6e0e847c880610f7644c4a208f5920ca4452030c5b70b0a0ff41f48227010201821f4c36f0b6e0e847c886b5049e0ca419c94870b0a0dbc1d08f9107fa067c19c829708320eec99783e90106255a2dbc36f0b0a21021b7c36f0b6e02d68cd8149074214ec05a81c112d23e4428e88ad076650b22dbc33906de161420c83fd22c230fc1d08f910a761acc1dd83a927fe22b41d99153057a1fc445a854f1fed0dbe46085b70a720ce41dd836f0fe2234c4b6cf83129d0dbe2db89690a3a161418086b3067208241a4836f07d62c4c40887e305810dbe29c863f06de3d2c0b88257205a1a3c1b2434987760d224b4c4e7015a0c2ca1f4959944a0db456f45b788321b642db91b092af02a493d43e98b0a0c0445e83e88fe3092c8fd43e992b20fcc3f843398b0a0fa44ab863f0672252430843e992ae50641f447f186da28421f4c58512ae0ff41d08f910a761fc435a824f065210641d983bb0ef60ee47fb80ed24d6152c45286970106559c44886430b9e09a40b78209043a348c1f484431baa4b624acc3f307e22b0a4abc3ad0b0a1fc4420c8410c7e14e4488894987761dec1dc88d29223007401784031495234e7c180ed24d602b4a1f48418246082420c814b0dae1b64685416982d205d23f8c5850c2118161b6896d15be4a2c56b445b812641321f6c05308050ce629e8091005e0fb4525428b83fa0a2c3c085c30b0a02d41d082970c6e067c46983391c722eac83d8b8e867318dc29e8f4f094e448c22d88e285171e042e181fd06721fc414585850f02170c0fe83010c0a184442086371292156c1ca91690f1a1a4c846484188ba18dc48847f1990628221f6d46108050a2e31b90bd0a7a348482c8841072a239422d828b0f7600da19cc5850602181400d86d7248a1af442687dd07da0ce43f84949986638e2469c17323351fc64e4932d137d1e3e31b853d072a4c243c7478183fa50640fe853b07361e041a6806f2456207410087f10292075c82e81d70a760eac2a7942d11a61b5422fc69308bd24be53689058da21b4c2668a230bcd23960c68149037d22be29e839b1e5e53540a4942c905f154432947bb829e4efa3c7c45d23851e3629e845d031614b23c0c1fd0f0200a4300854b0a9e154432980ab243d1e0631b8f331d5e18042a78551243e0eac3a7c0ab0ca51806915860124791d269f983a68d77405c6888f688d73076420342078fe220bc7d841fd840e1aec10381fd00361ae41b4926e8d734de40fec01b0756081c35c836903fa28e436b82070d720da42c28a1906024cec51241fd8b1207f410386b906d2161436b8301143228941f98d211a3628d235cc3ab0d72162436b8a7112ba26945338a5113d11ae60fe858910ce152ca3386019d7e17fe27290de840f006c10345f79ad216ec6c742078bfe170c2c286b90c0217dc36c926f15de08b41038211278d1ae635c85ff0e921b6436b860d15ad1d262ff93848d7349bc2ffc5ff0c0a19662c283008bff006c2c485fe8c373afc86f43f78c7e14e448a8f650d160fda2ffc5ff0c361b5c4df860d1291186e19c884d1b6d17fe2c286d71b6e2864426922106010fde144916323660e9a1f6ca2b265a28620fec585003607f21abc31f051245bc4bf8f670066065a0fed3ab03fa46c41ab81fd07da0fdc091820915fe0c5436b8e2f16650fb61ab81fd07da0fdc09182090dae25e432b86b1114a0eac594900f15350fb61ab81fd07da0fde1b48afe87db048c1048aff062a1ddc36b8b2e85070a0c91143578c3607f636c81fc840f07942f98a5311ca4c8c79e877f046e4ca20fed3ab03fa27b40fe82070bfe048c10486d70b864de4922831526461ddc3c0878515de203c3b6822d0b2626c456f83f707da4c1c1aa835702b607ca2ffc7bb03fb081c0fe85ff0246162410486d71432267c1fa939d013a1e3451584d528cd0e0618b8aae83fb0c04091820907e2476c0fe4207a756081c09182090cb20da41c04659824608241c093230dae1e14407859307ea26021c0c95707ea164c40887e325e625621bbc7e325e5081e36b89528247048c146820726a50a5614a9218840f048c8d886d900360e0410381230dae1ae432c83b30296357c5739385271e)) (q (ReplayFast.packedGroup 6 0x4d22e4ca9b005629743578b0509da25dc2318141062a18ec7c484ff04121f6c3f28edb0f321b9c39f8b1b0ad22c7c582897708c6050431d869f06da162429c9243136e2a6447c8b0f02fa06b414e914888c70db403e926286db118400d8463005617241b693cc8b9300ac52183691581118e36d89f488c3118c01585c914b62834230807d157d118e32c89751642118c0f283010c6a1a7ca2c922888c748a41d58b21075a296c35483010d3e19644ba839b037a118c104801b152e28321fdc3fb06c24d9a32ccaa715562c845818659162a17cc20c83db1522079254bd021152d2a467458a5b04120fac5484aab8b922c843068b02919b4b4480b45c9964200ac1b48a5a88c30d9c55341678c7a15cc466828906c217240b38460954f006c5064a9b960e1b5c5844a578056295c1b48b0895230c547f84a8f8ae2183c785828c950f1dec53ec3bb27b128a6221847e83f307e45144a6d80d60234259871094bf16ac69e4a519efe541a058c53d094652b40588402942300ac4b949ff83ee006c11a4699a2de1a640c3458d8aca3c8442d87f30fea20343e4858d0cd24e924e4cf591c3e2b5424f42bd84220af20e9d14f07f2074a2acd1bd083d0af600d89ea80af015c43d921b057a15622f0c4791e8e178244fc0d7113d26fe2e791e892b303d4873460b8866182a456c4ab08e6211a440c389065d21861c491b69083398c07e81ef052239a416b88410b565832420d1a7231639947308ad51cc612bc03a8e5d043211cc89644b98e3e1ea428584b92aa2375a379c04100f2545407c8e4e8afb15f40fd4485890a4faa283c7612796141a35ad25b25e9034e00f80d28c0b35fc630842d1af9179664f8e37086238d22cbc06500d6337a2bdcdc718ea10b46e2432baa6e03c4a8c8754846f00c400f823483533a8425c8ea680570eb490e801b005504d634f81bc816b1044a7b40b38c7a15cc8788597016500ae09a81a90b1200ac36b8958805704d40158229026e16240d4828d046e218436b937309da0ecc05a86d906562bba21fc6b30c7a04dc114869f0b4e1a642bd432ba4de4b646af89c90c0908de09a802b045206a421f828c835304d4015813703522d8451e8b7b16421aac5a784ed046e2df42b483b3156e0c5ca4193930fb60fbc27f8b37016a47e211bcb6116422d3c09b8b7b08221aac114914f256e0fac2f986b30a3a25a41858083166e09a49bf82371f1a1f8429f88190daa190c19541a9826a16240158137035221022bdc9690a720eec36580b5077203b47c18d0f227236042a793b10da906a609a8589005604dc05a86db0352281a21fc9690a39074e34f857324a615ea015c135005616240a8c151035f4d4c9664151937e2dd209ac43f035e04d40a88221045e074c29d83ad0bca152c84d9467031e1bcc7b584c5150a22b43078e208bcb0eec359843f035e04d40a8822f03a61794127860f26a215c41d9832928ba4cbca1680830b4253b48cf8e208bcb04d41d681af087e1acc0a88221041210641d9938f24de179428e85730c6a0dcc7bf8c9b01062dc4221918304b2098c1b686d7245246c46af895915ce2bbc1f784111daa3ff47568e6b1fbe3e5a09ac3ad035e10fc0e98419135a1acc80f813507664e3c93785e590c20db456d86d712b2369c5778af3150e10442b483172811074e1d681af03a64e3c09182090dae49bc9c289591f120ecc9b241d3887e0eb40e9443f875a06bc0159352878b4dfc1f785e486e31f243778481053e19ea189c63b010200dc7e983f904f709942d341af93fe0eb434f81af0d6a093c3079351087e15c493b8643041208bc1108de3006e3f4c1f083d7236a4bc42d08e8b06261b1436383bb265e020c7108f6b233e519c2af942b0a7e0dc45168955134228544f98a39281609ea1b8c37116c22d3c7c4899c86e3294c36d8ae11f1225ba0d7c1af147a0eb4aa341af93fe0eb435983bb06e22d845908b7b169e2bdc27686ab082206bc1d98ab7062e220459b83ef1f1a48ec29f83c5078615a436a923d16fa47a417b810f1cb1220655b8b7b16422d8420889db0c7604d45088fc116fa09f472a41af96c22d3c2768af713b626748fc81d3166e0fbc1e281ae86e327fc1d68a5106e22106529888127b61e4e36d884086e318ec5088a5311021b6c1b84135a03e4d2c31d86b30d3e14742b98a090156139c8f08faf064e376434e813522390dc69a5901f266a18ec0cf835115822b841b88a89082217f43558793062e1d140318e75069248f429f8f8d24ea0fac2b085a704ca009a529c6db15b129461d681a894472c6c4ea89e11662265c9ae87e090832b0456684112501074ea4983b3074506a61a892290db62b645788ae106e2558c4b784ed08221aac3c984ff0e8a1f843ed87e510321f9c39f8863251e144c57a884103a614740d480ef03d128468c58e1f15aa52b2502c7eb26c527fe01583ad241527ee3d6915b262a09ca4f6c63528b1278658d8b5b16924dfc59849cf8ad2412a4e4c569246d26fe518836d15d5094612891589363209438649ad8c1e15c47e994568673093c1a0865725fe1afc92084cd067106f629e81bc934b433c251497f8d0a164a4bcc99b02822d324abcb490282265a4a4c9c10282252a492c77b1fed234e32b8924919705f451648c182fa3da2437d301119521061b88feb1fc1) (q (ReplayFast.packedGroup 6 0x32c0028063039e1b4c00a80b1086610bc65940b19ce610ec6574077818a032c0028063039e1b4c2d780151969018e46792270056399a002c6d3000a005618780810612018c03b816d002a0eac074853d1f62148c531401587360c2404080152c060c3c03b816d0a7a00c401981331e3a02c435f863b0c6e057a058c3091486032c0b680330a7a0e6c32d80b082db0e6c29d834c82bf160c368869c80ef0e6c0b9821680c728a40b988f6802b096c1338307061e0e6c18484cd03be1b4c0b64005861e0c2400284cd243d00161d68005018a0c3c065893519ba077c1cd83090036489c0668f0102ea2e840a480130a7a06f469288e3093a00d40e088811e8240da009c3fd0b325162002c1df061200ac066802b244e0c3c78080c50196067c18483bf02ea018c0e580131b72001401f803b0082057c1a9801500ee10ec0dc818304aa3ada0dcc26304ba3a1203bcd8d18863be40dc9002802b10c4219801504aa098c75c4015886201dc12e8e8680270efc52180c5061e032c01592271e02077c82e84a902ea018c0a781490026340c67b8cfd011a005466081d1199a0974585875b05ba44c448241d1839607bc16b85bb10ba42cc07981e11941005667b8d03005609541318ccd1a0217ac2d8835305ae29e4120860707d1004e1df8a43018a0c3c065802b244e3c0403181cb29e6067c0808fc50e8a1d043918757002a0744217801303d6095412e8cc280270d4c0b18fc90822004c11f41eb9972098c66841d199f633d465f913b05ae09546654015877e067c52180c5061e032c01592271e02077c82e806303963f143a0810129e60c2410481d119f633d489d82d705aa332c66a825d1e323df458592b7002a0ff20e8c3bf033e290c062830f019600ac9138f0103be4174254817500c6072c7e287450e461d04080814f29e60c2421781eb040a074413f4205800a01147e48c6906a608120f5c42f05b210a4184830f017606e40f5808d100e349424e8dab19e6097416b82c285b32e845cd41eb972a07ac676427f8a765352102c25d18bd07460cf8fc50e8204040d881d118ca31a4635825d22760b5c62f41d19f8a1d0c38181010142376c23884750eca0a749b591a119ad018e0cf81d1192a3244647842f1926098c12e8c87191207bc7f687590e8e018a0e8c19f040a074401f9200840b385c70884331c2a098c12e8dfb1bfe43540f78fcd1fd90746218843b1bf2098c709407780ee10cc01f8e9883073f143a286f90876435474b40c5818a032e9158efe818b0db406580c51956398c13384611cce19a43698e68819703141b680cb0306337c91581ce8307032c1b684610da6096c133839b06120c3c1838183099a077c0b6c1d120ba4364048922702da0dba0c1cee31dce19a477440cb86da060c06283d30da6032c204820504ce096c13082df1d263aa44c78ef6840b33a42d685bb19ce097466340cb83be060c36983d306da03140cf8309077e53143d787b10e8e3f1c06582051f8a072c13f80cd191909fe133846104fe05c4706420599c63bd412d82611d4a49b474840cb86a2032c7e28ce31dea096c5cf8ea481970d4406581cb04820814133825b08c23aac752827f8cd227d2102cc8d06be331a0f0c1b118cd073e2668a2883070314521830f06da3384775826708c23bb446786691e023bba062c1df018a0c2403a83ad019b05ac864801f19d503160ef80751486067c184830f02ea053c0e780c501f203c407e88c91cf2355404781b1017641747118471099a13447398e7f07a603343d5872d0f7a060c22683750c261854a1c8e56819b565c0668e4f04ba39f20e7c07502ea077c521819f061e409437a86f70f521c0c0f081cf012206c482e8f011522133416c820523920db473142059aa60f4c47080cd1a9609746ac41cf83c2409437b87030dea290c0cf8309060e09fca7686d305b208140e78a96840b388c8e48d34839f2a443958065039e060c89d837505aa081472b91c91a990b661b68e6084ff078481286ff0fb201d40ba814f03be290c184830f011e02ec82e8f0108e212a4266827f09ba39e213fc30900ea05d40a7830f017611c481286ff0fb21bd43d3872b0e3e1ea437c819f05de16e455383d3298a5244376844d0a1a14246f58e691c4a15a45368fe12176060c13f883305b12a9e1b68e5e8ddb11c41e994c5089a191423045b99be637c46fb84df07a65314322844c83c3409437d87470dee1c0c37a87a70f5201d40ba814f03be290c29f819f06120c3c1df81e11f9e07245558de91bca00ac913905d1e0213346f58aa71bce02eca62949108e216e43768fa49557409437d8747033e0efc7e786f70e061bd43d4807502ea077c521830f012206c482e8f01099a2a9c1b68e04954f2a9c6998d2f07a623840668d2d04ba34c2553c03b014211d41b68e06952f37cc8e48d28952339ec6ad803b238e39fa52dc66909bd290e04a84c91453077c82e48c981f203f46f9416d82da43fc0b688c893eb05c47054949a0ba365a343c037064e34522e4c6c90abd118e4a489a086db118436b83010b922bf4231802b14ba0c541b68589136e0eac54d8a99160a13b44fa813902821a1c4bb49f589fe1f843ed87e50f921e643c490a9067a09d413e8209053a2c7c1b090b707d628a22e4c3010b9225d636b84608b930db42e486598736) (ReplayFast.packedGroup 6 0x18e114806329d604dca498ad50d3e18f405683eb29fa158495b823f003602cc1ed85c3005621c4773884d0fba1b5c2308451016a261c2088994816b3de465e8a2481670e4c36483eb052e038484b828101660c0c1f58a5308221aac2fe824681673d545a78a3d16c20c5c9c940ad87320c2412140638b1204dc05680e100a216542ba85770ae61a44114863d052e1a7c06d82310a7251a44fe909701661b5445280630a7e02d436d8ad914aa411457440b381b601442b98577284e16542b9813705da199407484cb098a44e4059406388e20a5c015806304ce097415b8204816715dc34882290c7a16f40598fd104ba0ca48df40db8726524a056c0510b2a15cc31e85390b12292c21f85c280c70eec1d983b900c6509c8698fd10cca132c262913880c7116c0ef83b30772509c15f8fd1015a018c07684c922710146114863d0d3e08ec06d845b04860e641228051057602b40928a7d0b85074e36d8b60824b1a7c31e82290476036c121813700a2125405682b3047e006c092909701c22b541c9839907d605cca3e853f04560a040e9841105b2371a115c0e100560db44ef80c503b63462092c69f0c7a08a411d80db048604dc0708051092a02b424682b315aa0e641fc83eb24a608fc00d822b2ab64634092940128fa1a8c29f824b00560db44ef8d190189092e84b839307d60a0463b85e50112074c2088ed11d863b8c7478e03059a37344248cde84571a7c31e82290476036c1219097026e03840288495015a123415982bb048a0e4c1cc86c908b60fac00d823f045651f429f828704d205d40ac81dd01da092c0ed82e50fd21444181c0c503a50b963ee84fd169a29a49da8aa0850f13ac297933485030e6491441d383a62cea115d47d28ce418a0e9caa50502289a05acf55169e2dac8228a8080a304dc11480db057e0c0c78c826900ea091434f863d0476090c1c983990d92116c1fc83eb0be608fc00d832b06960b940e9828700a2157c26a80b5098e368484b822b10e2213442987dd0f6e11044b842e585ca550a1a5c229057e25a42a88f7a865725a409b822901b60afc1818f1904d2091434f863d0476090c00d832a816b25cc1b689df018a02d44f1432b95aa0e643648f7b1a721b3ca368173090621cc2e180e1212e353c6d0836d08220312181c22901b60afc122896907763dea122c69f0c7a08a411d80db04860e4c364845b047e091418180e901d63e0c2a484530abd0c0e22b906b10e50916114823b092a123434f863d01b6090c15980d9026e2b5412284d128f90b66ab186db058747e451e42458a9e134a121c6cb09360b2206dc243048a21cc12e82290476099c18483f907d617cc09b801b08e20a5c06d84270586077c1dd85c301c214e42af84d5092a08141b689df23020312161c0db0612487493540db81d2037c12183030c7a1a7c06d42ab8696199213fd19302e90916121830b060604dc31e869f048a0d2c9b480df01b714e436582b701b509161218303026e03a433290b70556524a121c30b045208ec31e869f012a122c24186cb0556090c316946d05ed090e09b824309964da2121c69f045208ec2458d0f07f2090c18183090d261b4486980e903ae5122121c0950daa13240ef926a847f1a7c79a4205840a33a42aa8d86840b47dc2aa8d7f0b7635920e7d4750efe3e543cc913f048a4522070c0e110222bc2070c58907562ac40e78b6501c2265c0be8b5b075a29ec00d8a37062a27545a4895703c33e247cf87db0fca1e6439f837f053a45420e7c1e101c223e40e741e187562ac45bc89d504fa2d6c1d68a7b003628dc18a80e11692255c27684ff0fb61e641bc41cf96f603845118b4881c3078429d839b13aa24cc19882050cb22dbc5a8823f0f0a1dfc3b68799039e038431b94471e62025c055867904ea45ac17b91ba839f27545bc81cf03a22ac211fc3ad14f60c5429d839b12660cf409c83cb22d60c1c00282199f0648f2102c20516b62d241988b6f16a22cc41d68a7b062a14ec1cd92f30fca1e246e0833c840b081410b8b7913aa1e740e883ab1561085e34f89ec840b1f7c4f041eb84ea090c28f41e1803628da0e8c317286503862c480e1146e0e6ca498b6f16a204e40e88ab111b61e144078b4916360fcc2ed859283a3038451b839b29262dbc5a88b49074a1e3c53d8b65062a4b020e7d34b00522dba0dec0f9213d06e62ce83fc830700ac4ef416d92be0504534415f828225fa066c54b0a721a34344852b114a075c1768faa819700ac4f240c580560dac5138a6f06ce2b82058c525293d01de1e884770e4e4f74050406389864ee2013c7f11465005604590da802700ac53a8b74800b03140658005002a098c12e82670026086463b8e431956210472540138da6077c065802b244e073c00a826704ba098c0028309019a004c7398e77195e39347228df101fa0b5c1a990f680270054133830903be00ac06680c5061e032c91381cf0da62e84002802704ba098c0cf8063086237cc73f8e471c9e0d4c009803f0b7611c429e832b20063552031c01504ce0c241cd81df005603340ba922720ba12a406280cb039e1b4c5d08005004e290c12e8263033e32dc6588ca5194e321400983d303de3fb416b85bb08e214f40de87552166349447187bd0e06325c24e8035089a31748d086150f4a52d200ac077018a)))) (q (q (ReplayFast.packedGroup 6 0x12bc09280ef1d56004474e810b198e005c75184750576137200bceab00223a740858cc71c9601ac092809f1d4a005c1228845057708143e9424580223a7472581cd0216331c04f8ea5095e049407780d90c92178474f82050fa61ffc26e854508e2085628a9260840b04941724017998e392c043809f1d4a049403f86f51e3d0046043806b013e3a9409282d10ce2235c725400380163a840358ea7024a027c75281071d3a392c0018ea3011a004475582d10ce2235a008cea3020a331c04f8ea51d4e049400b80111d3d005e257804115c900467518e4b039a041c74e8105198e027c752812501b2035c0088e9b059a1bac2d58665216e0c02008c0591d46392c0838e9d020a027c7528011002e0ac484889fe802f331c10a8e8280230734035809f1d4a12bc09280ef0dea1bec37f80170e8e1f6427182f503d1000e72581cd020e3a74035809f1d4a12bc09280ef00061bd437f86f90f521f64873820509ba46b474d83cd08e244bc75540039c9607340838e9d00d6027c75284af024a03bc601800309ba41048d684711d523aac11d8e9b059a439c0089005040908ee89792ab0b9a496a008c1071d3a01ac07780d900220f3c3878e9f200201641234205824a027c75281071d3a46b475584af01de1374238924d1c9607340828cc701b2035460184151062142c2d58dfd25563a6c7df88010a8a1454a1084670d3a00cc359816a8007392c0828cc7013e3a9409280ef0006041c74e80d918060b441668eab1d36189c10284690d9e496a102c105198e027c11d8ea48017027c7528ea7095e002c1228ea307be08146b28105020e331c74e82d1059a0aec7558e9b0fa644bc37c823b891a0b62102cea700160914751809f1d4a12bc09282050e0a1c2c37c87d905763a74085823a840b3a9c00582451d460f7c0688205198e042c74e8e4b05a20b347558e9b225e189c2388f7118fa243429a8e831b7653a40fb85a885cb1be478f4205813e3a94257812501de036417286ff0fb20812181c1a31c550b960928f1e848b027c75284af024a09143e987d10df21ef438182e51d3a041c085823b1ac90b9604f8ea5059a3a6c1728d6506520c0c74f432998e235bc28a8517033e221c715430381b24122172c125020a3ef466342d9aa2a3a7a122c125013e3a9407784dd08ea11cc6b28e9f020e3a7416882448017027c7528ea7095e04940058d65020a041c6638e9d05b246b482082bb1d563aa47518291115a3a7a16cccc71c96027c752812501de000e03287d30f9e1be403f800300f10aee092809f1d4a46b48208eab2bee3aa2005c00b1c9509168208eab05223aa2005c087013e3a9475384af024a035c12287a700fe0194000800b198e042c74e8f591d4611d4428844d052e0a7c14d86131d06451c74d4245824a027c75280ef01b21f3c102c4dd08f20912092c09f1d4a036409282051d5210d4122d0491d3d081609289bf024a03647558245040a3a7c21085d30da90a1e0d38fd728fd081604f8ea5096203bc21b8cc70216041474e8d650ce211e49e08204848b027c75284b1024a03bc8568f591d3e3a8c21b808d08e6331c085810502e2392c74e8d651bfa0814168806703962542092c09f1d4a03bc0718ea10216041403584ad085210bc74e8d651c963a7c7548087048a1c0c0928eab05a21c3c121c1cb049504960928242849705c46fe41259c960734092424787b244bc23484011d36184c2ce91af1d050916029820508e211d48c28ea2840b31f41328e82824b014c0828d651c96042c74e81251d460f640b981711b7637f408a82050e0a1c8c6eb8242840b08146e5859d1d05049602981051aca042c74e809f1d4a12b403580ef01b2035c601847507a60994741804518fa0a7c380885f0f4e0b342268e9b0c2619941c386cf0c1e42fa04fc109021a359466390a5013e3aac0868cc71c9604246b2810f1d3a03bc06c80d70dea1bdc37c87a70e06049412282471b76156c753824b21d63a7c21c8ea90b9e44248c58665079a3a8c3098477096a1132125ccc700ca00ec7508e33035210cc02e89591d523a6c1258e8318fa41a4238819f03463ddc8f58e2a849706e42ce847113fe0a5c0514127833e068c71581271cd9049604f8eab021a392c0848d65021e03bc12282471b7604944df8270848f1bec3a381a703c509160e682438da63a9a092cea1013e3aac37a86d31d4e036e25c816f1bf9027e0868cc70212359401d80ef024a090c719807904863a8425d80db1d4e043c74e82d1021a331c03281091aca021c72580ef0dea027c40381c91c55090e06d8ea7024a3a7c0878e9d05a2043466380650212359401d8e4b1eb23a8c25b84770bde38ac04f90a481b7043c74e82d1021a331c0848d650076021c72580ef01b508ee78f8cc6813f1bdc38186f5024a3a7c0878e9d05a2043466380650212359401d80871c9603bc11d8807039637f4096824308ee3a8c2928931033a067c04f838b1d35090e05180a10536067c8f58e9a8477035406b80d1097612dc7508ea31f064962092c1251d4212ec0878e9d05a2043466381091aca00ec04380ef20b6392c0e6822b8ab63a9a102c40111c611c44868dba824b043c74e82d1021a331c0848d650076021c72580ef215a3a9c06dc4bd039a416a05acbc70d9502ce0f18fd5048102b67e9940f1f41) (ReplayFast.packedGroup 6 0x122471c8e4b1d4e3a8c15b82b301f2073425a808d1d3a3a6c166905a80ab135400080110c9e14e49a4800b00aa3d643b1405581b6004402a800b07ae041456a812524f9036e00080110c9e14e49a48c032059002e0b98cc71d42002c75280e3095a03f406d847109ba04843e940db80ae3a7c07e8011000244cca388d6507b23c7c75186ff08ea56ca005cea1002205cc663855d0ab6392c75380db1d3e01747448d6502de37f42858a9b001610cca3883fd1eee40e49b58ea9005e166447481b9198a048c0cd83031311036e725855b1d4e05cc66380f91d4210b4020807901b61bd202bc011023e545481588468023067c08e8d650362392c71581c900ae3a7c0b18ea50202078c3a286f92a2a00420b1c0571d3e04746b28e4b036238ac0e481b7033e00046018173198e010407c81e30e8a1be403c8e33098213a424c8e3880af04746b28e4b036238ac0e481b700aa067c0008163092a479c0088c0301f2078c3a287470df2015c74195f11d3a079e43c8e3880af3b4c24a8c032ad20ac402b8e9d1d3606a47df4163802204746b28e4b036238ac0e4819f1d4a04040f187450df206dc0008c0302c641c4741902f0751058e03a81e6823b067c0b18e9f02e6331c725811d1d4a079c098c0f11e3e04c437d8ea70e8e250208ec11d1c5606cc7258173198e03c40b18e9f033e0004601855b1c723a9c24981cd23ce0ff40f18ea10b0a166431a874509d23aa40f2881b098a0b7c305411d9c9605cc663803b01e2058c74f819f1ae61d143a186f90e461c0c78f80a108e2079c2ad94711d4e05bc1eb8dfd1d4204746eb41e7a47a42b4071416382c603c4008416382de37f40b9804707d6067c0008cc71a4e3a9472587970e8a1d0c37c87031e3e0284719847123cd04ce78f80f121c904c6080803b1e3e1bdc37d87030e8e02848e48d7308e2086a095c10120ee1f4a094c00102623c047554121a0ee331a08fc00108e211e43278d648017331c24a8d6509063a8c005843309660f4c0788d6708e204a420d90a503961bd4207871f0f4e20ec0b1844d023e048435685690c961702094ccc701e200ec6b04125825604a41eb8c031ebe108a082c01b2ab502967ac8ea2802305cc663400baa663c7a001c0f72ab20282000c0011aca04146638065020e3a740088ea71c96073404f8ea5026612bc001812501de035481386f50df61bfc3a387d910c207a44228e2b05ea40a2000c0111d4e392c04f8ea5095e04940778087040a13743e887cf0faa1c0c3a3800b03ce02840008045007601fc7418cc704c23a7417880a48017080c6dd8e4b026603540cf81a30015081604f8ea508f2081474f4203813e3a940088ea71c9612bc09280ef0086069c1018e9f040a4f8405042058266027c75280d908e211d49308ea28267145409982051c5608ec6b281a31c9508ee00880030d361454102852b0a6a1b2436285311c5604cc0cf80d11c9606846dd812900aa53fcaae8343063e3824190846505290816099819f2256000a099c1331c95080e23c93e11add04ce0088ea7039a03bc0f180111d4e073404f8ea5095e1d04093c7fb0a89005e402874b03c500460018125013e03bc72581f7002e3a7c1028cc70de61bec3a381e3002e3a7c092809f040a331c37986ff0fb23a940938d65020e3a748d68010824f005c74f8125013e081466386f30dea1e9c1018e4b00063a9406a81a3024e38ac7518133032e14546384203802e3a7c092809f1d4a067c101819f002e3a7c0018e4b03ee049404f80ef198e42bc37942038216041474e8d6508f235bc38587d91f6e004200bc0170106331a0fbc1cb025e37f2093c1a7024d00e60c28e2a802f392c1228dfd039601d40328003013e3a9407790ad1d4212b40fb81071d3a08ec37c90e71d36080c00b808d01123a8c71581330071005e03a8e4b215a3a840fb81071d3a01941228dfd0396027c75284ad04761be400b4245825e000a11dc125204d049e0938dba80171b7c71540038006002c102c09f1d4a042c74e81250da60676755867108c1002e001819d00163a8472581f79aca331c04f8ea5095a049407782050e8a1f4c0fb8e9f09ba35cc2388475043738aca688ea283ef12b423c84dc833b06740928460833b000c0838e9d013e3a943388010802f04c4008c6d31d55002e00180d91806002c0088d65020a041c138401198060364001800b1d5242b474f8125013e3a94077847900223a740858cc70576067475580170d9a4e820cec4b114b5005e74f809f1d4a11e404b8003024a03bc60185d9002e3a8c25584dc802f148455983e48023000c04f8ea5180603640058ea9024a19dc230400b8436469a001cea700163a840018d651c960044043806b013e3a94257812501de03640e6801711ae01fc388870f0f9e081480084dd198e11c423a847902163a8c74f8e9d00a619dc1238ea8802f004404f8ea5095e049400b8cc702163a741668e9b04761f4c3e890050f7a1c0c0fb8ea307a611d4a4887270896142c71585151bfa0e2c0ce41f7813e3a9407780d70c4e091463e8e8303ee451c2e3829707160c0c052424588e211e489783d91d3d08ee092809f1d4a03bc60184dd208211c423a8ea904763a8a00bc1cd013e3a94257812501de036410287d30ffe1374238847508f23a8c74f92610a2a1512008c09f1d4a)) (q (ReplayFast.packedGroup 6 0x525c01c40b18186002c6dd80571d3e012c02e8ea3016237f40648cc7019e3a847198714819f0b2c00084c11e7200bc87440c9849602c606482cb00ba3a8c02b8e9f07a2002c6dd804b002a12d40e6808d022a51fc85187210f7a02c4663819d1aca04640678e9c8233013c0f6805d1d46098474181f11d360ab48f6828f08e2184c22640cf80ba3a8c16682d11d36047475540b19ec21bec0924057819e37f40058dbb002a02c4a3f87230e8a015c08c80c30f2d046600a80cf1bfa02c40058dbb022a017475184b5039a02346018ff31bba03cc07c8e9d1aca331c027849510f6079a058c50b0161033e0b88cc701f2002c6dd805721f21bec3a38162816343ac75040a582e2331a02bc00b1b76067c0d38e891ac900f623b8500802b3a9c02e8ea3011a015c750806b002a08ac75280a101c610bc6b282431d52099c74e8f531d560f1c06740159d4e156c0058dbb1d4e0294663803d01f201e437f87d90dea1be405880571d423a940508d6500b204646fe81cb03be005208ccea7016202846b28059011e3a9454d80571d42017475184b307a6002c6dd80a5198e00f407c80790dea1ea420b86ab0dfe1f6437c806b011a000460181dd002a07240fb8e2b025a46a478083631d5640dc2d9803703da1b7408c811b20fe13ca00ac08f00ba3a8c25983d30f52105c035808d0002201c165812901da3a742688eab002a192474d820309bd0296058855b014902860058dbb034e0282058ce9f00ba3a8c02b8ea10966002c6dd855b1d4a0404239805509ba331c3e887d50e061d1c4868d652546067c0b8824480af156c02b405d9eb201746b28e4b001636ec0d380a102623a7c025819b08e204846638e3302650176102800b1b76392c0958e2b034207240448127016201742448ea5012a00040cb82cb2771065e256806b0202427a095c05d0922123c60190750162000404a812703b203b429283b520c5049e02e84891d4a04c474f8429095a392c08084711d4e13743e9812b200a086c66340b180ba122475281311d3e10a42568e4b020211c40058dbb09921154753823b039a078c26e819f03421f3c71584b9259237f202ece4b02623a7c0058dbb0002066c752810100ba03a425484c91d4e08ec0e681e3033e068488d80b91c56331c00f9515032e1bd428a812680bb0814123800b18060174663911b28aa0e842ab844f27fe14949c5405d83363a940988e9f2a2a1bec3a384ad00d6091c7258101012a002c6dd800100ba03b416582871c561494058846b0066008c1f382f7285a453405d4287811207240d081bc848f392c0cd8ea5020204c474f8ea7039a08ec0f181e9033e446c66384370256418211dc20502623a7c3a286f92a2a331c8028ea70437036c4f742059eb23a82101c47123d905166eb850b0e521ecc8654131801636ec8c38d65040a02840d38e4a81ef0e849ff4039801636ec0ea80391c95028607b800b1b7608ec05040f7998e002c6dd82471d4a03dc021904f0dee1c0c8e48ea30436080a050cea501ee002c6dd80430142331c0988ea320f24722098c0a1198e3d640718e4b1d4a04c412340a1848e0fac752800b1b76014c72581711bfa0a1c75080a11d460f640e5890308e20ffa050c4ad00ce03dc021808708ea0f4c05085010e0a1c0438e87230dc61e9c0a2947f06321134284850d0ade48ea143ce4b02e237f40e58ea5001636ec7ac8ea308ea240a123cea501ee3a7c6938d6f198e1c1c3a381711c9609163cb8dfc84770454125421b80023d6408980e2840b120c0cd42039c96002c6dd81a7026106de23b8902833b072c0058dbb01e60a1a090c4890242359438287070e06021c07987230e8e35cc71595a50ab606720d4d47f1bf90676750806b001636ec0008ea70352073406d870f28520b2c6fe81d51fe9066e25f800109d1058e2ad81e3039a3a9a092c00b21f236ea090c00b1b7611c4244890d1ac9047e28a8f3a823b00040498f011d4e002c6dd84c51c9634e407f81cd1c56068428b81e3297a3c32082cdfd022a375a052c0a504ce015c7508a9b01b63a9c3698e9d033a3a92052cea500ae3a84754842f1536029406d854f1d4d036e285824a814b3a94754842f014a0f6475183dd119e000423086690cee3aac74e82611c96040406d94fd256e438c330936881b710bc25683fd00e211c42d584dd1e8a5312052c0a508c2014c1ff85391d52233c0008ea50cd219dc7558e9d05c251b407640a580a60ffc29c8ea91d4a11843348eab09a2157a02bc05707ae2b543bd841e80ef11c423a83ff00b2359202ec00b1b7607740ec8dfd1c9638ac0d0879680af3a9474f805700ba071c74f8ea5001636ec7ac8ea308e6392c4818d65254614eca3640579d3e3a94725805700bb331c02a80a480af3d641258e9f1d4a3a8c23984ab011a04040058dbb0002019c0e589031aca023c951819f0f2e427c3a1874b05961ef43ec80ed1eda138426786471d550156a8a902b1159002e005805500ae3a7c02e83d720ca51c429c863b0949015e0b98cc700aa359401d80f100ae3a942ad8e4b1d4e036c75184b507a211dc03b8e2b023a04143df411d9d460044225851503ae1b7a082c6f9214901de0d1807680af002c0b98cc700ae12ac05240db9eb2002a02ac001002205cc6638c032692193c31f80db1d0600fc02a8ea50ab6) (q (ReplayFast.packedGroup 6 0x4a0a079c27d063615a432286e481931dc415340c3862a3e247f883ef14ad02c60e08717021202c2052c6d5040e1a4c4c2407981e603d472d4039a4de030c3f587df014a01e4064803900ca28d450c8a0d144a46547bc8411211204e41f581591d160d84071c26502e9030e06489f1014a01e41d689e90636030c5158a19017205f410b895281731fcc3ce826c80cb1a7c32b83af11221ac40324039814a0e641998229007101e605c802b1902162406489f1018628ac071895302fa02e401589e906361aa46408a39143213bc44a899f18f21e743d0882b0fee15a49b68079146a4d1c50940b9947203244f880c31456029450c926f017227a4071895302fa04043ce87f318f24db44cf8a13020b0e64a49410183ca213c6db40e3a4de079451c80c913e2030c052869f28b2196431e828d282e267ca18859b04fa3b249c593892479033e1148166818749bc1d580a50a6649bc06d899f019e28e44f8827d0185036e34f92888187036c4a989f124de033c51c80c3014a0a341048a131432267c04e82a50ed61d9c922854b075a1e6440f861913d2289451a831b09da481206dc9f1019e28e405280c3051a036c4cf943104fa033c06181e5014a0a3450c8a130d3e49bca2c859f0b363b1c1f7846081b714dca4080a4819f029431a869f0a66033c7b29386819f49bc05280c3051a1a7c31a93fd01923cb4221899f14262864a2c8953144a0f1423040c9875649ba01bc573030e088c1198a4708ca00da03dc3eb00f5030e93780a5018618ec34f945911f1030e29a80a50c761a7c061924324dd030e05280b90b8619644f880b913d20c6c35485c313e228e429a80a50d3e286444a92ad133e09f42a58ebf152a28d41d88569144a23742768443254902e61d6926e814b28c40508a251432029442687dd24d21182052c6a725d61af2050c02b0f02320203fc4e71f5d01e629f854b0a3628aa03bc02b1901019631a834f29f613ec78294d280bb2624208897680af104c2b585be807b00d40118234804f28bc01340398a7214ec091401587724232006c2ed1149002e18b89228003392c0058dbb000200540e6800d1d4a02840808d6500ae3a7c01e84712266067c0f187450e4601747508039020901760068ea500ae3a7c01e805d1d460f5c03b403d80ca019c01e4065802a0034752810100ba3a8c25a81cd011a019403f86e90e823ee2032c0571d3e01946fe807900724f5475582d101723a7201cc00d1d4200e40b880e28073017475183d30df240140068ea50202002c6dd93330072504c6634079801a02846b280571d3e016404780151d4a04040e6853f00ba3a8c0058dbb00021d143e981e303d23d340cf81a105ea02dc8b88e2b1d3a0ab415a812d259223a4938852880cb003400a8ea5020207340328e9d014a02e475580790e461d147dc4079801636ec08a80571d3e01e400a40b9859600340508d6500ae3a7c02c800118060b5474d91ed055a127424d8d25062102960058dbb022a015c74f800d0142359400a8ea50202017475184b5039a13843e987d70faa1c8c40187471bae078c750819f20922b5448f84cf0b563aac718864c80cb002c6dd811500ae3a7c00a800d1d4a040402e8ea3096a0734046891d1d56019427087d30e4601e66eb93d51d4101960058dbb022a015c74f8015001a3a9408081cd0cee0bd475481e905221d1475087231bad015e00680a11aca0054752810100ba3a8c25a81cd011a11cc02a8cc700ae10d42148ea91d4205c41338dfd1d3a019c48e89bf1d55015e1f5810109ba1f543a381e3033e4a8a006c0571d3e00540e6805d1d46002c6dd800d036e359201ec065014a37f2006c00d00ae00540e6805d1d46002c6dd803d1d42032453680790e46033a01ec0b9007901e6006800b1b76015c74f804b002a073402e8ea3019229b480286f900f2524401c8cc6817301740008c031e720f840118033098202c405c84970d9606d43ba9157016d02e626080b1017221ec1d440b189320bfc8c4403d807a017475180571d3e0f4400a800b1b7638ac28b8f0d0e661f04393847108ee0fbc6b28185198e446c8e09454807b002c6dd80571d3e012c00a805d1d4600f471581170342145c0588146807b015c74f8015039a0174751800b1b76300c0db8d65007a03e407f8cc71d3a013c43c8e39056e030a01ec03d1bfa05c42ae800d001636ec02b8e9f009601747518015096a073429f808d198e01940de8711033e1be496480790a5238cc27a8f38807b1574006800b1b76015c74f804b00ba3a8c00a84b5039a02340008c03022a1c6c01e8ff3033e35942858ea11e7200cc01183e10eea02e468780b6819f38cc0b880db0351032602b8e9f00ba3a8c00a84b5001636ec07c80ff198e3a740b882671bfa3aa408a842b0289030e0da87ac81631cbc786400d801a331c058800100723a8479c82cb098200bc07680c303ae38aa061c01501860174751800b1b76068428b8f0d0e561d040b1403981b60052006c07500ae3a7c02e8001180600e421c8e331d52130421285cf09d2174c755800d0ec20b541c38e9a8073015c03a82cb00163a7c00a800101923a842608f39005e03b401c81748193002c6dd804b018601e437a82cb00ba3a8c25a80011d7a12e42d58dfd0072032426282ab06010326755864908c100e602e8ea303aa) (ReplayFast.packedGroup 6 0x237c846816f029e011a036d55b2552425200bc54b001a2244a339299002215c434f86b1002e370c35a4017801a519c0088f590ae21ac434d806d06b2183c2f64011802e14cc2a594e900360034885866311221dec35880a5246a519c008852d0a52075c8d1868d01da4234007810903220e0c95482bf18b50046006946709aa0c040b98533246a02942a58891002e170ca74801b2216190c33186b10b56110c7ac94c9253201b4275868d0d36149c35a84711f060edc2428487038e01e40cf81a1029e054c7b588a9083a07b49f48249041217cc04f89b90182004448082cf03c63f5411e409f8b8632046d98dd526b101e62e181390c864aa40ab83a300420a5c84b88eb05de01e4640818309fe1f7441a81af0c0619ea03cc9b90c0a068c2aa8c9e80db006c006910b0cc6152c44886b1014a48d44fb81d7211a3e0c9e181c0802f003488586630a9622443bd85ab246a14cc1a8802b07762a1c077801728ce3e0c08691210602067c1fe816f029e011c2948f5913720304689809f19ca0b3c0e680b2808f09446914017821e519a006c01728ce03d42a5800d01ce530c332878d0351003600b86cf246a519c299806d01ea02942a5800d01da043402383bd25ee322a023d467246a03d400680ed021206cc2a58079008e169400b800f0a660ecc46e92ab08ca187c051905f057e1b0c34e84f70439028e1d9802b003602941d193fd0d3e01c43088c3280f3519c07a8078808f519c07a804700f31a4431181b2808f005c2a5923500da519c00780f50d9e0bb40769175021a1b0c023827100a3480c0ba4047831e18440ba8127240613d4a078268802f152c05288a50d2614cc294869128ce03d40369235008e063c9438e1b002e46640898459090e033200bc54b014a229434989f703ae01b4023928721a60ba484d91bf031e067c8d191a90a6614a48c586910a2a0c0402891010d8e18b42e180e10c2201c475a8e511bea07540c58079002d01462a588a50d2614cc29494c928cd011e036854b21360294452869313ee468c0eb91a90a6614a48c586910036519c28a81cf21a606548df82e9003e00cc028830101aa028c023848910f5028e299854b0d261a24a338cbb2251011e36383a30c5a0a5c2e192f501c211c430880711d6a39446fa818b0ffa1c0c0ea80791a86028c0238dd083ab17dc6cc4051814a073c70d85330a96229434985290d221a2400d946701ea466408980511975073e2a5806d2136229434989f703ae46a4299852928ce0ed47fa81c9821a05d20aac1551311062e2a28543081a12f478740f58a9614cc25f84c5163101b6a33806d098a006c07a806d0316519c0e488f90ca214cc2a580a529d2466481c81572552530c087802106c2048c46e85c70c2201c40d2861f057e30fcab040f5839201b432f818b28ce23e42d28173246a0ecc1db800f01ea1a3434990d1003646ac1b089d681eb14cc03681c90a9614a430f80f50316519c91a83b7001e197c1d9862302e653a48c989d680db02940e486230316519c0b9909b114a1a4c4fb91a303ae52340369191076a33244eb41c98316519c29981c909ca06cc349868913ee32ec0eb8383232107260c594670392229426281b28393519c2a585330d2614a400d81c1a08e4bd20d9c00d0cca22920c5d4670a9614cc0c586930d12459c29489f7097e06cc65d86cf014a386c274418ba8ce05cc299854b246a0034452818b0a5227dc30481b31f0622d48c584650c3e0ea434f80710c2251c418081bd973606de623842d187d062e2a5853329d2029491a84f50316075c0c881b72119062e27a800d0a9614cca7480a5246a22d4468818b113e06de0a7816f0d0d062e299854b0a5a22940069467098a161c45a4153803602949ab41338db2128206ac48320cd014682b805107450336a0785a6814b0294066854b075a0eac299946702a6035488589c50762487c1d781951d7e043c086803102664684a4689d681ab054ca3380a50756152c29981b701aa3afc0c58891026620da0c5d467036e01f42a58ebf0d2e054c29983ab01aa237408680d70b4a02941d686650c3e062c34f86cf0d3a13dca0e827e831706dc06b9467021a062c1d689d6836f0294066921e835323e4332418ba8ce48d41d8800e82a7519c05280cd243e043c037403b807601046c540a5819a152c1d5853301d603640749467097e139426280a511b903362a583ab0a6606a40c581530a52033425f9466819b14cc2a583ab0352062c0a98529246a03341cc81b727fe1a2445285530c4e0c34a33810920bd062e0d4854b246a48f40c581bd060a01ba0dec53308be2bea066c533019a4ab20dbc5330a960eac0d481530a5211a40198195036b035486f415389ee054a0d4c3990a9614cc4fb852d138a1a3427a8f270996061423441a1833e152c29990970c7e3cdc95f8609001a08620ced1ff0901066e19f88db005629020cbd30f1479061e17b8ed6823304644d3418587324ffa0b1c4cd2399051e398839080ff01fc28e4145874a1e02099ca21221d04c658f841116bd04b61ce809d2a3504ae6bf8ee10b2e397c7728ec31da23b6425a81cd224904a62e1831d13c627742248a3906ce29fa093c12f0d3904960b689ea82430e1455a411d930626244bd805d2465046e0be81ce82330af453b41018d861a3c1c640f58d42))))) (q (q (q (ReplayFast.packedGroup 6 0x5047c5424581c21b5c5ac414d829a0a32121d2af24dd08ce1d989ad046608c44268fa70056090c1468209202a473a121c233005608c44268fa7051a082480a87dd0dae2a7c551823da6fe118211dd0151abd08ce00d8036846310640158db6845726ac36b89a8824f15cc110869f1efe0ec4a4682f70d9e020c0ba941f024d088e34f8790843b3ddc9b5832e84371a2c34f953e80130024851421980124cf2102c0090e25027e004809e840700247ec420180121ba20fbc00924e50066004801883e3002442e41eb9dbe4c4477341e78a9e3dea0f1c7991f2a05f40f5914883bb050496041db80560da453841d98db22b9a06bc0d701b23fda0e7c6db15d107262e78610838340744de41b382a20fcc0c141a9838206cc91e922b073614ec5a781a90272448c0df810902ee2d842308f690f3a1f7c9bf85ff166d06a60d481c187562ada0d4c1a9036701f405941a9969e0cc40068b6b1f3e1f6c3f287990f1242a446d9419276e276c5ba827d042e2df20d1c1a91de21f6c7ca90fb0a7e1f843e4847b09aa48f40d481b3034506a60d48b6a83673bc43f087c9036626749cb897683673bc43f087c91f2e05f41d58ab7272e2a620d4c1a90f924e5c58741a98fc24cdc27e41a38036475477884ef0fc21f6c3f287e30f9220947ca878908f643ec26a853f034602cc5be80770352185c32186d516c21acc3b98a808353006c0598683067648f416141a3a3aa3bc43f087c9272e48a20c9c53b29aa1ae4329414582fa4574a8640b982fa51143ef80b8811740549239216811328544aa809d1341021e36b80b3248a215c19f400980121b64043401180221bf2043c1a30012064c0438921075a1e02043c1a3011200240458db70036224c004841907b622841048229010e220a045c009003600ac0d1808b06d202ca045c1a31141021e004808701160a9483793128113064c426879b034602240048921028a22c445d808d803602ca044c01b0352213441087dd1f4e1da439b83ad001202240438893114206cc441808d262624dc1048361051a0fac47a8ef122a2244c3c7886483670024044808726260824146823f11e22192046c009011a021c045861d054a15a41048a8f125506a6458801b109a1e6c45d80390011068e36b80088327002436b88be8013002446386db128504062449188810b45bc19683b7030d0026042886d001224f44a18101111223ec0d48089010e022c8a8873b0eda209495e82a28203068c1cc81010f4207240e04101836623ea004c1a9010a21b40448087066211b4004838f116e22ec3d0873d22a223ea004c00911120404042886d0112023404393fd12361fbc47d4101810e022c35086bf0d861a7c44d88fb124e06cc3b7867880130214436808701160e6431c88fb03661e840e488b707ee0a2400493fd0d4204045d3889b032655740a08bba8013239c4368089011a021c48d913f0ff21cfc8a8889b06ae00242b085730412249c1fa931683930224045837c836702144368089011a021c39e87f722a244fc44d891b0d424ff2042c085011202340d9801b1136072449e93f511f61a2c0e788b711761e843fb913f001a246a0e7d163039d07568b580ec839f18e414487488393006c44d81c9124e451441487a3117607020e4c1b30a76036a0d9c889036624f4043808b0036226c0e4876705460bbc03741c981121e64a8681c1875622da0d9c8890a760e6c04280870116085c493801b075a226c453867904220c543b587670f061e6419e88bb027222dc1e5881d000a08041d3923d09ca0d320d4c01b1135068e00d846c834300341d88206832b232c4f9418f977e1b2a0c5c9c70f02270a0b7c97d2745059e2118425006a333a0aec5f50bf211820a9c3091399053e070802b0f0228420a5c9a30f02269a095c035216a4d52089c02b1299004650f801080af1aac02b40f9872a239207acd5f0461035601589dc819b00ac6d940c780564b6a060c9b503b502ce01c8a3c814b0774a0e40a38b0a2c4a04fc0f9261501e6357815c80db00ac53a40658452018c146404787560192021d24b1c3900de36b8038802300dc0b3400d8086152c0068891014a00440a585c28023011c006910b0cc648d400889f703ae3eaa008c043003602940238011001a152c44886b10a661a340368d0f1e4e425c140814b28ce42340eb852d09124a644fc8da11902060c09b83f3035d01b6023800d2216198c91a806d076e3eaa036c68d0086006c05280470a96003435885330746052ca33908d090a47d2023c0430022152c006910b0cc622443bd86b1014a48d429988372242075c076908d25ee575c0e4946680870044006910b0cc6152c3bd86b1014a48d40c78b6d250e010c34d89f70c12523c076835b0391010e008800d0d6248d49438b6d014a152c0218047069212240634047808600345b680112216198c2a588910ef61ac491a88370d6a075c36191748087004400686b1246a1dec9438b6d0a96063c0cf910b0cc6224405285330a5a14a40eb948f0d1a03b40078f8306a200acab38109021a141c7e0804707fa0c041278001018218142bd82cf008604ac3848ec1085a334a023c00d0a96442c33192350a6614b40eb80110ef645d4363818f0a5213d455c4017a042357a008c01b001a152c35880a5246a14cca748011002e14b429481d700da) (ReplayFast.packedGroup 6 0x17e47e58315066a4b0c537419794ee4e545ab41318d66038c00d8a39024e002c5198a270d62038457c8a0e82431acc071800b001a4cd4358812700361a8c0909547035e038c07081db0bea04c418a87951f9504c6071821e82431acc07186b101c2002c0ed800d266a049c351868902620234090863f1e46425c0a08a8124aa2bda0cac00d01c60fcc2fc834727521f6c993946a82431ac4359800d01c64cd4005808d01c2076c09041318d66038c006800b024e2df45ba8b6b166e20e422481a282432dd45408b6115ee423c4ed40e3808e170a005c127001a006c35986b101c24cd40058b7d01662a045b08569264e1f6c071823d166d038e0068b61003602cc09386b101c24cd43598a81264e1f6c3b987ed062a1a8c348863b08c210449c991950a260fac09c815920ae038c2d3400b8036002c0908131032a26842ee9546832b003499a86b101c21acc0ca8063134d06562b486a3062a20fc40a8063138e218c4db413180c62762090c12126b20484005858913b10486006800b266a1ac4070801b0d661a8c09081310b122682098c1210c8a15a40068131062a1c64412935f0e7209d446c8cef038207fa098c00d026104860068121032a04c6539813114c106562b483150e32209439c86db0639048600d95468017003499a86b101c2006c35986a3001627ac5168197147215a40908a15089229ac4f983ab2a8d04862b4800d0036524c36d8a070cb20e3c4aa819513ce27ca005c00d266a1ac407086b30d460484a358a730c8a04c45309493043e1ac407085690d6619641c7895f00162902098c6450ad224b4411882b0db60c5c52a83ab1481048600693350d62038409386a3062a07ec0908b3516be2c7c0989280824315a438c86db104a1ce4386831d075604820fdc315001a4cd435880e10d46524c0fd8b5f0ad21c6436d882515c21c341c78aa483f71ac407081fb0c8a4d6449f827a83f70c5435880e1001a4cd435181fb03ff345c5b485fd0822273a0fdc6b129260c54006933501c2049c35181fb0bfa104436d904b0ad224fc13d8af483f70c5458f836d0ad2386438c92290efe209432c838f29621c344b04127801a006c35986b10d4607e4070933514362cec5348b4f062a049c5a68569107e20544318b04824f07ec0fc8b4f0d1218d409394590501049e0fd81f90036286c35981ff169e003459f88fd266a260c36d952d07562a840f1877f050a082446d8139024d0a160fc81fb169e07fc4e0800d167e006c50d89830db654b499a83ab1542078c58287c306c20fac142937716490a160fc8b4f0db654b447e827a83ff07e40ff42818db654b20fdc1f903f607fe2c493f083f71ac40fc80e1001a2cfc3598a691676006c50d8b450ac6386440489c104224e9c58241f9808e4e3a0eec5f3147629720b2d3351676059454d41db8ac615a45b9416594de2d5c18a9072829b07fc37040b9932625544c4929b12bd021e5ba80b3156e4edc3dd406d955a08444f9405180364aea023c06d00ca01b41d680510ae215d41d58867008e021c31d8659001a524c29c83b1075e0f247c1855f08a63d5c3d691390b2a2a4a028c06d010e18ec1d5865903ba1a7c00d8867044614e405c83b100a213944a740518bbe417402882688173021c03686590c760eac0ee801b044614e4433869f017205340ba808307620ebc4b6921e829b006c0fc940c8173088418995d702e9011e1d683ab008e01b40fd836107d6021c32c801b001a00dc1b486d70502076c1c08a67147e050405c404780da15cc04381dd0c7607ec50f80470daa18aca4683af0762132427d8948808f006c03680870cb2011c0fd83db0ae60a141b083eb14120e5c31d814d0dae1184036801b007219742b980870cb2077431d8223001a131c35e884d0fba18942ef8287167a26040be81651b410a1e3068ef1131505960b285e4850b1aa43528a6513a618344ad41fb80da08840fd806d1efe1b4ca4641fb80da021c2b9863b1936115c50f861a810f0774036869f001a006c14683ab075a021c31a857319362a0c46281fb1efe518a043c3ab075a219c036828d041200341d8828500364914043428580da0a34117839b07560774006806f050a098492886c5050e43c40a490ed02e90a1e0378263045e1a7c00d92bb0b4107761d581dd050e01b41468221052b1b3c7bf948c83bb0a5400d86b300da0a1c14682090d460034043c6d700720e04043828103b60da40ee8a66810f00e40f280872042258a14ac06d050e0a34006839b0a760eaca2f83b124a24624368923c850f1acc036949329ce09ea140c03906d2257213dc539075e0ec43688ad084db18d413d8e8a846f0e6c50b94d480db01b4006922b046e0ec4136923d0a9e0eac8e2426d80da08dc1d8922b001a0eac06b826d15f6437a136c06d046e0ec400683ab0a760e6c34492bf057216da11bc3b100da08dc00683ab1a3a081a11bc06d001a48ac1d783ab1f06194c91e80ab28f101b603683ad0f0208dc03886d71322006c01c860d168501b61d68781003601b211bc3ab075a1ac4006801b0b121dec43385df16aa195436186c90ab2234c1368281024608dcaeb92a902e90a06358827f093e006ca5d8ca884ff1dec27390de84db006c462846e80db1b5c0364005800a01ba128c6ab1115093e16982d51ca5092e27881e2848f)) (q (ReplayFast.packedGroup 6 0x10ac04940cd8d3e035a04acbf5053a3042049c0d1006e10b4047829d1832099c5c5408faa762ffa016cbf9053a305200ec69f0d4200b4049801d005e023c20180cd046a025406c80d11759036634f86bf0d82244406bc011034903465fb829d18250256066869f0d7e024c34580950c62233c01b887d10fe21dc99d8874819b037c017841f0d3e1afc3608911119e034401b86c30b7a13a4131826114390196604806524da3142065cc310a162f32063c5c303ca00ac619407d81d20364075868b0d7e003c03e40c3985602be219803681534cfc4d940918b562e3c0008bf501fa10c48118c2b0dea173c7ed926d186902164cc80dd0d161a24087800f282a0c4203ecff50c5501ee21d8c3a80cb302462885bb188500e65c48b930b762e7201bc97524520db403e8a0f006e25dc582800d161e410c1d58a98806f00dc10b8300806f0eb458f807d141e0eac54c853b08c20e6c1b68a5d0602003406d8659161e26dc57e8d050326025c01b87850f3e405c6888c78806f09f43b687c9104a0a8c23e870d0bf63caa012c289072a18e401b82c7227a0c2c11380250d320254042402585120e5431c8037058e089c89e830b0122009201bc08f015202bc0428025831a06240c340178c6e19741604011806e005c0088419005614eca408039060100460238037002e006c032853b01c603dc11694810c220c046198183002202840628025029d019629d80e3008e08b4a40807080730e847c8853b2902002c01c8c331e6a0ff41d98c331e6a0eec00680d7150e3c240f5925d15f62a1201cc3bb0a765204006861107720ecc49240178dae005c023800d03b1005e03280e3001a011c005801b01861b5c922803903f201ec063869f0c6a032c104857d14a2005a065c047003601dc922836107d6172a063c1f9008e0194063935280f7011c00d803900ca038c2f981c300f6019407180470be6070c00d8039248a0f6c1048016818701940fc80c30dae031e023801b007201dc9cc828b0db24f1c9bc8acb12124e8a061c03700ca038c46a80cc80cb0ecc03240b98dae011c0ec4065808e006c93786d7008e019405c8231109a3e9c015828d041208ea05cc04701ea0194119800d248a011c118884d1f4e212c01580370016405c80a813904120fec05c86d925b2216445c40b9943e1a7c28e85731412139c0558327247a4f8c0dd4065808e006c118884d083200ac121403780ca106405c803680cb02e400d8047001a1b5c36c926f26f24e14032938e8173011c00d80c680cb091c573405d8a72244201bc047003621aa008c0650195002e01b801100361ac4093800b01c2289c50a80b3141e4d6c51d400b8022002c48a803704f6006c9ab4037803600dc008c00b024e003435986b10d461a2400d8011008e017406180b91086005c10483db06c20fac090884d0fba3bc436b81d882431af4063c6d700ed005e9be937906d2005a061c68900ba00440238127001a1acc0618f3503fa031c36c8ae3149a091c4b540cd8db2011c8f9405d80ba004400581270d661ac434480cd27f2048c10486d9008e04840988a451492343452741318db20da418a93130eee1e1c564837704890486023800d158e2b8c52693130f0e1f8c7f48300819b0174061c011008e006c35986b100f74d4c36b86d9278e4de405089bb15dd017600880470016049c006801b0d661a8c3448635051a082405c943b0dae357c02e832500ee13f403d9020817300440238127001a006c35993850dae1b649bc814100ee3e2c573405d8fca1e2498993788023002c00680b9019a030c1b08b7126d600441d58589028d004605c800b01860d841f5800d019a4cd435880e1024e1a5409088f3002201740a085030fb647540f180f482431acc35880cd001602e400680c306c22dc478c936b1eee1b3c4399261219e036402990fd04d1030e05c80cd04520884104800d001618d499a86b101c2049c3598689024204c4061805d28763dfc00580b90c6a1a441148689024e1ac407080cd001a1acc99a82090242099409880c300ba50ec64d822f291a1b3491e8101289a04e427f8ffb01e904c6110822907560a52061c141003623fc062807701aa030c0ee4121817203341148209001618d435880e1024e006c34886891d16460c1f58c9b28760eac81c891900ba0504003875102aa1e4c03b405d931226744bd805d250225da066c6cf0172524c0058635001a1a448dd887302623cec15785a68173048435880e1024e1acc1808f4100e2104405c81a507fa3de477d87e123d2059c4078f071d624a442da81968173048435880e1060210440388f410016049c006801b0d661a2429c8637139203340b280d3032a02e40cf8843141239d499584031d2e014ca308cf92352499470940b987d61044aad8f791ba61f6c8ea81410171065606985390d62002c31b89c908e21a2400d83bf28b2490caad8a091cea374c20190c100b2363a0b2c00d1df60fcc5ba8b63035e51649218993155a05040be8dd3275e38fa066c1270d6203841808f4100e2048429c800b0c6e27243448d070822006c2ee8f35212e05046e9904711c63b9c77d83f30199048600686b101c21acc35181648017048400585dd032a1394273921e832b002c098c53918ad002e35980e300160c0409886b101c2076c0069335024e1a8c0d28197032a) (q (ReplayFast.packedGroup 6 0x98c12e89bf1a8e01ec487805480f71a7c01b802d0092351c7ac86bf0d1626fc3158263086e069461781230056024c2e1405598762fdc6028c4101fa557a024c69f07fa00b47ac8075006e351c024843b019a30ea024cc4d189e015461f402d8012007434f807b04c609740168bf9180e01243088ba10b56003ca61847117d6155486a807d175e1bd41568fdb2b823052024c07b04c600b45fc825d180e07bc3508c2b005600fc00480370d3e1afc6218da901fa0ff4069904f08e21bd437b85550e3e1d345d780492a422f0c65495d7208e06c45e790bb17b900b603d8263001200dc34f86bf086210b404a8bfb187630bc01f83fd01a600ac2388555005a548465480d902d62f4403a86a117da05d405d8c7a81b31a84617802b00ea1b040e38bed0abe31b4a0880bb833e411a04ac037085a10c403d82630be6002400e82ef0d3e1a845d08643001e530c238855500fa0c24042815100ee060c33d917b106902166148495175501ee03a8009006e1a7c01083fd08e201ec50e84950aaa2ed203dc69f07fa11c40048037087610cc6218073892a15545d7402180ea01a40db4009806e1a7c34586890d420a5c004803d04c24cac1318255269e108c04a4009852e008403d800900fa3ce47ac90eb1c3e008c2d580b716fe2e1c5c88b95231211c4042825d137e2e245ce812b24da2e2c0398754810b00743618b55010902de03e8f390046387c875810f006e034405d855b01b210e45da8c53016e2fba06cc55b021e2eb45f48c3d016f02dc0e6819f21ba021205dce1f0b563ce401184c1021e1b0435f825d137e351c09584a5016e067c087801d01b23324183905d21d2075c05d40d9821e48041df90fc81a3010401f8bf681772f9c5f28be3049e2f248598bd480fb002400e80370d3e1b0c05d861100fa2e8205dc04f1da602560de806980d236fc5c94069885610cc5c8404f976a2ebc2198b7e80131a7c345868904ce096c04785ed0012013c0388bb4809f013c08040098d121a2c2f6869f00e21b0436186bf17fe2ed46068c47189a3b4c03481ef07a630fc0268008811f096c133801d0d161a243618e1f0bd201f65aa8f6a80f7008414b86c10d7e00b403d808f04ce096ca2a807d189e024634f868b0d124bea047c07b004200b414b8037011e2e5c6218433189e097404a8c2e80f700840168297006e01ec0479553052e0084016807b006e1a7c2f9825d012a02443084095852e008401681070d8200ac04a9343016e007ca08855e812b0a5c010802d011e041c01b869f0d161a24350923d0a7e0014871818302a203142f884ed07e631fc0a7408f820e1b0435f8f592aaa127c05d915b004642ac91e407b8d821afc3d6945500f601f67ac9555093d01ee12d82670d3e1a2c34485ed00f601c4623407b84ce00dc36086c30d7e1a842178c3302e648f405a8005111a01962088a10805b00dc360869f0d7e2ec40168bad07fa12942518baf07b210c4201805316fd00b601b8435086e2ed41338b7e804300b404b8297006e1b0434f86bf0042019403e808f094a0ff404a80cd00f62e42066c439086a2e5a04ac69f0d821afc04b8297005a0084032807d011e12941fe8f590d8602540d2812302e6071204ac2970d821b0c3508c3b187211d41a68173024625ec0968bc0811f17cc01b86c10d3e1afc6218435087630dc04a8b9280fb17cc01b869f0d161a24047807d186e10e40688b9280cb008404b8065011e0374623408f85b6007436086bf094a530c41e40658042025c01b86c10d3e1b0c35f8065189e311c25283fd187e10dc0d28b9b069a048a032c021012e1b0434f86bf0d42099c03284a7011e2e5c5c78b9108f2069406a81230127001491e408f806e1b0434586bf1b523d644df862b26aa00d4855855e80cb025c360869f0d7e0ff423884a509462e4c5fc83d901e2408c47186f717861c0c4868bea80430b6c04b80370d821a7c35f8409011e01d40788433085a10c40498a1d18762fec12e83fd0946408c1ec86f508063f6c01094df00c9024e16d801d0d3e1b0c08780d900fa30fa047c06b012e1b0436186bf01260334047804501ba2e6c03e825b187e30341e781ef001305cc2ad8171016a314c5f78bd3039a0454285800881bb043c16d801d0d3e1b0c06cc31116aa1842066c40905b600dc360869f0d7e03341338b9708522e441fe84a307b2100c010828f0c4e2e82066c0370d821a7c35f8c4f173610a404a8c3e8127025c01b86c10d3e1afc2f9842b085e024c61d8b97012b0ff4069875b00a62692049c037085617cc20480970d821a7c34586890d861a8403e8b9117ee096c0b985ed180a2f040e28be90b62069c3a9407d821e0b6c00e869f0d161afc1fe875b09060a3c315807d21be3daa016c097006e1b0434f868b0d121afc04983fd094a00b404a85f308660334068c25b25f503365c5829d170d025636086bf012e1a7c04983fd094a00b404a8011052e00ac06680370d42034406c8183018a13b403b923f26b1036634f80d307fa007436086890d7e1a84346830f21be0eac7b195d7115e2becaad84a302ea0f641f640d1803a00dc34f868b0d861a840a88b57061e437c208892f01c1033636086bf0d3e0ff425280370d1618b42bf863108ba132c201848300a6287452c86108127025c01b86c10d7e034406684a5005a) (ReplayFast.packedGroup 6 0x1be497290248007092401c8021003a1b0434f86c30d7e1a84027804d0bae178c6278c5505a212c4338803f17fe4b94a5587cd00b630cc01d8c3f176a129c05a80130e4a11e400180a1025900fe33882d10d3e00fc21b8c3f07fa55542388947176900fe01f948b0dfe1f648d6404d803a013c01c80210092174412c803700ca0134624843118a10196aa28bfa809b00dc34f868b0d7e013462184bb085a30ecaf883fd0dea1bdc23887a70e0631f45d895210c56312c7be83d3089a185460b404d8d3e1a842188671009a30aa027c0390042007434f86a117362e5c2e88259173a2e3c5c38671009b004c05093b68093287401b4039804200740048c2518422e342eb8c1f086200da019d29700ed00860048021171a0074610843b006d008600e8033004219ac33b8c510bc602bc62140218066007434f8037019a10cc21d8c43187641942f183fd2aaa017c6288471176200845fd4033803a1a7c5cb8677006e03342178b9117260ff4aaa90650bc611c45bf805f173a2e1c010c2d1128d007600e85f30041008e34486d4803b008c29f801d00121a7c34486d504e610743084023804600742ad803700121a7c3448c5317fa1b546118611001e17442d58c45181610b469e8c3d2a462eca011c69f0d122e6c3088b850ab62e6401185d10da9008e0e6869f173618442d5801d170e00245c68b891a7a08645bf84b529922e52010c01d001209ca00ec20909aa1a7c350801d006600e45c8803700421024011807702a2180c01b869f0d4205443dc8592804300dc0048c1d01f61a7c01082590c2230142d582cf28f62fa43a383c103d2156c0e68c3c80731a7c350805f2a2200e45c98049007a0a5c1fe847100e500e6026805f00722e541e984b300122e34a88803304121b0434f868b0d121b0c35f86a1006e0ff499584711222125401e82c516fe09d402785f304b242045c4864300460b9c0a88323089a3e0c3e08344809f1a7c3508b9b00460192026c69f07fa1a7c3508033009200f414b805f2a22002423884950aaa00dc5d4804f04b218445d285ab17460f0417d404980be102a01cc69f07b2120c2024033803a2e3c614805f006609646199511018500ce00e8c29171e002434f86a104e206e49958471010a00f414b8554803b1a7c350802300662e3c00e8c33087200da00ecb8f0082007461a80091836096400080391eb230b42ad84b718622f9c0e6820480731a7c34586892101007600e80230071007600e8b8f18560116216803680731a7c350803382a2060c016c3f3006d008e0049296803b002434f800f04e2178c0fa88ab005601c4619400f8d3e0722004c6c10d3e1afc3508037003a00b401c82e1009217cc004800f099e4d3482480231722033441e94c3094a09bc15a803c804700e4007934d079a008c01984cf209247a42d58f5900120b8400e86c10d1e1b0c35f86a104c256e4022808f150a44542528157055a3d9c00684c700d230a40008c1117ea2f640c7804d101501a60078045011e0c2402480370d3e1a84032c0770c060542022c039021600743608074801f002402485f3012100260248039005a002400e80370d3e1a84af1825b04aa2e4c0348b87085e0ff40698b9708e212540078b7f038e2e1402291131206067caad8b808093012412e8049005a096c5cd40498072002401b869f0d4201248f48055188e30cc01580650612062c208814f1399019601b86a100ca031202ac69f0c21012601c802d00120074360869f0092099c5c78b8900560154184830f02960d4c5c190c500eb3c042af4055805600b401b869f0d4201dc0a8818307e62e4406986d7043e00ac01683532bae2e0a024c0370d3e1a2c34486a10bda4d3c606803307ae30fc6198049061206ca024cc33005600b45cd810b0072002434f90e302960d4caeb8bd2807301d401680370072097412a825b00922e6c5c7806900561d6c16e403980ea1a2478480750d3e01c401c826700ea002434f86a1188e31546068c330b7628440a781528073004403a802d0d821afc0708055139200e203ac02d00121b0434486bf0b5601d4131825d04ce086c5ce8b8717123d640f7926d172a1d5480094231716004402a84a52aaa0ab424f812b1e7101d634586890bd201244764055805a1a7c02a40498d7e1a2c7ac862b005a1b0434f825b04aa2e745cd8b8703ca0124252805587fa06945c8404983ca00b47ac8b950d3e555492b8b911716162c30a8b72805b015401686c10d7e012425295551eb201ec88a86a1003a127c260926b1e7200cc011815700ea1a240b494110da9015601b8055087200b435f8f590d8201242529555093e3ce4019868d00f6445400e84c124d61a3c1568f670eea0ad406880230d42055c1e689c90b561b0c4df85e3181a02d45ef880b1831015601686bf1eb21b0402484a52aaa127c79c80330d1a01ec88a801d098249ac34782ad1ece1dd415a80d100461a840ab83cd139216ac02a8c1317822f6c2f1811703e6301203dc02d0d7e3d643608049094a555424f8f39012e1a7c350803d016d015601686c10d7e012425295551eb230e434f868b0c56310402a825d24ae30fc5468c1280ab00b436086bf00921294aaa8f591872310425b849f098227242d58097003a1a2c34485e9180a098c16b80b724d6071c04f8be8809300b434f83fd0092)))) (q (q (ReplayFast.packedGroup 6 0x4645408a77110a27aa017c0011e69008e2fe8036803b0004740401386723572004c0b91a2e00040118b63003a004c595800907e22dac30184d923aa14ec9fa83ab16d208dc33f80970339008e000801d0c7a4fdc004401d96d6073c00e80130012064c01194c30212081a011c093001100761d591d480272dac99a8b53002629cc1d681ce802700040048f351396006c5168d170d5e1b6c574839b0cb2341c5b18b690c064b82004c0090026475200cc4d9006d004e36c91d300130eb4004801300322d8c00d8a2d131a2cfc68b83f30c06057c108858913950066009801d165618ec00d8a2d14e60c544c68019167e05045a993350d5e46547c487db04124a4a00cc013003a2cac00c838f292500660008013131a006c516801d165600dc0118b3f028216541f58a730c1e038435685f30c76002400c89cb062a245c554800b15aa131c1118b53029a4e442088f890ada15ac8538dbd1b4a083c26b84db047205e2011c0010026183c070801d165618ec00d8a2d14e60c544c68539167e490c5548b53028246547c487db04122b14128401d802600644e58013167e345c009898d003628b4004814126360fbc3e387df068d00660828137045233bc2a3954a80271b5c004400f87ea0a4c2874009808e2daa001c223000d000600081710005000600c8013001e156c00088ed00121a7c01b807118aa2f4c6128c4f188e0b4425880670ce2040c2148c3f07fa11c45f781cb0401003e00780138032000400180090d821a7c34586890d1e1b0c35f86a1215a469c7ac84cd006e156c315849f215600bc1e58013003a097c1b285c316ce30a461d8c410ce201da00ec0370032000434493d10d8600241e586bf0d82127c000868b0c56000c34f868f0d42020c1b780c7049a2d9c0768c29187215340944013801230740098c1a80330004011400f8002000c344825f04350006008800302e6000400c86a10d8600241e58183001e000c04186c1003a157c26282ed03a9007600180010d861a8400483cb0306003c0418f0080331a84361800907960064ab186a100021b0c00483cb007d006600180010d421b0c00483cb01021a7c00e8403079a034caad90650056060c0a8803700262ef45dc8bc301fe0f040358a55140e25bc18a81711fe203145db8213041a056c6bc87470031007635080010d8600241e58003006e004c60e8be90782558c0b98bc0801f1a7c36186bf00ba3e4482a8e488003000c34f800f185e00dc0008435085e30a4a898c2a8003002460d800f185e040c001869f1866184412f82650b56173c0008bf518560b3c0f784ad03e205c45f381cb1799003e2628003021a002460d869f09d20074132800f0c222fd4615825f0b56000469e9529175602143ae94c9079e1ecc61684b30ab605c4065841a803b1a7c35f86c10006043426284e9122211c434586890d8630cc038801d1852021402995110bda0bac0768173038e063c4818be6803b1a7c61980710b56000c08684c509d200dc00486c10d861afc350842b1856178c0b9800104d6063c0b8804b1e7212945e683cd007a0ac408a81f31821004e34f86a10365000e01b8003001209a434f803300262e4406983fd007200745cb810300062e2436086bf0d424cac02f803507ae0f6401e8b930946058415884ad085e55745c58b9b170218445c785ab0056223415481c702d650445c1850b1731004e00e8033172e00e4004869f0d4210a421a8b93173618442e78b9d0ce22e3c0158077002601bc1f981fd169d00ce01c8003003a1a7c0198c09059e00ec61d842d019a310c62786110b56173c61d8041001254e4360868b0d7e1a843468c2f0056413c37a8fdb04820d4c5e88f592352312c24f862b0a5e4a5c094403b803a000c0198c09001254e4360869f0d7e1a841fe80d30092310c2198c4f0c2216ac01d932b00be00d41ec803d09460584158955b182e2f146cd8fcd218d00ee34f801d189e18442d5800318120024a9c803900762fea024c69f07fa00740018c0900721b0435f83d72aaa4cac9a28bb114be2fea019c03900061a7c21b8431087600cc6068c05180e0ff4aaa903b052211c45d28bf1181e0b443388946806710c421b8039003a002434f86a100924b9430885ab009a30a46d485cf188219c4019404d8d821a7c35f86a107fa034c995805f207600d41ec803d094605841589047182a2f0c6cd8fcd20d90126001800904d100eeb0595288073000c00e80090d3e30845c68c012a7200e437a8fdb006e10dc218843b183a307c612903b052218445f98c27296d00e681280092a2a307434f8431183e0f5caaa88e31ad5000e00e8003007601540048273185e00ac01c403b801200ec001805504e500fe36d80768077000c00480390056306c12c802b186619dc00880e116821a8434f802704121a7c5ba856300560ecc55b90150efe09445b0403983ea000c37040218022276a001c01d00121a7c36186bf0d42008401c800300762e6c5cb85d70ba209645c98b9d006e2e3c1648b87085219c45c880b300ee034c02c833700de555a01dc003052e00e400e803b0bae174412c803700ca00fc6288c2f05a20f0c7f2403f8d4210c46248c2b05a219c47f283bf00ed00ee004801d2a72000c14b80390042313c01d8c550bc6012201dc68b0d12190c16886710bce0bf401f877917fe) (q (ReplayFast.packedGroup 6 0x2a41d681250076026429f854f243e020c0ba8159014a04bc288803d0de21fa204cc01b000a01140938141075a00ec05483ab016e0c5c0948143027a01440b0858902ce036c07d801901223bc49c887e10fb61f243cc847b09023da4854844507aa02640bf827704f2080a093c01b000a0eac02280ab01c60eb4092802700a214fc8224075800a006c1d6812506360144055817d021e16240b3924918f2040c3d080db0fee05ea022c045061e001404f81270b1204e4028800b075603a40cc905d0a9e058c3bd80db02b602f46a7404580360374002809f0b12059c09c83cb23fa0e3c061805100160eb41d888c1029606640be81250f3e3e643e4853f0abe036c36a84d515f64ac4542810702d601d4a808c6f008a3502074c0e90369036e29c855f1d7e139490f40a782de164c06e8d1f021d00161d68139288e14ec002855f2832013c24c867c804f04cc81880a7004e139475f812d21bd009e0538027026640c400080ab01124ac402883b10756038c0cc8d70814f009c00080a70a72157a053c089020602bc05580dd0122157c0758ef10fc21f943e4873f261a06ac28b8d57219a39ba013c001026640c41d680df0166014405780ab025a04ac06e800b07560ebc1d884ef0daa038c0be831b208a53040e6879f0f421db439e87f7227e12d401c810301123c842238027035a28e413a8731027e04ec17b82a303da03bc1798202807314e45684027a27e110c2778f211472224485b80e1010a009c3568d62800302cc0ca80510352040c0cb80e3015605f401c86c501ba002c27780db14720eb40a880e1113204b41d680df0d5a065c071831b0016437ca60879d105615842b180852a964284053800082a31dec82c806580ca4c8206dc19701c64db43fc87a3075a530406f4039832e038c0be80b30072036c51c8085020603740a884ef0b1906a6059807b032900de21e8036834f104401b41a58c0600da0d1c51509f1068628a846a833314540cc419d8a2a3ec2004c45d001106460c8800881d714cc00440b18d8e02c200bc0eb002d04762b9826c81cf047401b40b18d8a02c200ac0e70029066e35888d2832f02cc1d581958db640c20c9c0d300f654b2030c061015d063e10890150efe1e640e8418d862e0c54063418b82be05440448d6c8313199c0b041878d0a51142c887e50d064c12026c63f009906160818211295d05e6a9686db00f90036006800909de006c059807702c203dc98e83e301ea0ecc05d401d81fa1b6c07f401180220072030c01100c1021600880848077004401d4033802200ca043c011010d01b6008806c811300440444171802206a20b6c01103a505ae0088a8a824b00440924119802204620b4c01103350556008815482cf0044231411d802204720b2c01102d9058600882c281c30044070415f802250920adc0110449055e00893b682a700448fc4151802254f20a7c011212d05360089562829700449f6414780223d52098c0111e9104b6008889c8257004444b4129802221a2093c01111f9048e008894482430044461411780222d8208ac0111549043e0088a26821b0044544410b80222bda083c011164904160088a608207004450a410180222c9a07fc011159903f60088b3681f700444bd40f780222672078c0111295038e00889f281bf00444f540dd8022286a06cc01114a9034e00889c081a300444d940cd80222a72065c011156d031e0088a408187004455040bb80222a0205cc01112dd02de0088964816b00444e340af80222682055c01112a902a60088988813f00444c14029802200a49a58084812b004404f899b001a002400d8a39012a2ad40be8b5f169a25e48ca90850fb502860068f9f0011027e0088095013e02848ec8af50cb2028e68e81a08143004404a809f001a2df436d8af5009e19043009213105d027e008941923ad025600883ab23ad014e1d0805280ff18dc03f40938ef60ee41dd800d0a762a1c7c1809481230fbc01b401d803a50640428331003a00ac0c1800d00ce00bc06a812907ea068a030c02b01510076198801d0736060c1ca806101090076198808501220eac00e8183018a03541fa833125e600dc03b87e10db6180c407929513650246042833100de060c030c00b018a0cc401b83f300c249a40a787e10026203c0518077042246944ec406f9f2214ec037800d012602440d0409581560d749284085810a482a049c6010a9e15441d7874f01d902160428093132614f41cd8035001a0eac30092130aa24942049cb5707562ab4006800902fa006c51983170b1227445a2814103c102161df8589012602144c9801b14662d140a089d107562ab400680948127024c4c9809f07562ab204fc01b14662d140a0800d0b12274404acb2d013a2dd4004817d035a1cec9ae8036812724a40474091820e08da047c39b000a207400583b105ee1b52042caed07360206320805280fb00445a7407b8c7e14e401f4075899e016a039c211067d01ae2a881e680d32b7c36b8ae080a30034004400180020142033c00127f1019600088c480bf000407b405d80024f2a02dc0010ab1016600093fe80ab0004683405380020ea2027c00128b101360008f22809700047f74049800252ea023c00129950106000943a807f00047b2403d80021a7201dc95f0d5e262201cc001030900d600086ca8067) (ReplayFast.packedGroup 6 0x2c36a814b26e9037607e80330209033e00d86390102065c1c983ab01de00d2040c58901e9017e05d86db01b1003e19880d1029a54b410883f5067a1a143c387e3001d00ce29c80ce803f0144238803300fa01740658471027213bc02f80810886019c00f86c7073e02cc18b80dd0a2e024408b905901c21aac0d38f8c81bb032c08b80911ef2094c3ed401f827214ec0e281bf02ee146c29f923d2312007c203819c810313bc29d90fb0a3e14fc0bb91c1037606fc3639129247a04248cc94c9098a18ba02fc05d019614ec3f987830fbe017c00d80e7016640541048157010a463c1b04033827203f403e853b012a11240408395006607143fa80970f92024423f408181fa0254224807d09de001409c80cb01d61dfc00d80b300ee045c18b9015010205dc7cd936c8103082405983170a7647040df802102ae1b1c13e808501ba0202075c0fd089214ec7ca881f21f64db429f8177238206ec0df80210d8e485c13e923d010a4854769921b158900ce02e8395012a00cc0df40e78036048c047807681bb1aac9714075aa5a024427e406b80a213c40708005000e085c035805b88e201d2025c04b00a20eb40028117017613c4357805b01c2280404a821701ee01ae0be809d03c61cd40d6405b86ea016a025c471062e0eb4002805100360dd4042800704221ac43bd833d0f0a1dfc4128799242e0de404a827500ca24e2023c64306ea011c02580e100b71dec35883ad0036016c96540478c860dd402380950c8a0384920877b26a21ac400d875f00b64b4a023c47100a2190c1ba88730c6a0dec0cd80e108e2190c1ba8645012a21cca46804b00d61acc36a8521008d01ae005889f00d61b52025c6430c8a0254a46827510e6110c2388051042e012c03ac0190046039a025c47102fa19b48a4879f0f421f243fb847d0a3e13c40aa403986ea01440099217012900c606e8585025a14e4028813320620014003877b04fe0ebca368039021e14fc7cf87db1f2a3e1c0bb817d10aa02aa013c0b30c7600c429f8027009e0652018c3750062038431d8051016603740a580eb0886416404a815f1f8206542b886b10c76014429c8375025a09fc32c807528da02ac111819902fa367a018c0af00a202cc0a58031012a1c3436d882720621fdc32c851b02fa02aa018c05101ba052c005863b06ea28242b980eb08862ddc0258031034503ae02885190db61fcc81887df000a13fa02ec8d500b9033e00d80bf01d6006c0058315019e02140438113012a03fca96844909de046408880e0823315a48f88738822314ec0a680ff01721b1476d8571026e4c541118110819f0074075817909de006c29d83f50db6033c0a68095034a4ea2089c6db003614ec07e80f700fa01dc059816101d6422c27780f5076602ec04883e281df033c04380850a761b6c03e882d0019033e00d8087010a14ec36280ff021603ac005814d2a5a13bc1fa850f0fc2203c97e818701c20844a83834101a20a240a84087810e03bc362801b0ae614ec00582230172053407f810d019e2464088d28501a103be04380ef019e03d207cc0b70282030a077c0c90d8a006c2b9853b0016088c48c86db01fa03dc0a992850041032600d80be810f006c04380bf826640c2043c01b0a7603ac043818301aa13bc05f814103c61f6c0489444817f02e41b38112810f03ac29d8087017e1b6c05c40bf81d602c608d8178810f03dc08d807c81033b6c07040798e2e021a01ec1a30079017600d8041005201740428025072a014404083ab076602c405d80fd016601dc091810b02ae4c8c18a87850efe1e243b68f950f16045c03c84f10d5e423c3be856701c222443bd853f03be0ed4076851906aa03bc22281f705520a82058c3ab032a010401483b3075601740428011003a1b6c06c952d07ea06940b740878a7653548c4923c80e305b40344029804a18dc014405d804a00841d5803b8db60342012c3b3005e00941db83b5072a153c7c880ed0ab614ecab3817306160442012c00b0daa190c29d801b032e00ec008804100a202140128565247a052c07c80d707fa1314aeb80b102ee0e2442d805d1db23b74700850b02010096012809480770e54477403382ee00ea003c0e1010a158c00d8071000e01441d583ad021e038c06f80c109e20c6c7e5802d01b9001e04280e1000e162403880330422158c1df805107560eb405a818d018213c47e5802d032500ce2b18005232e163c40488130f1201441d581151c3205a2003c0e1010a05742c4801b01c202142b18005024e001c01080870166055c05f838f232e00441e5881301ee0bbc06440078b12006c070803300de0224002858900de02f400380e1010a006c0938611117a40e46c5406f8b120e6c1d5806e80670014042801b0b12049c08c83ad0b12006c0428005006648b43c2880f117a4bf208cc589010a158c002802b02560eac08c412b8b12158c00283150d5a21bc1088051117a259c05a41278ac652bc07e81850206049c015886f062a041205fc021024e02ca05ed455017a456c05f9315256253fc40e801f0c5250442e441298e1a0382093c211246201ca08cc0850232163c06341258a9e487a022c045045502960029017245a0eb4063409981221412022c09d019900ee9b68190800b006c00281390b120114028800b075613bc0938141016e))) (q (ReplayFast.packedGroup 6 0x5d2012c01b00ed008e00d8539007e01340288077029e410c0a3401f818603e47cf401d9ef21ed40014007a08602a2001c1a7004600da000c00101fa0144007801b01660c5c08b84f1003a008400f80f7000602740be9249009600140d680950cae1cd40f18006803f000407e801f0002045c00e802100a2006c05980fd001e009401a804b042e05c432180950a7e09f4021403580360004059800f00ee014407e807d01224c72012c001022e0074010805109e2003c00d80b3062e03f4042801102ae01cc04587850f120254412877d01c2017401c401d80020144278800f003602cc18b80fd0b1201dc001806711e6025404284490aca007480b87850efe20947ca86e714063874351937a803b00042c48003003e03f2001c001003601dc028800f016603dc0b0908a8003000c2c4800300021b6c034800f012a0094042801b003a1b6c81880510892159401a8617104620a43c187a3007a42c405c403d801e0e8429d80110d7500d602880950c86191433680e1248214fc45e82e2804b00744798095020a003c02885690c8a1b6c05c90b100e1000e0008003012a0144022801c8033006c0ca40038002025400783750036000c012802b00a20064057810301be043c18d80a3249202aa00cc00500a20254007837501460064a5780f101a611240be80911f2d00660078095007a006401a8829104e1cfc3e5893b274a024404f403d81f605140834025800200940014035812a1124007827d06ea1c3479580e10c861ac4965860f1f824bbc3338ec8804b003c00d809500a20014012827d006a040c01e80ab011224ec39d876d104a0a8c3378f2a807b003c1ba80a2806b003c13e8005119900960028051001e006c05794af008e405c22487850efe422c4128f9501e2185c1cd853b0d02146428f853f02ee01e2001c001001e0dd47e0801b0c82021404a8051000a013c05e814b07fa035c0d293a90316034c141809e800300d4001800100a2006c015800f06ea0094433800700161dec32a8150804b021402883750036018400980e101920c5c10888a30189000600d8003010a00d4015800f00ce000418b8589045a01940704003806a000c31a8573143e014400d802b001e0dd401e80e90b12013c0cc94af01a602f4078800b004a024411189f8807b15cc028801b0056003c1ba8061229e009600d800b00923ddc10e803c800718d4028801b006a00ac0078375052e002c0a880e10006035401283a30306017c04880c50be600640d394f5006d000e01a801b001e0dd4015863500a20a5c005815101c215cc50f805701d200140278199017a088c001837302aa01ac0d38d4f01f500d602d8035001e0dd402c83390459016601a806700360004070803500a2016c007831700b2053c058808500cb477c36d856300a203fc03486ab09e222f47e5405981de016202dc589006b00d402b800f000a405c3bf87870e7a01740708007042e0144007807500b601940f184f1016901d607d824b0201019600280511276016a02ec00500a20dd400d86b10cae1dec2bc83ad119a09d4032863280af003c1ba801b00a2015c003865724820eb4087853f01be13c47cc817d014602aa02bc00500a2006c08180af001e0dd410b80ab011205f40d6873b0f92023a01ac01b032a01740078375006a017c2f9805680bf18d42b98051256e3a2c64d8215023e450a02bc00f00ae40543c286ef0db603440908035003a011c0288317003219ec17c82f300be02440bc405f8efe1e643c287c90c6a15cc1ba848108f60a6c04d8443088a111c1bf88730c6218840f6873080af003c1ba801301c21b6c0688121006a0074023820906c24adc1f585f300320dc43cf80570cf620d43e28481053a42a202bc3710fea1e7c105820f00a2003c18b82f905e60a6414f837f090205fc0c087c7244a205c03880571e2e15043104035801e0c5c1ba803480bb003c18b837500360e8c0128035810a004c0708907007500960439338801f014401a800f00ba03dc1d5801d003601dc01283b3017605e400f8f8a80bb00d400783ab0db602e407f805d012a011636d806909e205e400c80750122242a007c0350766003a012c0450191003e022801b017e011402f808106ce011400d8077003a009404c80e5013a01c42788315033e003c0428003012a112408c80e10ef6183c0d089fb1b26199c33a86731b2a35dc7b58d908007002c00d85730c6a24640014081808a020404cc14102f1020691687870fc63e7c0bc4045875600d601a8051019a0094115801b01c6032c04080b7008a023c3e38783014a03d2047c0192a0211f41f588bd088611240428095216e0d84a2d88728103009405180f4806b014406680250456006c07188b3019600ac0638367021a001408a801909e2030c04885030fc21f249d29501012a023c05b4025819e02041d58024806702ec08586af24a900960288025012a00cc31e8085003a11242b2801b006a190c30b81791046209c27783f50d6e1f7c3e593a50a1e19cc0b040358aca002c00d86d501ce052c29f87f3275a20343ef8179203606242874033804a0ecc00d81970726025401a80dd089205e401980eb104e042432180e70fe61f7c04c41098892280c4968085020b04dc07040eb8036065c01283b3072600d401980dd02f21f8c04c403380360584019816481cf) (q (ReplayFast.packedGroup 5 0x2340018297001e01f4000863f0045000e001800f01ee01f4012808d02a6003404a800100a213bc84581170012032c1d98032801b003c010802500fa000c0a9800d010a01cc3c387e301410036001800f02a60094006833f0f0e1f8c001800f02a6028403e400d8006003c03e820906c20fac006400f8006003c00c83310db654b405c814d00260344000805100aa18dc27783a300e23e7c3f087db0fca1f8c40c87e70f12005401580d9062a1abc3b9833d0ac20824108808506c2168c76d83eb0be6038400e81a70cda144c1a985c4802b52c41d980d88027004c14b80030db602e4a968019001e00040288055208604c2009c6db2a5a0064007802b01b20c540008051045a018c27780e1018202142b185f5005a3f2a007c6db0006006c00080952a5a02e4818814d00a201c40048f9f00a213bc00d90310fca1f8c3c4877301b200aca3a83b301e9002634185650ad20214070863b15763e22001c001002603d400780090056000c31b863f0c7602540648085031e00ea001c01b001e0654009800f001200ac00190150f0a1e1c41287e302f2487436d802f00a2034477883eb00fe02540498128800705e41048317001e002401580530db6014406884ef00e208440428edb01c21aac00183eb0029003e0008013019600bc007401380520102007c021003602cc03e8001024600240158317001e40543bf87870f321f8c08b8f7907d601fc008d4330129003e00d807d000200241048157010a18ec76d80e1000218ec09183bb022e1aac0d38349247a14fc2a783b91f1a3eb4076400980120dd40208029001d002607a80c90002002c008807d0012021401780bb0216008498c80510f0e13bc0169238801302ec1988077024600040c6823f0042014427780710d5e40cc09c8013041240543bf87871f2a1e64a4187e328661584778809507d60024745401389de18ec00987db1de20fac2d383610ac2223c04a40138c761e64a419433215253042b0809504ea05dc2d3929f216d00460bc80c90016000407a818d243a1b6c017805101b2034427780690d5e004431d8013002a3b6c1f580e1003a069c26a89af1f19004e00081350d5e0144277802f045e088400b8095002615cc79685d501c205240d380351d1604740048175140a1fca01ac44307d612347cb81772239005e104827d01e603843078f290ae23f4c056934f07d6052412b84fd289a1f8404b8a0a802b169c1b085610ae2025438c89b101c1000e27e87e10fb61f943db87e70f1240541048edb01c2069c0018581290900461988085002208440d2802d014d002600b863719360994221800921f614fc00a889f21d2) (ReplayFast.packedGroup 3 0xf000a006c00080070006038a003c02700620212001c3ab00050016003800d0662000c002800f0002002c1d580511166030c11584ef022a036c29f854f003e1f6c3f287e30fce1e241d68655031a031c19e86af0ee6049403685110ac2020c0ac822302e9001e000800700560c5c1ba800d00060014028807b0296219c06d853f0a9e0ebc3698f9d02fa027c07886551f3e457c3ed84430f3218bc00840078026003400180510012001a009c00f001a000c04f8001000a01440a580db0a7e4b72007c5890005003603780028013001493f4003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38225 : (runProg 6 (evenMask 217) (s38225,get4 s38225 0) p38225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h92 h95 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s38225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z5347,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z6406,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2677,(R Z7249 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4242 u120 120),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1046,(R (R Z5506 u120 120) u124 124),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z6747,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7488 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4599 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1208 u20 20),(R (R Z5667 u100 100) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6876,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3372,Z7807,Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z5018 u106 106) u120 120),Z618,Z618⟩,⟨(R u95 Z1475 95),Z5958,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u121 Z2551 121),(R Z6996 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z5385 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),Z6514,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R Z7300 u80 80),Z2755,Z2755⟩⟩,⟨⟨Z269,(R Z4359 u120 120),Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5549 u106 106) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1972,Z6774,Z1972,Z1972⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7590 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4683 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,Z6898,Z2332,Z2332⟩,Z3424⟩,⟨⟨Z653,(R Z5206 u124 124),Z653,Z653⟩,⟨(R u126 Z1546 126),Z6038,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2607,(R Z7058 u92 92),Z2607,Z2607⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z5429 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1844 u44 44),Z6626,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2821 u120 120),(R Z7398 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4460 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R (R Z5596 u100 100) u124 124),Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z6801,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3205 126),(R Z7644 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R (R Z4722 u120 120) u124 124),Z459,Z459⟩,⟨Z1320,(R Z5774 u106 106),Z1320,Z1320⟩,⟨Z2412,Z6925,Z2412,Z2412⟩,Z3469⟩,⟨⟨(R Z702 u80 80),(R (R Z5275 u106 106) u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1623,Z6138,Z1623,Z1623⟩,⟨Z2635,(R Z7108 u92 92),Z2635,Z2635⟩,Z3670⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,⟨(R u84 Z1008 84),(R Z5462 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1909,(R Z6721 u92 92),Z1909,Z1909⟩,⟨(R u127 Z2868 127),(R (R Z7447 u80 80) u92 92),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4531,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5623 u107 107) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u48 48),(R Z6842 u92 92),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3319,(R Z7748 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R Z4967 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1385 95),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2507,Z6957,Z2507,Z2507⟩,Z3519⟩,⟨⟨(R Z779 u12 12),(R Z5318 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),(R Z6294 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7175,Z2657,Z2657⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5354 u100 100) u107 107),Z864,Z864⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R Z2689 u20 20),(R Z7254 u92 92),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z5519 u124 124),Z1058,Z1058⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7510,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4614 u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2204,Z6884,Z2204,Z2204⟩,⟨Z3378,Z7825,Z3378,Z3378⟩⟩,⟨⟨Z628,(R (R Z5027 u107 107) u124 124),Z628,Z628⟩,⟨(R u95 Z1485 95),Z5978,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2570,Z7011,Z2570,Z2570⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z5393,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,(R Z6538 u92 92),Z1819,Z1819⟩,⟨Z2764,Z7320,Z2764,Z2764⟩⟩,⟨⟨Z287,(R Z4364 u124 124),Z287,Z287⟩,⟨Z1103,(R Z5564 u124 124),Z1103,Z1103⟩,⟨Z1977,(R Z6781 u80 80),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7595 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4688 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5729 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u125 125),(R Z6902 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5232 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1582 95),Z6058,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2612,Z7065,Z2612,Z2612⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5434 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6650,Z1879,Z1879⟩,⟨Z2832,(R Z7411 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z312 7),(R Z4464 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z6810,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),Z7676,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4934 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1337 u92 92),(R (R Z5781 u106 106) u124 124),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u112 Z2429 112),(R Z6932 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3473⟩,⟨⟨(R u7 Z707 7),(R Z5289 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1634 95),(R Z6174 u80 80),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2642,(R Z7135 u92 92),Z2642,Z2642⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4113 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5471 u106 106) u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1920,Z6729,Z1920,Z1920⟩,⟨Z2884,(R (R Z7452 u80 80) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z331 71),(R Z4548 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5630 u124 124),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6847 u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3326,(R Z7753 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z525 76),(R Z4982 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1398,(R Z5833 u124 124),Z1398,Z1398⟩,⟨(R u57 Z2518 57),Z6969,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5324 u120 120),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1706,(R Z6318 u80 80),Z1706,Z1706⟩,⟨Z2661,Z7182,Z2661,Z2661⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5363 u106 106),Z882,Z882⟩,⟨Z1773,(R Z6454 u92 92),Z1773,Z1773⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7273,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4302 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z5526 u100 100),Z1073,Z1073⟩,⟨Z1960,Z6759,Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z7526 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4638 u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1232 u120 120),(R Z5693 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2212 u44 44),Z6888,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7840,Z3385,Z3385⟩⟩,⟨⟨Z635,(R Z5044 u120 120),Z635,Z635⟩,⟨(R u126 Z1533 126),Z5998,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7022,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z5405 u120 120),Z908,Z908⟩,⟨Z1825,(R Z6558 u92 92),Z1825,Z1825⟩,⟨(R Z2770 u125 125),Z7341,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z291,(R Z4411 u120 120),Z291,Z291⟩,⟨Z1108,(R Z5579 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z6787 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7610,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4703 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5745 u124 124),Z1288,Z1288⟩,⟨(R Z2347 u125 125),Z6915,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩,⟨⟨Z683,(R Z5244 u120 120),Z683,Z683⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6082,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2623,(R Z7075 u80 80),Z2623,Z2623⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5439,Z958,Z958⟩,⟨Z1897,Z6686,Z1897,Z1897⟩,⟨Z2848,(R Z7421 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R Z4499 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5609 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6816,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7690 u92 92),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1341,(R (R Z5793 u107 107) u120 120),Z1341,Z1341⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z6938 u80 80),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3495⟩,⟨⟨(R u7 Z720 7),(R Z5301 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z6214,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z7150,Z2646,Z2646⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5485 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1924,(R Z6733 u80 80),Z1924,Z1924⟩,⟨Z2888,(R Z7466 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R Z4575 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R Z5645 u124 124),Z1184,Z1184⟩,⟨(R u57 Z2095 57),Z6861,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7760 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4992 u100 100) u106 106),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5857 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3534⟩,⟨⟨(R u1 Z817 1),(R Z5337 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z6350,Z1724,Z1724⟩,⟨Z2665,(R Z7195 u80 80),Z2665,Z2665⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R Z5379 u106 106) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,Z6486,Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7293 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z263,(R Z4306 u124 124),Z263,Z263⟩,⟨Z1077,(R (R Z5530 u100 100) u124 124),Z1077,Z1077⟩,⟨Z1966,Z6765,Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7559,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4642 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),(R (R Z5699 u100 100) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3410⟩,⟨⟨Z649,(R Z5051 u120 120),Z649,Z649⟩,⟨(R u126 Z1541 126),Z6018,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2598,Z7036,Z2598,Z2598⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z935,(R Z5412 u120 120),Z935,Z935⟩,⟨Z1834,Z6606,Z1834,Z1834⟩,⟨(R u126 Z2807 126),(R Z7359 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,(R Z4416 u124 124),Z295,Z295⟩,⟨Z1118,(R (R Z5588 u100 100) u106 106),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z3078 64),Z7625,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z440,(R Z4712 u120 120),Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5758 u106 106) u107 107) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6919,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3454⟩,⟨⟨Z696,(R Z5258 u106 106),Z696,Z696⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z6110 u80 80),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2630,Z7092,Z2630,Z2630⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R Z5449 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1902,Z6714,Z1902,Z1902⟩,⟨Z2863,(R Z7437 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4506 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1151 u31 31),(R (R Z5615 u106 106) u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2042,Z6827,Z2042,Z2042⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7741 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z493,(R Z4957 u107 107),Z493,Z493⟩,⟨(R u95 Z1378 95),(R (R Z5808 u107 107) u120 120),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u112 Z2482 112),(R Z6944 u80 80),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R Z5308 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z6254 u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z7164,Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4223,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1028,(R Z5500 u120 120),Z1028,Z1028⟩,⟨Z1937,Z6741,Z1937,Z1937⟩,⟨(R u64 Z2898 64),(R Z7474 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4582 u106 106) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,(R Z5655 u100 100),Z1198,Z1198⟩,⟨(R (R Z2131 u106 106) u107 107),Z6867,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z602,(R Z5009 u120 120),Z602,Z602⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5864 u124 124),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2544 121),Z6987,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3547⟩,⟨⟨(R u65 Z845 65),(R Z5342 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6374,Z1744,Z1744⟩,⟨Z2669,Z7208,Z2669,Z2669⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5348,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6410 u92 92),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2678,(R Z7250 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4243 u120 120),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1049,(R Z5509 u100 100),Z1049,Z1049⟩,⟨Z1951,Z6748,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z7491 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4602 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5669 u100 100) u106 106) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6877,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R Z5019 u106 106) u124 124),Z620,Z620⟩,⟨(R u95 Z1476 95),Z5962,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2556,(R Z6998 u92 92),Z2556,Z2556⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5386 u107 107),Z897,Z897⟩,⟨(R (R Z1815 u100 100) u107 107),Z6522,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2757,(R Z7302 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z270,(R Z4360 u120 120),Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5556 u107 107) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1974,Z6777,Z1974,Z1974⟩,⟨Z3018,(R Z7591 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z410,(R Z4684 u120 120),Z410,Z410⟩,⟨(R u121 Z1271 121),(R (R Z5714 u106 106) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z6899,Z2334,Z2334⟩,Z3425⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨Z1547,(R Z6042 u80 80),Z1547,Z1547⟩,⟨Z2608,Z7060,Z2608,Z2608⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5431 u100 100),Z943,Z943⟩,⟨Z1871,Z6634,Z1871,Z1871⟩,⟨Z2825,(R (R Z7401 u80 80) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4461 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z5598 u106 106),Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z6804,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),(R Z7645 u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,(R (R Z4723 u120 120) u124 124),Z460,Z460⟩,⟨Z1322,(R (R Z5776 u106 106) u120 120),Z1322,Z1322⟩,⟨(R (R Z2424 u48 48) u63 63),Z6926,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,Z3470⟩,⟨⟨Z703,(R Z5279 u107 107),Z703,Z703⟩,⟨(R u64 Z1624 64),Z6142,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2637,Z7113,Z2637,Z2637⟩,Z3671⟩⟩,⟨⟨⟨Z88,(R Z4110 u120 120),Z88,Z88⟩,⟨(R u84 Z1009 84),(R (R Z5464 u106 106) u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1911,Z6723,Z1911,Z1911⟩,⟨(R u127 Z2869 127),(R (R Z7448 u80 80) u92 92),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4543 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5626,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),(R Z6843 u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3321,(R Z7749 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z518 u12 12),(R Z4976 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1386 95),(R Z5826 u124 124),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u57 Z2509 57),Z6959,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3522⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5319,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1701 65),(R Z6298 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7176,Z2658,Z2658⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z869,(R Z5358 u100 100),Z869,Z869⟩,⟨Z1767,Z6438,Z1767,Z1767⟩,⟨(R Z2690 u20 20),(R Z7255 u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R (R Z5522 u100 100) u106 106),Z1067,Z1067⟩,⟨Z1955,Z6752,Z1955,Z1955⟩,⟨(R u121 Z2951 121),Z7520,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4616 u107 107) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5681 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,⟨Z3380,Z7830,Z3380,Z3380⟩⟩,⟨⟨Z629,(R Z5033 u120 120),Z629,Z629⟩,⟨(R u95 Z1487 95),Z5982,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2576,Z7014,Z2576,Z2576⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z5394 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,(R Z6542 u92 92),Z1821,Z1821⟩,⟨(R Z2766 u125 125),(R Z7322 u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z288,Z4399,Z288,Z288⟩,⟨Z1104,(R Z5574 u120 120),Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R (R Z6783 u80 80) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7596 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4699 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5730 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u125 125),Z6903,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5233 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z6062 u92 92),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2613,(R Z7068 u80 80),Z2613,Z2613⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5435,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,Z6654,Z1893,Z1893⟩,⟨Z2838,(R (R Z7413 u80 80) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4471 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5605 u120 120),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7680,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4935 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1338 u92 92),(R (R Z5783 u106 106) u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6933 u80 80),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3475⟩,⟨⟨(R u7 Z710 7),(R Z5290 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z6178,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2643,Z7145,Z2643,Z2643⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4114 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5476 u107 107),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1921,Z6730,Z1921,Z1921⟩,⟨Z2885,(R Z7461 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4554 u106 106) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5640 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,⟨Z3328,(R Z7754 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4985,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1401,(R (R Z5835 u120 120) u124 124),Z1401,Z1401⟩,⟨(R u57 Z2521 57),(R Z6972 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3530⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5325 u124 124),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1712,(R Z6322 u80 80),Z1712,Z1712⟩,⟨Z2662,Z7187,Z2662,Z2662⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z5370 u120 120),Z884,Z884⟩,⟨Z1779,Z6462,Z1779,Z1779⟩,⟨Z2719,Z7276,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4303 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z5527 u100 100),Z1074,Z1074⟩,⟨Z1962,Z6762,Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z7529 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4639 u120 120),Z387,Z387⟩,⟨Z1235,(R Z5694 u100 100),Z1235,Z1235⟩,⟨(R Z2213 u44 44),Z6889,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z7852,Z3386,Z3386⟩⟩,⟨⟨Z644,(R Z5045 u124 124),Z644,Z644⟩,⟨(R u126 Z1535 126),Z6002,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7025,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5406 u124 124),Z909,Z909⟩,⟨Z1828,(R Z6562 u92 92),Z1828,Z1828⟩,⟨(R Z2771 u125 125),Z7342,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z292,(R Z4412 u120 120),Z292,Z292⟩,⟨Z1110,(R Z5581 u120 120),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z6788 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7613,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4704 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1290,(R Z5747 u120 120),Z1290,Z1290⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6916,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3449⟩,⟨⟨Z684,(R Z5245 u124 124),Z684,Z684⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6090,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2625,(R Z7077 u80 80),Z2625,Z2625⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5440 u120 120),Z969,Z969⟩,⟨Z1898,Z6702,Z1898,Z1898⟩,⟨(R Z2850 u63 63),(R Z7422 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4502 u100 100) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5611 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,(R Z6819 u92 92),Z2024,Z2024⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7694 u92 92),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4949 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1349,(R (R Z5794 u107 107) u124 124),Z1349,Z1349⟩,⟨(R u127 Z2441 127),(R Z6939 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5304 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6226,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z7156,Z2647,Z2647⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4215 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5486 u124 124),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1925,Z6735,Z1925,Z1925⟩,⟨(R u64 Z2895 64),(R Z7469 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4578 u106 106) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1186,(R Z5647 u120 120),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z6862,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,(R Z7761 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4997 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5858 u124 124),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u121 Z2538 121),Z6977,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3538⟩,⟨⟨(R u1 Z823 1),(R Z5338 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z6358,Z1726,Z1726⟩,⟨Z2666,(R Z7197 u80 80),Z2666,Z2666⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z890 u20 20),(R (R Z5380 u106 106) u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1791,(R Z6494 u92 92),Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7294 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z266,(R Z4307 u124 124),Z266,Z266⟩,⟨Z1079,(R Z5539 u120 120),Z1079,Z1079⟩,⟨Z1968,Z6766,Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z7568 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4643 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5700 u100 100) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z650,(R Z5052 u124 124),Z650,Z650⟩,⟨(R u126 Z1542 126),Z6022,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2599,Z7048,Z2599,Z2599⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z5413 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z6610,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z7360 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4447,Z296,Z296⟩,⟨Z1119,(R (R Z5589 u100 100) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z6794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z3089 64),Z7630,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z447,(R Z4714 u124 124),Z447,Z447⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6920,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3455⟩,⟨⟨(R Z699 u80 80),(R Z5265 u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6122,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2632,(R Z7097 u92 92),Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R Z5451 u100 100) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1903,Z6715,Z1903,Z1903⟩,⟨Z2864,(R Z7442 u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4507 u100 100) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5617 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,(R Z6829 u92 92),Z2049,Z2049⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7743 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z509,Z4961,Z509,Z509⟩,⟨(R u95 Z1379 95),(R (R Z5809 u107 107) u124 124),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z6945 u80 80),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3505⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5310 u120 120) u124 124),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1694 65),Z6262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z7165,Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4231,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1030,(R Z5501 u124 124),Z1030,Z1030⟩,⟨(R (R Z1945 u46 46) u54 54),Z6743,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2901 u54 54),(R Z7478 u80 80),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4583 u106 106) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R (R Z5660 u100 100) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,Z6868,Z2145,Z2145⟩,⟨Z3355,Z7801,Z3355,Z3355⟩⟩,⟨⟨Z605,(R Z5010 u124 124),Z605,Z605⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5866 u120 120) u124 124),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),Z6990,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3548⟩,⟨⟨(R u65 Z847 65),(R Z5343 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6382,Z1757,Z1757⟩,⟨Z2671,Z7210,Z2671,Z2671⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5349 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u106 106),Z6418,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,(R Z7251 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z194,(R Z4244 u120 120),Z194,Z194⟩,⟨Z1053,(R Z5511 u106 106),Z1053,Z1053⟩,⟨Z1952,(R Z6749 u80 80),Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z7494,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4607 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1210,Z1210⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6881,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3375,Z7815,Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z5021 u107 107),Z621,Z621⟩,⟨Z1481,(R Z5970 u80 80),Z1481,Z1481⟩,⟨Z2560,(R Z6999 u92 92),Z2560,Z2560⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R (R Z5387 u107 107) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6526,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2758,(R Z7306 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z271,(R Z4362 u124 124),Z271,Z271⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5557 u107 107) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z6779 u80 80),Z1975,Z1975⟩,⟨(R u57 Z3020 57),(R Z7592 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4686 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R Z5715 u106 106) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,Z3427⟩,⟨⟨Z657,(R Z5219 u120 120),Z657,Z657⟩,⟨(R u95 Z1580 95),Z6050,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2610,Z7061,Z2610,Z2610⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z944 84),Z5432,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1873,Z6642,Z1873,Z1873⟩,⟨Z2826,(R Z7404 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4462 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5599 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z6806,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3207 126),(R Z7647 u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4724 u120 120) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1331,(R (R Z5777 u106 106) u124 124),Z1331,Z1331⟩,⟨(R (R Z2425 u48 48) u63 63),Z6930,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3471⟩,⟨⟨(R Z704 u80 80),(R (R Z5282 u107 107) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u64 Z1625 64),Z6150,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2638,(R Z7129 u92 92),Z2638,Z2638⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4111 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5468 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1914,Z6725,Z1914,Z1914⟩,⟨(R Z2874 u120 120),(R (R Z7450 u80 80) u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4544 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5628,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u112 Z2058 112),(R Z6845 u92 92),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3322,(R Z7751 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z4977 u124 124),Z519,Z519⟩,⟨(R Z1391 u92 92),(R Z5830 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2512 57),(R Z6961 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3524⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z5321,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u65 Z1703 65),(R Z6302 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7178 u92 92),Z2659,Z2659⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5360 u100 100) u120 120),Z873,Z873⟩,⟨Z1770,Z6442,Z1770,Z1770⟩,⟨(R Z2691 u20 20),(R Z7256 u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5523 u100 100) u107 107),Z1070,Z1070⟩,⟨Z1957,(R Z6754 u92 92),Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7523 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4627,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z5684 u100 100) u120 120),Z1222,Z1222⟩,⟨Z2209,(R Z6886 u80 80),Z2209,Z2209⟩,⟨Z3382,Z7831,Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z5034 u124 124),Z631,Z631⟩,⟨(R Z1498 u125 125),Z5986,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7017,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z5395 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R Z6546 u92 92),Z1822,Z1822⟩,⟨(R Z2767 u125 125),Z7332,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z289,Z4408,Z289,Z289⟩,⟨Z1105,(R Z5575 u124 124),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z6785 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4700 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5741 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u125 125),Z6904,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5237 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6070,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2619,(R (R Z7072 u80 80) u92 92),Z2619,Z2619⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),Z5437,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z6666,Z1894,Z1894⟩,⟨(R Z2846 u63 63),(R Z7416 u80 80),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4491 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5606 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6813,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3254 127),Z7685,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨Z1339,(R (R Z5784 u106 106) u124 124),Z1339,Z1339⟩,⟨(R u112 Z2431 112),(R Z6934 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3489⟩,⟨⟨(R u7 Z714 7),Z5298,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z6194 u92 92),Z1659,Z1659⟩,⟨Z2644,Z7147,Z2644,Z2644⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),(R (R Z5478 u107 107) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1922,Z6731,Z1922,Z1922⟩,⟨(R u64 Z2886 64),(R Z7463 u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4567 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5641 u124 124),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2086 57),Z6857,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3331,(R Z7757 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z574 76),(R Z4988 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1407,(R Z5854 u120 120),Z1407,Z1407⟩,⟨(R u57 Z2522 57),Z6974,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3531⟩,⟨⟨Z811,Z5327,Z811,Z811⟩,⟨Z1718,(R Z6330 u80 80),Z1718,Z1718⟩,⟨Z2663,(R Z7188 u80 80),Z2663,Z2663⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5371 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,Z6466,Z1787,Z1787⟩,⟨Z2735,Z7285,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5528 u100 100),Z1075,Z1075⟩,⟨Z1963,Z6763,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7544,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4640 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5695 u100 100) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6890,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z646,(R Z5048 u120 120),Z646,Z646⟩,⟨(R u126 Z1536 126),Z6006,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2589,Z7026,Z2589,Z2589⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5409 u120 120),Z915,Z915⟩,⟨Z1830,(R Z6566 u92 92),Z1830,Z1830⟩,⟨(R u126 Z2803 126),(R Z7355 u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,(R Z4414 u124 124),Z293,Z293⟩,⟨Z1114,(R Z5582 u124 124),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6791 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7615,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4710 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R Z5748 u124 124),Z1296,Z1296⟩,⟨(R u126 Z2382 126),(R Z6917 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩,⟨⟨Z686,(R (R Z5255 u100 100) u120 120),Z686,Z686⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6094,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2626,(R Z7079 u80 80),Z2626,Z2626⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z5441 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6710,Z1899,Z1899⟩,⟨(R Z2851 u63 63),(R Z7427 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4503 u100 100) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5613 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7705,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z483,(R Z4950 u124 124),Z483,Z483⟩,⟨(R Z1363 u31 31),(R (R Z5804 u107 107) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u127 Z2443 127),(R Z6941 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R Z5305 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R Z6234 u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2648,Z7158,Z2648,Z2648⟩,Z3692⟩⟩,⟨⟨⟨Z141,(R Z4216 u106 106),Z141,Z141⟩,⟨Z1023,(R Z5496 u120 120),Z1023,Z1023⟩,⟨Z1928,(R Z6738 u92 92),Z1928,Z1928⟩,⟨(R u64 Z2896 64),(R Z7472 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4579 u106 106) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5648 u124 124),Z1191,Z1191⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7762 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z4999 u100 100) u120 120),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1447,(R (R Z5860 u120 120) u124 124),Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z6980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩,⟨⟨(R u65 Z840 65),(R Z5340 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z6362 u92 92),Z1729,Z1729⟩,⟨Z2667,(R Z7200 u80 80),Z2667,Z2667⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z5382 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,Z6502,Z1803,Z1803⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7297 u80 80) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4308 u124 124),Z267,Z267⟩,⟨Z1082,(R Z5540 u124 124),Z1082,Z1082⟩,⟨Z1969,Z6767,Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7578 u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4644 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5702 u100 100) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6895,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z651,(R (R Z5054 u120 120) u124 124),Z651,Z651⟩,⟨(R u126 Z1544 126),Z6026,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2602,Z7054,Z2602,Z2602⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5415 u120 120) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1839 u44 44),Z6618,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 Z2816 126),Z7375,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R Z4458 u120 120),Z297,Z297⟩,⟨Z1121,(R Z5593 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z6796 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7631,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z450,(R Z4715 u124 124),Z450,Z450⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5765 u106 106) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z6922 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨(R Z700 u80 80),(R Z5266 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u95 Z1600 95),Z6126,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2633,Z7100,Z2633,Z2633⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1003 84),(R (R Z5452 u100 100) u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1905,(R Z6716 u80 80),Z1905,Z1905⟩,⟨(R u127 Z2865 127),(R (R Z7445 u80 80) u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4508 u100 100) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5620 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u48 48),(R Z6840 u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3317,(R Z7745 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4963 u120 120),Z512,Z512⟩,⟨Z1381,(R (R Z5811 u107 107) u120 120),Z1381,Z1381⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6946,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3506⟩,⟨⟨(R u71 Z749 71),Z5316,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z7170,Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4232,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1032,(R Z5503 u120 120),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),Z6745,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7481 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4584 u106 106) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5661 u100 100) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6869,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z5012 u106 106) u107 107),Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5869 u120 120) u124 124),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6993 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩,⟨⟨(R u65 Z849 65),Z5344,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6390,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2672,(R Z7217 u92 92),Z2672,Z2672⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5350 u124 124),Z859,Z859⟩,⟨(R (R Z1764 u100 100) u106 106),Z6422,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2683,(R Z7252 u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4246 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z5518 u120 120),Z1056,Z1056⟩,⟨Z1953,Z6750,Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7496,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4610 u107 107) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2200,Z6883,Z2200,Z2200⟩,⟨Z3376,Z7817,Z3376,Z3376⟩⟩,⟨⟨Z625,(R (R Z5026 u107 107) u120 120),Z625,Z625⟩,⟨(R u95 Z1484 95),Z5974,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2563,(R Z7000 u92 92),Z2563,Z2563⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R (R Z5388 u107 107) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z6530,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2761,Z7307,Z2761,Z2761⟩⟩,⟨⟨Z285,(R Z4363 u124 124),Z285,Z285⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5563 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,(R Z6780 u80 80),Z1976,Z1976⟩,⟨(R u57 Z3021 57),(R Z7594 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4687 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5723 u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z6901,Z2339,Z2339⟩,Z3428⟩,⟨⟨Z663,(R Z5220 u124 124),Z663,Z663⟩,⟨(R u95 Z1581 95),Z6054,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2611,Z7063,Z2611,Z2611⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z5433 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1876,Z6646,Z1876,Z1876⟩,⟨Z2829,(R Z7406 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z308 7),(R Z4463 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,Z5602,Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R Z6808 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z7665,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4932,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1336 u92 92),(R (R Z5780 u106 106) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6931,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3472⟩,⟨⟨Z705,(R (R Z5283 u107 107) u124 124),Z705,Z705⟩,⟨(R u64 Z1626 64),Z6162,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2640,(R Z7130 u92 92),Z2640,Z2640⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4112 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5470 u106 106) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1919,Z6726,Z1919,Z1919⟩,⟨(R u64 Z2883 64),(R (R Z7451 u80 80) u92 92),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4547 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5629 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2071 112),(R Z6846 u92 92),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3323,(R Z7752 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),(R Z4979 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1395,(R Z5832 u120 120),Z1395,Z1395⟩,⟨(R u57 Z2516 57),Z6965,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3527⟩,⟨⟨(R Z782 u48 48),Z5322,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1704 65),(R (R Z6310 u80 80) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z7181,Z2660,Z2660⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,(R (R Z5361 u100 100) u124 124),Z881,Z881⟩,⟨Z1771,Z6446,Z1771,Z1771⟩,⟨(R u84 Z2696 84),Z7270,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4280 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5524 u100 100),Z1072,Z1072⟩,⟨Z1959,Z6757,Z1959,Z1959⟩,⟨(R u121 Z2953 121),(R Z7524 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4630,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R (R Z5685 u100 100) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2210 u44 44),Z6887,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,Z7832,Z3384,Z3384⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨(R u126 Z1530 126),(R Z5990 u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7020,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z5403,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,(R Z6550 u92 92),Z1824,Z1824⟩,⟨(R Z2769 u125 125),(R Z7333 u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z290,(R Z4410 u120 120),Z290,Z290⟩,⟨Z1107,(R Z5578 u120 120),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z6786 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7607,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4702 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,(R Z5744 u120 120),Z1282,Z1282⟩,⟨(R Z2346 u125 125),Z6910,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5243,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6074,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2620,(R Z7074 u80 80),Z2620,Z2620⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5438,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1895,Z6682,Z1895,Z1895⟩,⟨(R Z2847 u63 63),(R Z7418 u80 80),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4492 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5608 u106 106) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6815,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z7689 u92 92),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4943 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1340 u92 92),(R (R (R Z5786 u106 106) u120 120) u124 124),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z6936 u80 80) u92 92),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3493⟩,⟨⟨(R u7 Z716 7),(R Z5300 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7149,Z2645,Z2645⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5479 u107 107) u124 124),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1923,Z6732,Z1923,Z1923⟩,⟨(R u64 Z2887 64),(R Z7465 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z334,(R Z4570 u106 106),Z334,Z334⟩,⟨Z1182,(R Z5644 u120 120),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z7758 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4989 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5855 u124 124),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u57 Z2525 57),Z6975,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3533⟩,⟨⟨(R u1 Z814 1),(R Z5331 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z6342 u80 80),Z1723,Z1723⟩,⟨Z2664,(R Z7189 u80 80),Z2664,Z2664⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R Z5373 u106 106) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z6474,Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z7286,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4305 u124 124),Z247,Z247⟩,⟨Z1076,(R (R Z5529 u100 100) u120 120),Z1076,Z1076⟩,⟨Z1965,(R Z6764 u80 80),Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z7550,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4641 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5696 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6891 u92 92),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z647,(R Z5049 u124 124),Z647,Z647⟩,⟨(R u126 Z1539 126),Z6010,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2590,Z7029,Z2590,Z2590⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5410 u124 124),Z917,Z917⟩,⟨Z1831,Z6602,Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R Z7357 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,(R Z4415 u124 124),Z294,Z294⟩,⟨Z1116,(R (R Z5584 u120 120) u124 124),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6792 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3076 64),Z7616,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z436,(R Z4711 u120 120),Z436,Z436⟩,⟨Z1302,(R (R Z5750 u120 120) u124 124),Z1302,Z1302⟩,⟨(R u126 Z2384 126),Z6918,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩,⟨⟨Z695,(R (R Z5256 u100 100) u124 124),Z695,Z695⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6102,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2629,Z7090,Z2629,Z2629⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R (R Z5445 u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,⟨(R u127 Z2862 127),(R Z7429 u80 80),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4504 u100 100) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5614 u106 106) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,Z6823,Z2036,Z2036⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7706,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4956 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1364 u31 31),(R (R Z5805 u107 107) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z6943 u80 80),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3501⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5307 u120 120),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1689 65),Z6246,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7160,Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4220 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1025,(R Z5497 u124 124),Z1025,Z1025⟩,⟨Z1931,Z6740,Z1931,Z1931⟩,⟨Z2897,(R Z7473 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4580 u106 106) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R (R Z5650 u120 120) u124 124),Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7768 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z5000 u100 100) u124 124),Z599,Z599⟩,⟨Z1464,(R Z5863 u120 120),Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z6986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩,⟨⟨(R u65 Z843 65),Z5341,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,Z6370,Z1731,Z1731⟩,⟨Z2668,(R Z7201 u80 80),Z2668,Z2668⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5384 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6506,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2748,(R Z7299 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z268,(R Z4358 u120 120),Z268,Z268⟩,⟨Z1088,(R (R Z5548 u106 106) u120 120),Z1088,Z1088⟩,⟨Z1971,(R Z6769 u92 92),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7589 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4679,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),(R (R Z5703 u100 100) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6896,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z652,(R Z5205 u120 120),Z652,Z652⟩,⟨(R u126 Z1545 126),Z6030,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2605,Z7056,Z2605,Z2605⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z5428 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1842 u44 44),Z6622,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u126 Z2818 126),Z7381,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R Z4459 u120 120),Z298,Z298⟩,⟨Z1123,(R (R Z5595 u100 100) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z6799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3204 126),Z7641,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z458,(R Z4716 u124 124),Z458,Z458⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5766 u106 106) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,Z3458⟩,⟨⟨(R Z701 u80 80),(R (R Z5274 u106 106) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1606,(R Z6130 u92 92),Z1606,Z1606⟩,⟨Z2634,Z7102,Z2634,Z2634⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R Z5461 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1908,Z6718,Z1908,Z1908⟩,⟨(R u127 Z2866 127),(R (R Z7446 u80 80) u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4515 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5622 u107 107) u120 120),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2053,(R Z6841 u92 92),Z2053,Z2053⟩,⟨Z3318,(R Z7746 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),(R Z4964 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1384 95),(R (R Z5812 u107 107) u124 124),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6947,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3517⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5317 u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1698 65),Z6286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z7174,Z2656,Z2656⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4240,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1038,(R Z5504 u124 124),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z6746,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7482 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4590 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R (R Z5664 u100 100) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6872,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3359,Z7806,Z3359,Z3359⟩⟩,⟨⟨Z615,(R Z5013 u106 106),Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z5954,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z6994 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3563⟩,⟨⟨(R u65 Z851 65),Z5346,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6394,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2674,Z7222,Z2674,Z2674⟩,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38225 ok38225)

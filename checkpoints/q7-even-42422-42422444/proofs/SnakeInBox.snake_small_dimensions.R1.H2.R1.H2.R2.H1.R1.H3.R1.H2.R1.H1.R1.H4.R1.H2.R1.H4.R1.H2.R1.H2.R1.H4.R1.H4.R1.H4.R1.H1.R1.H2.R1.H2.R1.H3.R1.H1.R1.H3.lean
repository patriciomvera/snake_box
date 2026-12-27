import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 7969849205141493235732) (lf 90117)) (node (lf 57727112241189) (lf 963856087936204828) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 8855473082258443518004) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500754985) (lf 8855401042256591503444) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112161730035853) (lf 810742494416699416) (lf 7969786161343779700768) (lf 112161730035853)) (node (lf 4228243495) (lf 9150395800859894513704) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 8486511180285328752694) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 9150621011627589025888) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 117653516124184) (lf 972870984980430890) (lf 48930482233367)) (node (lf 3691421721) (lf 9150620980841263448104) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769369) (lf 123151745351744) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 6494001586253917896712) (lf 3227913) (lf 3227913))) (node (node (lf 15100813469) (lf 7527028272577902870556) (lf 15100813469) (lf 15100813469)) (node (lf 13624713411) (lf 819754092523339828) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 963886874261880904) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 7969687071156861091852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7231844335302459260950) (lf 1597603)) (node (lf 7046766601) (lf 9150503880653881835548) (lf 7046766601) (lf 7046766601)) (node (lf 5436448843) (lf 963870381587300406) (lf 5436448843) (lf 5436448843)) (node (lf 108807751488355205353373736) (lf 8855464092651374805076) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5436219409) (lf 954862082686615576) (lf 8191327234213792120864) (lf 5436219409)) (node (lf 11879678120) (lf 9150422822457658785832) (lf 11879678120) (lf 11879678120)) (node (lf 117112082825364) (lf 9150666024534118629430) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800663) (lf 8855491124144743727206) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368996933625331722) (lf 1117004865827602456) (lf 891817186803892286) (lf 10404368996933625331722)) (node (lf 8120705049) (lf 7822239236948668891180) (lf 8120705049) (lf 8120705049)) (node (lf 52232909905995) (lf 963886874261880896) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 7674701293364533772296) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9150422829054728552500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1144034160575987784) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 765688909446594572) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 819740897712504856) (lf 882787997316579350) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8486484144393913319452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1080963973643829302) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 8412724221582542372950) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 981884780365135896) (lf 7305766427282834440228) (lf 46731190542357)) (node (lf 12550824099) (lf 963862685005971496) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1144016568389795898) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 2214830101) (lf 1080981565829988376) (lf 7969930296323065118788) (lf 2214830101)) (node (lf 1532085) (lf 1116987273641459756) (lf 1532085) (lf 1532085)) (node (lf 696397) (lf 1026940568519524416) (lf 696397) (lf 696397)) (node (lf 3195173) (lf 7674755336560062316552) (lf 3195173) (lf 3195173))) (node (node (lf 99517145063557) (lf 7896026204447548293148) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687883331) (lf 981883680853655604) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909249589412) (lf 7896161338824648720460) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490135) (lf 882782499758440460) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275411588) (lf 810740295393411096) (lf 7231979445490303877146) (lf 11275411588)) (node (lf 97318390292645) (lf 9150638988642703196188) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 9150539923744552026166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 8855446081551400173658) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1116994970222805016) (lf 8191327237512327004198) (lf 1237015)) (node (lf 4228309031) (lf 8855392010868080934952) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 8265123232001670463546) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773386943) (lf 5903651732698609958920) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269911) (lf 1035953265466703896) (lf 1071967769371410506) (lf 1269911)) (node (lf 12819325111) (lf 8486457131592242069548) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862871) (lf 1053968763756265536) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178801) (lf 7231790286609372577804) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 9150422815860589019164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 9150539922645040398388) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 8412724216084984234060) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 7010456383720266088468) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 882786897804951572) (lf 155659)) (node (lf 2751782921) (lf 1035913683047874588) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 9372062981116543303732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227497) (lf 8486484175180238897236) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647185) (lf 954857684640038936) (lf 7969849211738563002400) (lf 647185)) (node (lf 62125695688745) (lf 819747495990444072) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 9371999954911015813216) (lf 2023635) (lf 2023635))) (node (node (lf 18143619751945) (lf 126450682888216) (lf 8191327243009885143088) (lf 18143619751945)) (node (lf 8120705079) (lf 9150666016837537234984) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930391) (lf 131948912115776) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 747672311913824264) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 8486258964412544385052) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 7896026217641687826484) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 1035944469373550664) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 7305631306099873546252) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 7010501420816051503126) (lf 1409359877)) (node (lf 97318121808009) (lf 8265096193911231774748) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996941) (lf 1035927976698970166) (lf 5167996941) (lf 5167996941)) (node (lf 1630363545429098538) (lf 8855473099850629562452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 1026919677798285336) (lf 7969741127546529169444) (lf 1812111379)) (node (lf 131953275011240) (lf 954855485616947240) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232775721031) (lf 954865381221597242) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 9150666053121420951658) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 1008922871206674456) (lf 7969930293024530235454) (lf 120407060603027)) (node (lf 1531963) (lf 9371765739143089799212) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1035944469373550656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 8781505937789120135176) (lf 3277079) (lf 3277079))) (node (node (lf 29140078338053) (lf 810733699665920028) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 963869282075672628) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 1080989262411497544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 792710507210866700) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 918820090991050776) (lf 7674755344256643710998) (lf 73735)) (node (lf 128655344107691) (lf 8412724189696705167388) (lf 128655344107691) (lf 128655344107691)) (node (lf 6375989319) (lf 8043699250522946633782) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 9150611998930776129622) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980732527781374738436) (lf 1053942375476805656) (lf 8781505953182282924068) (lf 83418980732527781374738436)) (node (lf 3557187621) (lf 1116985074618269736) (lf 3557187621) (lf 3557187621)) (node (lf 118211661586583) (lf 9150503897146556252218) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040054) (lf 5682263782215928414216) (lf 2040054) (lf 2040054))) (node (node (lf 86322065875085) (lf 1026940568519524376) (lf 1071964470836527172) (lf 86322065875085)) (node (lf 1482909) (lf 1008900880974020652) (lf 1482909) (lf 1482909)) (node (lf 1826911) (lf 1144034160575987776) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 8486322014807327686684) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1080962874132201524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 8486457149184428113996) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244383) (lf 891789699013197836) (lf 3244383) (lf 3244383)))) (node (node (node (lf 221195) (lf 92363808899096) (lf 7674728324857902694426) (lf 221195)) (node (lf 11879686309) (lf 6715389554328785485864) (lf 11879686309) (lf 11879686309)) (node (lf 16107839692) (lf 8412679167994082541622) (lf 16107839692) (lf 16107839692)) (node (lf 62129454063665) (lf 9371972930014716657754) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 116553870213144) (lf 7969786166841337839658) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 8486466136592473571368) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 9371972912422530613306) (lf 53332287348761) (lf 53332287348761)) (node (lf 140203706269886) (lf 7305631303900850290696) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1826967) (lf 1080990361923141656) (lf 1071971067906293840) (lf 1826967)) (node (lf 139650796044470) (lf 9371900847131911159852) (lf 139650796044470) (lf 139650796044470)) (node (lf 14967070935) (lf 1117021358502264896) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 7969660049559096819724) (lf 3309873) (lf 3309873))) (node (node (lf 127004935774371) (lf 954848888547180572) (lf 127004935774371) (lf 127004935774371)) (node (lf 57729259986953) (lf 8486466143189543338036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071983720075411622) (lf 9371954907919625748556) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3228009) (lf 6125039689778361270292) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 936830093333495828) (lf 548883)) (node (lf 26940786647049) (lf 7822338307344378200092) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8264979114614571089974) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642313) (lf 8412724220483030745172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957193) (lf 1053936877918584856) (lf 7305793446681575456800) (lf 1140957193)) (node (lf 62125695672337) (lf 8412535045109425029160) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704818709) (lf 9150611981338590085174) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 8855473108646722584676) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 139646433034264) (lf 7453367415764194721854) (lf 2214797321)) (node (lf 4362510377) (lf 810742495758942252) (lf 4362510377) (lf 4362510377)) (node (lf 1117015867454570708) (lf 963882476215304256) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211535) (lf 7305676339897124077576) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 6715389547731715719196) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 8486322028001467220020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 981902372551442504) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7969732107153134878732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7305766419586253045782) (lf 2483200005)) (node (lf 96768366002312) (lf 8855392004271011168284) (lf 96768366002312) (lf 96768366002312)) (node (lf 112713566560397) (lf 1144014369366474806) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 9150639019429028773972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 1116991671687872536) (lf 765702103586127908) (lf 12013707411)) (node (lf 3959873587) (lf 1026913080728617000) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1026922976333267002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 5682227753418909384712) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 1080980466318344216) (lf 8191327250706466537534) (lf 14698373275)) (node (lf 1414164371814629402) (lf 9150422824656682041388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 1144030862041055296) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 7969876220142187741192) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414894044227608580) (lf 8264952078723155656732) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276964839618) (lf 1035926877187342388) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339076) (lf 1117019159478976584) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 7969849200743446724620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926082057) (lf 1008892084880637976) (lf 8781623039076013375510) (lf 40134926082057)) (node (lf 26941055131685) (lf 9150593952646429409308) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 9371864823832450269238) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 9371981935014948159574) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 102258876825624) (lf 7969786164642314584102) (lf 117110136348821)) (node (lf 12148170901) (lf 8265060171711282511912) (lf 12148170901) (lf 12148170901)) (node (lf 8191327264458147414166) (lf 8265096210403906191418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 7674512142180183867400) (lf 2089087) (lf 2089087))) (node (node (lf 10805813397) (lf 1117012562409111576) (lf 8191327255104513048646) (lf 10805813397)) (node (lf 35738356244535) (lf 8486421102795223040044) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 1080987063388209216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 5534689831825006821388) (lf 3195179) (lf 3195179))) (node (node (lf 8412526037914533249156) (lf 9371765730346996776988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121538) (lf 9150503893848021368884) (lf 126458200121538) (lf 126458200121538)) (node (lf 108203214782563847118798886) (lf 9371900864724097204300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 8781623033578455236620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 981877083783626776) (lf 936833391868379162) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9371720700947792756776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 9371909859828724056118) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792259289136) (lf 9372026973210245202010) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14429642899) (lf 125351036977176) (lf 8191210146121038413866) (lf 14429642899)) (node (lf 855784546461073558) (lf 8486511172588747358248) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 9150639005135377612858) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 720650714149552136) (lf 3260675) (lf 3260675))) (node (node (lf 35736342732825) (lf 1117021358502264856) (lf 1071978764487688286) (lf 35736342732825)) (node (lf 4362477601) (lf 9150566939844758159404) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 954875276826345544) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 5903633720499123699724) (lf 3424565) (lf 3424565))) (node (node (lf 126455112851618) (lf 1026906483658850332) (lf 126455112851618) (lf 126455112851618)) (node (lf 57730333745221) (lf 9150566944242804670516) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243941) (lf 9150639015030982262860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391851) (lf 7305631310497920057364) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1071938082557460500) (lf 1335429)) (node (lf 57727112224777) (lf 8412634117704157593628) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173263995074) (lf 9371783759039157452854) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 108807751488355205487820840) (lf 9150593983432754987092) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3288473609) (lf 837768490630152216) (lf 7969885240535582031904) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 9371765736944066543656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 9150620988537844842550) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 9371999957110039068772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1008918473160097816) (lf 8781532989073698357310) (lf 1269787)) (node (lf 8120606761) (lf 9150395803058917769260) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 1035940071326974016) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7969786148149640167432) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 9371765743541136310324) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 1117010363385823304) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 7010528436916257636364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 4295163915) (lf 8781505945485701529622) (lf 11074084997)) (node (lf 58826892337187) (lf 8486466129995403804700) (lf 58826892337187) (lf 58826892337187)) (node (lf 112713499443340) (lf 981884780365283382) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857655943338) (lf 8412697199984778100822) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161240211) (lf 100060390408216) (lf 7305703376888051138596) (lf 14161240211)) (node (lf 12148170899) (lf 1116985074618204200) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1116994970222854202) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1008923970718318616) (lf 1071961172301643838) (lf 18143888236565)) (node (lf 12819325083) (lf 954857684640202796) (lf 12819325083) (lf 12819325083)) (node (lf 745501) (lf 1080981565829988416) (lf 745501) (lf 745501)) (node (lf 3178785) (lf 7969885227341442498568) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 819740898383806492) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1144013269854847028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1144042956669141064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7305793435686459179020) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605869319544422404) (lf 1080949679992307736) (lf 7305631313796454940698) (lf 79791760605869319544422404)) (node (lf 1351106279510458404) (lf 9371972895929856196636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 8412670160794827784246) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268774) (lf 9372062999808240975958) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087519248530) (lf 981886979388424216) (lf 8191210143922015158310) (lf 954862087519248530)) (node (lf 1499191) (lf 8043735271623384268840) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9150539925943575281722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 7305586267904576503816) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319067) (lf 1053965465221333016) (lf 8781650087062056714310) (lf 1319067)) (node (lf 69823216705583) (lf 7896161321232462676012) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668993614) (lf 1053967664244621376) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3375405) (lf 6124985642184786214924) (lf 3375405) (lf 3375405))) (node (node (lf 56628540153895) (lf 8043618171436002656284) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 8412670159695316156468) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 8486484170782192386124) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 7305586274501646270484) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112711552966797) (lf 1053934678895296536) (lf 7969732118148251156512) (lf 112711552966797)) (node (lf 7449485359) (lf 7896017203845363302440) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 8634058111277509328950) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 9150612004428334268512) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143619768341) (lf 136347495432216) (lf 7674737340853250474026) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 8486529186987256873000) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972287513) (lf 112155286896704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 7231862342004387381256) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976674545680) (lf 6346436651858344083484) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 5033730115) (lf 8855473077860397006892) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1035940071326974024) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 6125012663782550487052) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 1116978477548437532) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 8855446060660679245876) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642343) (lf 8265105231896812109908) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162479) (lf 792714905257377812) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 8191210134026410508308) (lf 155653)) (node (lf 3288670247) (lf 981870486714122268) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 9150548947436481200212) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 918828892453707908) (lf 94562295316504) (lf 7231979448788838760480) (lf 918828892453707908)) (node (lf 7449468967) (lf 9371756729744811786280) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8634085132875273601078) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 9371981940512506298464) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 119852807815192) (lf 8781623050071129653290) (lf 1677910025)) (node (lf 8120623157) (lf 9371981909726180720680) (lf 8120623157) (lf 8120623157)) (node (lf 66526426767385) (lf 125351037042752) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681))) (node (node (lf 15033704604) (lf 7822176177757792567324) (lf 15033704604) (lf 15033704604)) (node (lf 14161584323) (lf 819754093060210740) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 981901273039798344) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 6125039685380314759180) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106663500726404) (lf 3187075) (lf 7305631311597431685142) (lf 106663500726404)) (node (lf 97318121824421) (lf 9371864809538799108124) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921869) (lf 981884780365217846) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 9150611997831264501844) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849055752) (lf 963869282075574296) (lf 972865487422292000) (lf 82209907429036952849055752)) (node (lf 131953275011240) (lf 9371783751342576058408) (lf 131953275011240) (lf 131953275011240)) (node (lf 118761551593620) (lf 9372062982216054931510) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800631) (lf 9150639029324633423974) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426299748362) (lf 1144026463994478616) (lf 8781541996272953114686) (lf 10404369013426299748362)) (node (lf 8120508441) (lf 7896026213243641315372) (lf 8120508441) (lf 8120508441)) (node (lf 52232909840411) (lf 981901273039798336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7969849198544423469064) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 9371720694350722990108) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 98960878862388) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1117015860944044104) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 7010555458514021908492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 837755296490422296) (lf 7674737329858134196246) (lf 11074183301)) (node (lf 129205167022243) (lf 8634058096983858167836) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1116992771199664182) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 8486511197877514797142) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801155093) (lf 1008906378532012056) (lf 7969849213937586257956) (lf 46732801155093)) (node (lf 12550824083) (lf 1026913080728682536) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 8043699252721969889338) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121032793) (lf 7674476113383164837896) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214830093) (lf 1117010363385823256) (lf 936856481612562500) (lf 2214830093)) (node (lf 1532077) (lf 1144008871808335916) (lf 1532077) (lf 1532077)) (node (lf 696349) (lf 1035947767908483136) (lf 696349) (lf 696349)) (node (lf 3162407) (lf 7969930263337716285448) (lf 3162407) (lf 3162407))) (node (node (lf 125906229469349) (lf 8043600157037493141532) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1008905279020531764) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369535652) (lf 8043735291414593568844) (lf 15369535652) (lf 15369535652)) (node (lf 3178845) (lf 8781532961585907662860) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11275411588) (lf 819747494782369816) (lf 7969849208440028119066) (lf 11275411588)) (node (lf 11611234469) (lf 9371999917527620468764) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 9371900852629469298742) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 9150593986731289870426) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 1144016568389681176) (lf 972868785957175334) (lf 47832447000599)) (node (lf 4228309015) (lf 9150539916047970631720) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 8412724206189379584058) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271902) (lf 7305604282303086018568) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1564827) (lf 1080989262411497496) (lf 8191327260602071187536) (lf 1564827)) (node (lf 140200551866551) (lf 8634031084182186917932) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321431) (lf 1080990361923141696) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 7305577262904345001996) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952419553286) (lf 9371783744745506291740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 9371900851529957670964) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 8486511192379956658252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 7231817312605183361044) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3539313) (lf 7674737328758622568468) (lf 286731)) (node (lf 7046766631) (lf 1053928081825792028) (lf 7046766631) (lf 7046766631)) (node (lf 120410282221763) (lf 837769591081353270) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738633) (lf 8634058127770183745620) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385035) (lf 963864884028997656) (lf 8191210140623480274976) (lf 385035)) (node (lf 35737416605737) (lf 7822239234749645635624) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933445) (lf 8486529194683838267446) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 9150666047623862812768) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 128649974579224) (lf 972874283515314224) (lf 2214797333)) (node (lf 3691323417) (lf 9372026945722454507560) (lf 3691323417) (lf 3691323417)) (node (lf 136904298930389) (lf 136347495497792) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 8781397851398063046664) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 8855193845887406506012) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8043600170231632674868) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 1053958868151468104) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 7969714092754625363980) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8191102048734865047574) (lf 2483101701)) (node (lf 792726454291169416) (lf 8412670146501176623132) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 1053942375476887606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 9150621005030519259220) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 1035926877187244056) (lf 747687705076613156) (lf 1812127763)) (node (lf 1466419) (lf 963862685005905960) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 963872580610555962) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 9372063010803357253738) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073885339) (lf 1026937269984591896) (lf 8191291221909447508030) (lf 120409073885339)) (node (lf 34638576115755) (lf 837764092986343468) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244874) (lf 1053958868151468096) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 7305793433487435923464) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 7527082315773431414812) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 981883680853590068) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1117018059967332424) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7231979437793722482700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 954848888546885656) (lf 936831192845123606) (lf 188423)) (node (lf 1053944578930204834) (lf 8486511165991677591580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 8265060179407863906358) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 9371972927815693402198) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 1080963973643681816) (lf 972867686445547556) (lf 117108525670547)) (node (lf 3557072917) (lf 1144006672785145896) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 9371864826031473524794) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712122584) (lf 5903624711100845686792) (lf 16712122584) (lf 16712122584))) (node (node (lf 10537361557) (lf 1035947767908483096) (lf 7969930297422576746566) (lf 10537361557)) (node (lf 1417373) (lf 1116987273641525292) (lf 1417373) (lf 1417373)) (node (lf 53332690034775) (lf 1026943867054456896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 972852293282758664) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436549) (lf 8633895967397272535068) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 1116991671688036404) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 8634031101774372962380) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 936825695286984716) (lf 3277151) (lf 3277151)))) (node (node (node (lf 352267) (lf 918826688060915736) (lf 882790196339834906) (lf 352267)) (node (lf 97318390243469) (lf 774711499179786280) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962577) (lf 8486466144289054965814) (lf 16107962577) (lf 16107962577)) (node (lf 1657386792662138960) (lf 9150621008329054142554) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256777044238889312262) (lf 117653516058648) (lf 792726999885283370) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 9150548923247225389096) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 8855473085556978401338) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7674566185375712411656) (lf 3187075) (lf 3187075))) (node (node (lf 1827007) (lf 1117019159478976536) (lf 999917871512141912) (lf 1827007)) (node (lf 4362592305) (lf 9150548925446248644652) (lf 4362592305) (lf 4362592305)) (node (lf 17114587355) (lf 1144042956669141056) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 8191020978444014092300) (lf 3326257) (lf 3326257))) (node (node (lf 127005875314855) (lf 963856087936139292) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 9150548929844295155764) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108012517094375590) (lf 8486529206778466173004) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309929) (lf 6272613642368306118676) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3473779) (lf 8191327227616722354196) (lf 548899)) (node (lf 57727649128485) (lf 7896125283639350624284) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860459299010) (lf 8412553067204515938358) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528037642281) (lf 8486511196778003169364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 1116987273641295896) (lf 7674728328156437577760) (lf 2214731789)) (node (lf 62126769446953) (lf 8486322021404397453352) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544182333624451366932) (lf 9371972910223507357750) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 135255098540210) (lf 9150621013826612281444) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233353) (lf 954875276826345496) (lf 7674728344649111994430) (lf 48930482233353)) (node (lf 4362510361) (lf 7822230229749414133804) (lf 4362510361) (lf 4362510361)) (node (lf 136354006221012) (lf 981896874993221696) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 7674611221371986198536) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 6862963500321660567580) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8633895980591412068404) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1008923970718318664) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 738667311682322444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 7969849206241004863510) (lf 4630814725)) (node (lf 96768365985928) (lf 9150539909450900865052) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912724033677) (lf 918834384642572342) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 9371999948313946046548) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 1144013269854748696) (lf 8781415881189735350308) (lf 14161191059)) (node (lf 12282405043) (lf 1035920280117575720) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1035930175722225722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 5903588682303826657288) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868947) (lf 1117009263874179096) (lf 972881980096708670) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 9371783753541599313964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794715) (lf 981902372551442496) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 882780300735184904) (lf 3244315) (lf 3244315))) (node (node (lf 95119098552483) (lf 8412526031313100505116) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 1053941275965259828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648727339044) (lf 1144040757645852744) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 8191210129628363997196) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 1026906483658555416) (lf 6125039693076896153626) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 9371954881531346681884) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 7896161326730020814902) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 9150639020528540401750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 102259413696536) (lf 792724800862027814) (lf 117110136283269)) (node (lf 99517816152213) (lf 8486421100596199784488) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 8412670162993851039802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826438225983) (lf 7969660047360073564168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805813389) (lf 1144034160575987736) (lf 972886378143219782) (lf 10805813389)) (node (lf 69823350956091) (lf 8633995055385167888428) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 1117015860944044096) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 5682263784414951669772) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113556504708) (lf 837755296893321244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15436792007) (lf 7896161325630509187124) (lf 15436792007) (lf 15436792007)) (node (lf 108203214755541699262988326) (lf 8043744298613848326220) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375461) (lf 1071933684510949388) (lf 3375461) (lf 3375461)))) (node (node (node (lf 80999653353768227677749252) (lf 1008898681950502936) (lf 8191327230915257237530) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 6715425583125804515368) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8265123229802647207990) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 9372063002007264231514) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 126450682822680) (lf 855777394668585002) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 8855446054063609479208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 9371999934020294885434) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 1144042956669141016) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047604256) (lf 9150593961442522431532) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338137) (lf 963882476215304264) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 7231799293808627335180) (lf 3473717) (lf 3473717))) (node (node (lf 1035927981128999074) (lf 1035913683047809052) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 48933166948361) (lf 9371927873127721943092) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 9150666036628746534988) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 7969714097152671875092) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7969687076654419230742) (lf 1597573)) (node (lf 3288670217) (lf 8486421093999130017820) (lf 3288670217) (lf 3288670217)) (node (lf 128657491845314) (lf 100060390490166) (lf 128657491845314) (lf 128657491845314)) (node (lf 108807456308923179341512744) (lf 9371954912317672259668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957257) (lf 98960341893144) (lf 8191246169420499304480) (lf 5435957257)) (node (lf 91882494649641645491159056) (lf 837761893963087912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 9371981917422762115126) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 9150666049822886068324) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 1026932871938015256) (lf 7674737351848366751806) (lf 32437539397651)) (node (lf 8120606745) (lf 6863008545114027376684) (lf 8120606745) (lf 8120606745)) (node (lf 6376087627) (lf 1053954470104891456) (lf 6376087627) (lf 6376087627)) (node (lf 3522833) (lf 792708308187611144) (lf 3522833) (lf 3522833))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 837768491032854580) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1144031961552699464) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7231889365801174908940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 756690501989793816) (lf 7305793441184017317910) (lf 13221568645)) (node (lf 58827831877675) (lf 9150548916650155622428) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968211596) (lf 1008906378532159542) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207784521898) (lf 8486484176279750525014) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7748434236364146507923) (lf 918834384642424856) (lf 7969786163542802956324) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1144006672785080360) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 954865381221662778) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 1026938369496236056) (lf 7674737355146901635140) (lf 18143888236557)) (node (lf 12550824091) (lf 981879282807078956) (lf 12550824091) (lf 12550824091)) (node (lf 794709) (lf 1117010363385823296) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 8191246156226359771144) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 819740898920677404) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 918833285130944564) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369781444) (lf 1117024657037197384) (lf 15369781444) (lf 15369781444)) (node (lf 3408215) (lf 7453367388276404027404) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605869320014209030) (lf 1116978477548142616) (lf 7969714100451206758426) (lf 79791760605869320014209030)) (node (lf 1351106279510458380) (lf 8634112140179386712092) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843385361) (lf 8486457137089800208438) (lf 62127843385361) (lf 62127843385361)) (node (lf 139654084813034) (lf 8412724223781565628506) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 954862087049461892) (lf 1008908577555300376) (lf 855775195645329446) (lf 954862087049461892)) (node (lf 4228309043) (lf 8265096200508301541416) (lf 4228309043) (lf 4228309043)) (node (lf 1777753) (lf 9371900854828492554298) (lf 1777753) (lf 1777753)) (node (lf 1720444884026638398) (lf 7674521149379438624776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1319063) (lf 1080987063388209176) (lf 1071965570348154950) (lf 1319063)) (node (lf 11732417495893935570990) (lf 8043735273822407524396) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123710025195735) (lf 1080989262411497536) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 6272559594774731063308) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 8264979100320919928860) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 8486457135990288580660) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 8634058123372137234508) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 7674521155976508391444) (lf 3506533) (lf 3506533)))) (node (node (node (lf 94568470126724) (lf 1080956277062172696) (lf 7010510433512864399392) (lf 94568470126724)) (node (lf 3154468903) (lf 8412526037910170271784) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 8855419040162426601526) (lf 14295916691) (lf 14295916691)) (node (lf 16174940336) (lf 9371972933313251541088) (lf 16174940336) (lf 16174940336))) (node (node (lf 1677910037) (lf 139646432968728) (lf 936842187961401386) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855464068462118993960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 116553870278720) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164750401552) (lf 6715371533333206204444) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033746499) (lf 9150620983040286703660) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1053954470104891464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 7010456379322219577356) (lf 3309881) (lf 3309881))) (node (node (lf 26940786663461) (lf 1144000075715313692) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 9150593965840568942644) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 8412679184486756958292) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260783) (lf 7231979442191768993812) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 855765300040679444) (lf 286725)) (node (lf 26940786663433) (lf 1008892084880998428) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 9150639001836842729524) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 9371909876321398472788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139275) (lf 94562832187416) (lf 7305766425083811184672) (lf 139275)) (node (lf 7449600047) (lf 6863008542915004121128) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 8855446061760190873654) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 8855491120846208843872) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945346057) (lf 123151745351704) (lf 1071950177185366058) (lf 48929945346057)) (node (lf 4362526761) (lf 9150638995239772962856) (lf 4362526761) (lf 4362526761)) (node (lf 123709622509781) (lf 126450682888256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 7674593206973476683784) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 8043537106642709839900) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 7527091336166825705524) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 1008922871206674504) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 7010483400919983849484) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7969714098252183502870) (lf 1089541)) (node (lf 92919941079177) (lf 7896161312436369653788) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996997) (lf 1008906378532094006) (lf 5167996997) (lf 5167996997)) (node (lf 61030076604459) (lf 9371972926716181774420) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 981883680853491736) (lf 999887085186564128) (lf 1204243)) (node (lf 16107577516) (lf 92363809095720) (lf 16107577516) (lf 16107577516)) (node (lf 1761367) (lf 102259413745722) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 9150666050922397696102) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 963886874261880856) (lf 7969903271426765963326) (lf 10537361555)) (node (lf 11511056562061215858712) (lf 8264961094718503436332) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 122610245066955) (lf 1008922871206674496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 8191210127429340741640) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338083) (lf 6715425576528734748700) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 918833285130879028) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 1144037459110920264) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7305703363693911605260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 85766202163224) (lf 8191246163922941165590) (lf 13221666949)) (node (lf 102266125508770) (lf 9150566931048665137180) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989323) (lf 1144014369366540342) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 8855446079352376918102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 1026920777309929496) (lf 8191210142822503530532) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1035920280117641256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 8486421110491804434490) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264484952) (lf 630578721601978376) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1946329101) (lf 1144031961552699416) (lf 8191327254005001420868) (lf 1946329101)) (node (lf 1532061) (lf 954857684640268332) (lf 1532061) (lf 1532061)) (node (lf 630813) (lf 1053962166686400576) (lf 630813) (lf 630813)) (node (lf 3211559) (lf 8191291192222633558024) (lf 3211559) (lf 3211559))) (node (node (lf 125905424130181) (lf 8264961085922410414108) (lf 125905424130181) (lf 125905424130181)) (node (lf 98530627489893313900199942) (lf 1026919677798449204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8265096220299510841420) (lf 1892455) (lf 1892455)) (node (lf 3277149) (lf 7674737324360576057356) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1376393) (lf 837761893560287256) (lf 8191210137324945391642) (lf 1376393)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430988) (lf 8043744286519220420662) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 9371954915616207143002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256632912558071889926) (lf 4832362520) (lf 7010555475006696325162) (lf 10256632912558071889926)) (node (lf 3691307031) (lf 9371900844932887904296) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348809) (lf 8855446063959214129210) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271870) (lf 7674539163777948139528) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1826971) (lf 1117018059967332376) (lf 972891875701358672) (lf 1826971)) (node (lf 17114325179) (lf 8855392013067104190508) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1117019159478976576) (lf 17114603743) (lf 17114603743)) (node (lf 3244337) (lf 7453151215494289850380) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120685952352403462) (lf 85766739329052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 8043744285419708792884) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846534) (lf 8634085144969901506636) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 7305604288900155785236) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 891794097059708948) (lf 548875)) (node (lf 57727112241161) (lf 1116978477548503068) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206375243971) (lf 7822257256844736544822) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 9150566961834990714964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 981879282806915096) (lf 855771897110446112) (lf 647215)) (node (lf 62125695672361) (lf 8043600163634562908200) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933397) (lf 8634103147273783115830) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 9372026976508780085344) (lf 1859795) (lf 1859795))) (node (node (lf 1677893641) (lf 131948912115736) (lf 1071953475720249392) (lf 1677893641)) (node (lf 8120623145) (lf 9372062974519473537064) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454570708) (lf 139646433034304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 6494019600652427411464) (lf 3293453) (lf 3293453))) (node (node (lf 3422904355) (lf 9150341751067296202780) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 8264961099116549947444) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 1117009263874179144) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309887) (lf 8191075021639542636556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 7969759134248457289750) (lf 4630585349)) (node (lf 96768366002340) (lf 8486457122796149047324) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724082885) (lf 1080963973643763766) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630361895557480490) (lf 9371981933915436531796) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659219) (lf 1053941275965161496) (lf 7010528450110397169700) (lf 10134659219)) (node (lf 3691421747) (lf 981877083783823400) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 981886979388473402) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 9372063014101892137072) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1035944469373550616) (lf 936853183077679166) (lf 12550627475)) (node (lf 34638576050203) (lf 7822257251347178405932) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 1080980466318344256) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326231) (lf 7453367386077380771848) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 7822230220953321111580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 1008905279020466228) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 1053968763756265544) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 7305766414088694906892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 963856087935844376) (lf 8191327228716233981974) (lf 319495)) (node (lf 128655344099490) (lf 8634085118581622439964) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449862223) (lf 8412634131997808754742) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 8634112172065223917654) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283283) (lf 1116992771199516696) (lf 1071946878650482724) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 7822338313941447966760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 7896161328929044070458) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712122584) (lf 7010429355525432049672) (lf 16712122584) (lf 16712122584))) (node (node (lf 10537361549) (lf 1053962166686400536) (lf 8191291226307494019142) (lf 10537361549)) (node (lf 102266662387868) (lf 7822338316140471222316) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825498701915) (lf 1035951066443415616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 999873891047030792) (lf 3326247) (lf 3326247))) (node (node (lf 6641602578041397330052) (lf 8855256896282189807644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14362927298) (lf 7822338320538517733428) (lf 14362927298) (lf 14362927298)) (node (lf 61029808136231) (lf 8855392030659290234956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614411) (lf 954855485616750616) (lf 7674737332057157451802) (lf 614411)) (node (lf 11879686285) (lf 7895981175048344272936) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 9371981937213971415130) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256777044238822162438) (lf 119852807749656) (lf 7231979454286396899370) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 8265123222106065813544) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 9150620990736868098106) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 7969714090555602108424) (lf 3195139) (lf 3195139))) (node (node (lf 999903581619568790) (lf 1144040757645852696) (lf 8781650096957661364312) (lf 999903581619568790)) (node (lf 4362592289) (lf 8265123224305089069100) (lf 4362592289) (lf 4362592289)) (node (lf 17114587351) (lf 1117024657037197376) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 666609717644263436) (lf 3375413) (lf 3375413))) (node (node (lf 127005875298467) (lf 981870486714056732) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 9371909858729212428340) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720617126) (lf 9150611993433217990732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342697) (lf 7010483405318030360596) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 972858890352525332) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 8043699236229295472668) (lf 2751766537) (lf 2751766537)) (node (lf 128656552321218) (lf 8486340043499488362550) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129453998121) (lf 8634085149367948017748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288473613) (lf 1144008871808172056) (lf 882793494874718240) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8855256902879259574312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 8634112154473037873206) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 9371981942711529554020) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 963882476215304216) (lf 7969876249829001691198) (lf 5972959257)) (node (lf 8120705077) (lf 8043591158634331406380) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007638) (lf 1008918473160097856) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260687) (lf 7969759126551875895304) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 774704902110019612) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 8855256909476329340980) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 1035945568885194824) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 6494001588452941152268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 954863182198407222) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 9150666041026793046100) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161207443) (lf 837769590141796376) (lf 7010555471708161441828) (lf 14161207443)) (node (lf 12550840499) (lf 1053934678895493160) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 1053944574500143162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 6051162634893771505672) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983818403986) (lf 1144030862041055256) (lf 8781623061066245931070) (lf 981886983818403986)) (node (lf 1414162721943142426) (lf 94562832351276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745557) (lf 1035945568885194816) (lf 745557) (lf 745557)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083))) (node (node (lf 99517145063587) (lf 9150395794262824747036) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878448541828) (lf 1080962874132135988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603336999258325028) (lf 1080992560946430024) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 855760901994168332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 1035913683047514136) (lf 7010483408616565243930) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 8043735279319965663286) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485287) (lf 9150666042126304673878) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 810733704834072708) (lf 954865381221548056) (lf 7231979452087373643814) (lf 810733704834072708)) (node (lf 12148056213) (lf 8855355982071061905448) (lf 12148056213) (lf 12148056213)) (node (lf 9076770979996205891734) (lf 8486457139288823463994) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640414) (lf 5903633718300100444168) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10537312397) (lf 1026943867054456856) (lf 8781623065464292442182) (lf 10537312397)) (node (lf 69823350956087) (lf 9150503889449974857772) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756520526) (lf 1144037459110920256) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260715) (lf 5903624713299868942348) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 8043735278220454035508) (lf 126458200121538) (lf 126458200121538)) (node (lf 108203214782563847118569510) (lf 9150548943038434689100) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391845) (lf 5903633724897170210836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 81000833945388945089052676) (lf 1026913080728420376) (lf 972862188887408666) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 810740296198815784) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 8412697182392592056374) (lf 14430150867) (lf 14430150867)) (node (lf 16175186128) (lf 8486529217773582450784) (lf 16175186128) (lf 16175186128))) (node (node (lf 14429905047) (lf 128649974513688) (lf 8781505956480817807402) (lf 14429905047)) (node (lf 1107989974220161174) (lf 9150593959243499175976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332377) (lf 9150666026733141884986) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 1117024657037197336) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 981896874993221704) (lf 6510338081) (lf 6510338081)) (node (lf 3178809) (lf 7453160222693544607756) (lf 3178809) (lf 3178809))) (node (node (lf 126456052383911) (lf 1053928081825726492) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729259970569) (lf 8412724202890844700724) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 9372062994310682837068) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 7969741118750436147220) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 6125039690877872898070) (lf 1335443)) (node (lf 7046832169) (lf 8633995046589074866204) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 8486529211176512684116) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288604689) (lf 98960878764056) (lf 891800694129475616) (lf 3288604689)) (node (lf 91882494649641645356941328) (lf 7822257249148155150376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118761551708356) (lf 9150639002936354357302) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121147447) (lf 9372026978707803340900) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 1053954470104891416) (lf 7969885257028256448574) (lf 50031738724379)) (node (lf 4362412057) (lf 819749694476828716) (lf 4362412057) (lf 4362412057)) (node (lf 6376087579) (lf 1117004865827602496) (lf 6376087579) (lf 6376087579)) (node (lf 3178773) (lf 7231979435594699227144) (lf 3178773) (lf 3178773))) (node (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 7822257255745224917044) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1008926169741606984) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7305676342096147333132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 774704900767711256) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8265123215508996046876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1026920777310076982) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 8855419057754612645974) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 954863182198259736) (lf 792723701350400036) (lf 1220629)) (node (lf 12282388643) (lf 918826688061177896) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1008908577555415098) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1035945568885194776) (lf 7969885260326791331908) (lf 15944730714125)) (node (lf 12550758555) (lf 1008900880973955116) (lf 12550758555) (lf 12550758555)) (node (lf 794701) (lf 1144031961552699456) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 891787499989942280) (lf 3277089) (lf 3277089))) (node (node (lf 95119098552453) (lf 7527091322972686172188) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 954862082686779444) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 1144046255204073544) (lf 15369781412) (lf 15369781412)) (node (lf 3424599) (lf 7674728317161321299980) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11275411588) (lf 1144000075715018776) (lf 6494019610548032061466) (lf 11275411588)) (node (lf 1351104630041640972) (lf 9150620974244193681436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 8634031089679745056822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139654084813030) (lf 8486511200076538052698) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 7822230220957683957892) (lf 1035930175722176536) (lf 7674737338654227218470) (lf 7822230220957683957892)) (node (lf 3691405351) (lf 8486457129393218813992) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348821) (lf 8043744288718243676218) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388959) (lf 7969669054559328321544) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1564833) (lf 1117015860944044056) (lf 8191327257303536304202) (lf 1564833)) (node (lf 11732696719620923899950) (lf 8265096202707324796972) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 140202833862875) (lf 1117018059967332416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 6493920523659648335884) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 8412553052910864777244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 8634031088580233429044) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 9150566957436944203852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 7969669061156398088212) (lf 3539301) (lf 3539301)))) (node (node (node (lf 112160656171140) (lf 1116985074618007576) (lf 7010528447911373914144) (lf 112160656171140)) (node (lf 4228243499) (lf 8486313014205142695976) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 9150566945342316298294) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 8634112177562782056544) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 112155286896664) (lf 8781587021274110623786) (lf 18143619768329)) (node (lf 4362526773) (lf 9150611973642008690728) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769417) (lf 117653516124224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 7969732104954111623176) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209176) (lf 756690503600504860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5570650179) (lf 9150666019036560490540) (lf 5570650179) (lf 5570650179)) (node (lf 123710025179345) (lf 1117004865827602504) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 7231817308207136849932) (lf 3359035) (lf 3359035))) (node (node (lf 2751782949) (lf 918820090991411228) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 9371954894725486215220) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243881) (lf 8486466160781729382484) (lf 62129454243881) (lf 62129454243881)) (node (lf 3285391) (lf 7305766418486741418004) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 8781505944386189901844) (lf 548869)) (node (lf 57727649128487) (lf 1026906483658915868) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 9150666023434607001652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 8265123246295321624660) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385041) (lf 918828887084204056) (lf 7674701306558673305632) (lf 385041)) (node (lf 1450033) (lf 819747495453573160) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 9150593966940080570422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 9150639026026098540640) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 125351037042712) (lf 855780693203468336) (lf 5972893719)) (node (lf 4362526745) (lf 9371999924124690235432) (lf 4362526745) (lf 4362526745)) (node (lf 136903762043093) (lf 128649974579264) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 7969741112153366380552) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 8264898035527627112476) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 7822239241346715402292) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 1026937269984591944) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162431) (lf 7231844329804901122060) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 3416479) (lf 720658410730946582) (lf 872488965)) (node (lf 97318121824393) (lf 8043735265026314502172) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1026920777310011446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 8634112170965712289876) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 1008905279020367896) (lf 6494001601647080685604) (lf 1543675923)) (node (lf 16107577512) (lf 918826688061112360) (lf 16107577512) (lf 16107577512)) (node (lf 52232775721043) (lf 918836583665762362) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798647) (lf 9372063008604333998182) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 981901273039798296) (lf 909831585313407038) (lf 14698127515)) (node (lf 11511308769138040963096) (lf 9150404810258172526636) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 122610245001371) (lf 1026937269984591936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 855758702970912776) (lf 3227927) (lf 3227927))) (node (node (lf 55528357437477) (lf 810733699129049116) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 954862082686713908) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 1035953265466703944) (lf 15772442787) (lf 15772442787)) (node (lf 3424585) (lf 7969786150348663422988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 85766739034136) (lf 891795196571336726) (lf 13221798021)) (node (lf 128654404575394) (lf 9371927859933582409756) (lf 128654404575394) (lf 128654404575394)) (node (lf 7449731147) (lf 7822338321638029361206) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 9150593984532266614870) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83417800140907063963435012) (lf 1035927976698888216) (lf 855774096133701668) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1080956277062434856) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 8633995063081749282874) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712122584) (lf 5534689829625983565832) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805813403) (lf 1008926169741606936) (lf 972885278631592004) (lf 10805813403)) (node (lf 1482925) (lf 963864884029227052) (lf 1482925) (lf 1482925)) (node (lf 12839366270349736509468) (lf 1117012562409111616) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3227943) (lf 936823496263729160) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 8412535038512355262492) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1035926877187407924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 8412670172889455689804) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211615) (lf 7969885229540465754124) (lf 3211615) (lf 3211615)))) (node (node (node (lf 106507) (lf 92363272028184) (lf 7305793443383040573466) (lf 106507)) (node (lf 11611234445) (lf 9372062967922403770396) (lf 11611234445) (lf 11611234445)) (node (lf 15034097868) (lf 8265105215404137693238) (lf 15034097868) (lf 15034097868)) (node (lf 62129856716849) (lf 9150612001129799385178) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777027746147745798) (lf 112155286831128) (lf 7305703380186586021930) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 8043744278822639026216) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 9150611983537613340730) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243140798) (lf 7010483398720960593928) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1564823) (lf 1053968763756265496) (lf 999913473465630800) (lf 1564823)) (node (lf 17114325175) (lf 9150539918246993887276) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1144040757645852736) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260721) (lf 7674512144379207122956) (lf 3260721) (lf 3260721))) (node (node (lf 100616656707747) (lf 918820090991345692) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933166964745) (lf 8265105214304626065460) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 9150593979034708475980) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178857) (lf 7969687075554907602964) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 7969903248337021779988) (lf 286739)) (node (lf 3288670245) (lf 1144000075715379228) (lf 3288670245) (lf 3288670245)) (node (lf 129207314784459) (lf 7896044233139708969014) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731139051561) (lf 9371927890719907987540) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9961593105863934033926) (lf 1008900880973791256) (lf 8781505950983259668512) (lf 9961593105863934033926)) (node (lf 62126769446957) (lf 8264961092519480180776) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385285) (lf 8855464076158700388406) (lf 5973385285) (lf 5973385285)) (node (lf 1859763) (lf 9372063005305799114848) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 136347495497752) (lf 7305793463174249873470) (lf 5972893717)) (node (lf 8120623129) (lf 810742495222071340) (lf 8120623129) (lf 8120623129)) (node (lf 123159866687700) (lf 954875276826345536) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162383) (lf 7231889363602151653384) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 9371702679952213475356) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 8412535051706494795828) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1144030862041055304) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 7231979443291280621590) (lf 1409392645)) (node (lf 92919873962120) (lf 8634031075386093895708) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082829) (lf 1116992771199598646) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 8855491114249139077204) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403094675) (lf 1080962874132037656) (lf 7969759141945038684196) (lf 10403094675)) (node (lf 3959857203) (lf 1008898681950699560) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1008908577555349562) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 1053958868151468056) (lf 8781587032269226901566) (lf 14698111123)) (node (lf 1414164371814629418) (lf 8412553061706957799468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489179290) (lf 1117009263874179136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162395) (lf 7674728314962298044424) (lf 3162395) (lf 3162395))) (node (node (lf 88255274414891845003001860) (lf 8043591149838238384156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 1026919677798383668) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 1080990361923141704) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260747) (lf 7674701295563557027852) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 981870486713761816) (lf 972859989864153110) (lf 581639)) (node (lf 1417261) (lf 8855446047466539712540) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8633995060882726027318) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 9150621006130030886998) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670533) (lf 1144014369366392856) (lf 7305703377987562766374) (lf 117108525670533)) (node (lf 12148170917) (lf 8043699242826365239336) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571270) (lf 8043735281518988918842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040024) (lf 7305577260705321746440) (lf 2040024) (lf 2040024))) (node (node (lf 88521223348365) (lf 1080983764853276696) (lf 936857581124190278) (lf 88521223348365)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1053965465221333056) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 1071931485487693832) (lf 3162411) (lf 3162411))) (node (node (lf 8412490009117514285188) (lf 9150404801462079504412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15436669122) (lf 8265060178308352278580) (lf 15436669122) (lf 15436669122)) (node (lf 108203214782563847118798918) (lf 9150539935839179931724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 972854492306014220) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155085) (lf 963862685005709336) (lf 891797395594592282) (lf 1155085)) (node (lf 11611185293) (lf 9150359772062875484200) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 9150548930943806783542) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 9150666044325327929434) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12282159251) (lf 123151745286168) (lf 7969849217236121141290) (lf 12282159251)) (node (lf 135801968320663) (lf 9150566937645734903848) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882073) (lf 9371981919621785370682) (lf 66526426882073) (lf 66526426882073)) (node (lf 3252619) (lf 8191075019440519381000) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 1080992560946429976) (lf 1071975465952804952) (lf 1318945)) (node (lf 35738356162593) (lf 8412697176895033917484) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479638) (lf 1144050653250650176) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3391797) (lf 8781316788803793485836) (lf 3391797) (lf 3391797))) (node (node (lf 100066833784994) (lf 1008892084880932892) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535120437257) (lf 8265123228703135580212) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 9150621000632472748108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 7231844334202947633172) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8781623037976501747732) (lf 1204357)) (node (lf 7046766629) (lf 8265060165114212745244) (lf 7046766629) (lf 7046766629)) (node (lf 128657491853515) (lf 9150422830154240180278) (lf 128657491853515) (lf 128657491853515)) (node (lf 66527500509225) (lf 8855446078252865290324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2214731785) (lf 819754091852234776) (lf 7674737335355692335136) (lf 2214731785)) (node (lf 91882494649641645491191848) (lf 9150404808059149271080) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311307530389) (lf 8855473083357955145782) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 9150639028225121796196) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893705) (lf 981896874993221656) (lf 882809987549134910) (lf 5972893705)) (node (lf 3557105689) (lf 8264952087519248678956) (lf 3557105689) (lf 3557105689)) (node (lf 136354476007636) (lf 1026932871938015296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7305703361494888349704) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 774704902646890524) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 9150404814656219037748) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 1053959967663112264) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 747674510937079820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 4295163911) (lf 855766399552307222) (lf 10000343173)) (node (lf 58827026571307) (lf 8043744272225569259548) (lf 58827026571307) (lf 58827026571307)) (node (lf 114362968260748) (lf 963870381587365942) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139946) (lf 9372026969911710318676) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013756563) (lf 100059853537304) (lf 7231916400593078714404) (lf 12013756563)) (node (lf 12148170915) (lf 1080956277062369320) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1080966172667019322) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 6124949611188743929864) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286173) (lf 981902372551442456) (lf 999903577860980798) (lf 1286173)) (node (lf 12819325099) (lf 918828887084367916) (lf 12819325099) (lf 12819325099)) (node (lf 745549) (lf 1053959967663112256) (lf 745549) (lf 745549)) (node (lf 3293467) (lf 7674737322161552801800) (lf 3293467) (lf 3293467))) (node (node (lf 125905424130211) (lf 6863008536317934354460) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276495052932) (lf 1116991671687970868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727093284) (lf 1117021358502264904) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391829) (lf 8781505939988143390732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 1053928081825431576) (lf 7231844337501482516506) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 8265096208204882935862) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 9372026971011221946454) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848892909928580) (lf 963872580610506776) (lf 7305766428382346068006) (lf 954848892909928580)) (node (lf 99517749035156) (lf 9150503887250951602216) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061472918) (lf 8855392020763685584954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640382) (lf 7010438362724686807048) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720662262378037388) (lf 1035951066443415576) (lf 999907975907491910) (lf 720662262378037388)) (node (lf 69823216705591) (lf 9371864818334892130348) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932669026390) (lf 1035953265466703936) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867))) (node (node (lf 56628003282983) (lf 7822257242551085383708) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 8265096207105371308084) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 8412697194487219961932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 7010438369321756573716) (lf 3424613) (lf 3424613)))) (node (node (node (lf 112710479093893) (lf 1035920280117379096) (lf 8781623041275036631066) (lf 112710479093893)) (node (lf 4228259887) (lf 810740296735686696) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 8486484158687564480566) (lf 14698586323) (lf 14698586323)) (node (lf 16175186096) (lf 8634103170363527299168) (lf 16175186096) (lf 16175186096))) (node (node (lf 117659959222418) (lf 131948912050200) (lf 7453376411968333201450) (lf 117659959222418)) (node (lf 1107986125593821334) (lf 9371954888128416448552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426865737) (lf 9372062984415078187066) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1144050653250650136) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1008918473160097864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211577) (lf 7674521151578461880332) (lf 3211577) (lf 3211577))) (node (node (lf 126456052375714) (lf 1080949679992602652) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333810761) (lf 8486511179185817124916) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498665) (lf 8043744303011894837332) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539307) (lf 7969759133148945661972) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 7010483406417541988374) (lf 1597587)) (node (lf 57727649128457) (lf 8855355975473992138780) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 954863182198341686) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 8634103163766457532500) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5436088337) (lf 918833285130780696) (lf 936836690403262496) (lf 5436088337)) (node (lf 132503030833321) (lf 8264979106917989695528) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551708308) (lf 9371999931821271629878) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523800679) (lf 9372063007504822370404) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224881745549475850) (lf 1080976068271767576) (lf 8191246185913173721150) (lf 10404224881745549475850)) (node (lf 8120705065) (lf 819749695013699628) (lf 8120705065) (lf 8120705065)) (node (lf 6107521051) (lf 1144026463994478656) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 7305766411889671651336) (lf 3195157) (lf 3195157))) (node (node (lf 15235113123) (lf 8264916049926136627228) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8264979113515059462196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 1117012562409111624) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7969759128750899150860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 810733698323546136) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8412697168098940895260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1035927976699035702) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 9150566962934502342742) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 963870381587218456) (lf 7231979450987862016036) (lf 29139004497941)) (node (lf 12282388627) (lf 954855485617012776) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1116994970222919738) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 7305541231908302716936) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143888187405) (lf 1053959967663112216) (lf 891820485338775620) (lf 18143888187405)) (node (lf 855786745484361882) (lf 1026915279751872556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794653) (lf 1008926169741606976) (lf 794653) (lf 794653)) (node (lf 3326241) (lf 8781541966586139164680) (lf 3326241) (lf 3326241))) (node (node (lf 125905692598437) (lf 7822239228152575868956) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 963869282075738164) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 1144050653250650184) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473751) (lf 7969876222341210996748) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122436) (lf 774711497837576216) (lf 792718203792261146) (lf 1122436)) (node (lf 1351106279510409228) (lf 9371981903129110954012) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298487312) (lf 8855392018564662329398) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139654017663206) (lf 8634085152666482901082) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 954862087519248516) (lf 1080966172666970136) (lf 8191246172719034187814) (lf 954862087519248516)) (node (lf 3691405335) (lf 8634031081983163662376) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603593) (lf 9371909862027747311674) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388927) (lf 675614717875765256) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1826977) (lf 1144037459110920216) (lf 8781623067663315697738) (lf 1826977)) (node (lf 11732696719070832541742) (lf 8412670155297269645356) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15101321435) (lf 1144039658134208576) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 7010429357724455305228) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 8486340029205837201436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 8855392017465150701620) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 9371927886321861476428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 6125012668180596998164) (lf 3359079) (lf 3359079)))) (node (node (node (lf 112161729912964) (lf 1144006672784883736) (lf 7969759139746015428640) (lf 112161729912964)) (node (lf 7449468971) (lf 8855247895680004816936) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 8412724203990356328502) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 8855473106447699329120) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 116553870278680) (lf 8191327239711350259754) (lf 2214797335)) (node (lf 3691421737) (lf 8855473075661373751336) (lf 3691421737) (lf 3691421737)) (node (lf 53332287234073) (lf 119852807815232) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 738665112659066888) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516176400) (lf 756690504137375772) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13356277955) (lf 9372062976718496792620) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 1144026463994478664) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 7305604284502109274124) (lf 3391803) (lf 3391803))) (node (node (lf 22542605918217) (lf 954848888547246108) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 9150611980239078457396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755017) (lf 8634040113371674230868) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 7674701299961603538964) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p32990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77602681dc824301a4090412380d2048a039c04f078d019e0338072878b013c1e243c9809e0f220f0c04d03c1079602681e483bf01340ef41e3809a078a076c04b01d9039e02580e681d3012c07440eb809603aa203c06d080d01d60338074848301ac120440980da10223f7c81f10211f8e40f87e28f7b207c3de47a7903e1e9a3ebc81f0fad1d6e413875a8fd3205c3f44721902e1c823e8c823247d1eae41187f88f2f208c3d540a38f2e028a3cac7970f291e163cb87848ebf1e5c3af47c18fa21f023d4c7d10f511fb640487f48fcb20243f247d990121f6238dc82b0e351fae41587ee8fbf20ac3ef478f8f1e1fb23e7c78f0f9d1ed63c787b48f9b1f343ff47cb8f9a1faa3bdc7cd0ef51bc63fe86f08f8b1ff43e547798ffa1de239ec7fd0e791e6641287988e8320943a04685902a1a123e1c8130d091c6e40686848a8f1f0c2a346f18f8a151a051c71b014500563788014a4a7013492952618156039602580e4a4bf00d402e51d38d5e474a8d6c043235949761c383cca4b71694011475d90121d728f1c26f00f51d8e13b809d06de0a523a8c2e123c51cd6035832d0e6a047a39dc7630ea105e639d8178a4b300e402f5231809a0b9c91852578b0611aa39ac735048148ee23e8530a44f19443744735a44e1cd23c6c7cd0f19478e140804d24761d1c8f1474b85ca1d2a3a3c747102e1e22397c8230e5d465600f83b8967700e48ca4b15962a2dc418a8b3a936f063c0e747278076017a38ac5fb2365023e38a808e8e2726dc1aa89d28e1f012404780490e1e1c4c41188170dfa1c9c029925701c91176333845ca4af07e416c81ee8f371e6c37e52558e7605fa3a1c743011d494e13d91e2a4a31e743d6c8250f59493e024808f0e1e208c37e8057000a479a900c08f2402039a3cfc08f0e1e1c4c41188170dfa1e7c02a80070789493628283b2998b1924662524980d24922925c2e70e95492605582e72429491e31f8db8a48b023c389870100ad490e369835ea483012407e80e6a45303f4914523f8e1e023a8f3d1e703bd203e413880f0d092a161a98a84a47b01240ff802b00a548ee196835aa473012401683f500a948de1b7829aa40f0db41ae51f18da6193433082a68e97012438287cd0e960774007800523e11c1602487050e56481a3a1c74303c51e2e3fe878a8e23480c39946ed802a023c38886ec8eaf1f343ab523582ce0bca3d2c78f0f491c7e0148049012e04e402a871f018d48ce0c781cca46302ac072423d865a08f2917c06b047948b60b182faa45720b43bfc8270efd48a6024809702f2039439dd2030e75489e3fe87548e1b1d5c3e6870ca3f709ac8fd46f38de61ed2912d225017e030c5175225925e031442b481d903e207238bc717011d488e3e087d110651ede41387b6a38b07ac179477da38a1df2910c16705ed487e350854f0db1487601a805ea4370ac41ab8330905320ac41491cc8e3f1c7c41286fe8e9f208c3a75219902e1d1a90bc73b0e03205c38052158096023c90080eca42720ac3be520ba2fe1f4a8ffc5b323db1a148f687d2a3f700fc03d423f80d601340c5920b047e1d1441287508e8747fc3a34719809a482a37ac03500f51bce04786f50e311bae3a1874b0dd61bcc37e87a323f54846389808ea3f747ec02b520f902e1e7a906c74b0f9a1e8a905c18b03bd33ae11d8ceaa41300dc02f46ef8096026410d8103011e1c3c38986eb0dde1bf4393920780a6000c0724763904a1d8a902c03700b947f68fe808ea407205c39351e1813a0dc48f052018e4e47fe40b8712a3fb1c548d180e48ed31bcc3b451fb800e0f1a0a7c14f23b91c8e4118722a3f3012c015809701fa477e029808f23be1bf28fbc7fd0e6947d61b88294a3e7208c3a14731904a1cc23cdc8230f351c4641287108e531ca43fe8748a3e3039402991ef8e46208c37e51ed905620328f5c6f30e9547a641687f1904e1fc28f3c74b011e1bcc38b51e5864229ba8f1c18b03b9478614a808f0ec2477e411870ea3bb00f403d51db831e07ba403c18f03e11be637c8806a3b31a5c36b9181a3021b1237dc01b00420732030c03b00c11bde414882f0df61bdc40087e30cda080c2e851d7889e10d28eac6530dc9474e28386caa3a306640cd8692a39f1a642ff86c4a39b1a5c36c476f904e1dba8e5c6a5077e12c28e4c6b10d95471e8d08022a38b1bec3c851c3807e073a8e0c6a30db146fe068849e9023204434251bd8d561b928ddc6ad0d911ee641587b88ee3207c3b851b9803a007c2d451b781c612ca8dac40f086946ce36a866b236320a44158800a35f005c00f83b284c706441318244a35b0b4c05880d4a3570e1c20951a9870e106a8d3d1a71e860f8479c51a787ee3d1c1f28f368f0f208c3c343f787ee0f7c79e51a5879e1ae41e651a38ffa1ca28d0c193032a1a4a268c6b9079e13428cfc6ab0d5e15ba8cec0b3090d466e343868d09a5466635586caa32f1ab436551958452018226bc4d70d1213428c9c1c30b85464626984d10d72463a8c6c3812319463e1bf83cea31b10b4209518b839606ec0115189832e09128c3c81b0fab209c3ea51858d221a240b0816305e9460e2f09176a30320648bfc82b105145f623c847b004545ee1478670a2f30ac41a8832ea2ef065c0fb517586120c7c54a5173851e09621ffc3bf07fd) (ReplayFast.packedGroup 6 0x1e743d1874123d61f2c0d781e1060618729ccc22700ba00640f753978e061e841f183c5000e0152319c6310c6617929cac2750ff11d2e081874a8dd71bac0ef53938d1a1a440d0539186ee0f641e251f7830e0a0c0ef4757893a036a39bc85b108a0c5441f470d88621c2e1c08412847b1adc372411fa3a207ba033c32d04a6019c08f8003001e1c32033c73723ee1d5c385823d000a019a9c7c36b043a0a6a9c6c34500f54e2e2918122a4870a14921470d84e61c329c4c0ab01d94e1e0258716a70b11fc9bbc38f0d2532de13d81e498f701141da4711815604e407c871095030c741898a8092df0ebc02185c091bf25bc63d8cb70642237a63dd37724ee1a741b185611fc24e144e692b518f54e169bb869d24ee3f841b193838a86317a9bfc321119534e603c843692df4ddc409863d24ee0d3c2b086990d361a747f08c7b26fe25bc1908d3892df25a432a896ea70318bc9a2c38f08293f862828fe102b64d1263dcc7b0a6a0d9c62f4c7b86ce31ea9bfc47d26f14df62ae937b86ce1b9a9bcc67f0cfa14b4295811908060cc47c28626a6ef1a6c34e8c6d06ce1a549bac5650dcd34e669c927706ce30b29b9c4030c4d4dc646385f311894dbe329936d8d661b8a9b5c6990d894da623a93678d7a1a4a9b2c39b26c7164c2d8536188fa14ac97684d8a6bf0e6430585b08b0311dc2c081590a594d7634b86c4a6b7098c91f5359881e10e2972c5bd0b76011c97253578d7a133a9aac64126a7164c9748626a6a318fc2ca8626a32b005c8ca534f8082020a9a6c7d71009475635991d4a697069c2db4f7788aa19aa7b9d34b1eee107c7b9534b8846109c81f50d9a06a0b9486c53498a1e1b2a9a3c50925b94d1623a85610d6a134a9a1d17f0dad4d063ec8772a16b14149634fa384aa09447d14f8f9f1e094c85a533f8b2616ca99ec4770a614ce611d83350c523e163f687829ef73e147bd5055a00204f47d84f85a6723fb409e8f849ef73dec82a533ba0c6422409d8fb09fc315842c34f7b9fc204fc7bd5339827204ec7af4f8b827a3e2a99bc19703e14cd691c9333a3de0392998c18f044607c2997c67d0d0212c2996c19d033e1a4a928c07f069601f2204c44306f60f249288408a40302ac900532b81be106a994c2812421041608280eaa64f1a7c36b53258756037c209532384c24c860c88244a63f007c982917d01ad4c7698e8f1b0412434a98ec21d0406086c784531b8c1618146d753198bf217fc2f98da8905320a440c53178bfe45bc87185cd22a54c5623f84cb07161a4a95ac47d256946fe2828475237d4c4e2c985b4a62319b4987c6f910414a2e94583c4a61b3da40828f508e1b094c033870d245d4c2e2f081f6a613029c0558f52a403012c9005307808e008a982c5a126071aec349473b84e60a5439d922ea603112c2e38072a5ff006402e52fd89760f4a97dc23b0c8243d297cc5910b654bde3ef87d2a3ff16448ff52f58d621b2206fc47d0a59036606f801701b14bce32086d6a5e31a342dd52ef88ee1272976c387079d4bae24e86890d954ba62d883bb8fae1fca1d8c3b100360eea973c75b10054b961c083b2a5c71a1c2de52e1873616c296fc4630cf54b7635786caa5b711dc24f52d9881e4a0a96bc47709414b561a98332a5a711dc968c3a909414b3e35e84d8a59b1af417a52cb8d1a16f42dd804707060eca964c1b700454b1e23a849ea58b0acc16b52c38fd61d62960c40f0a614afe1d485c0a57b118c2c652bb8b3218d295cc40f0a554ade2cd85baa56b04ac29652b38b3a008a958c0cf09414abe2ce859b00454ab623b852aa55701b4035862aa55306042c452a7872610d2952c5990b794a8e1578334a5430644123529f903a1fca94ec5930c594a6e02687a3241e47ac908800b03bd4a6600b81cc8f8717443f287c2a52f010403e435f865a0d7a94ac41708360e0421d529380e61e6c02b5291805a026410f83f500ad4a3e2cf8634a51b09dc1b787170f1a0d6a945c79b00a94a2623e852a8c97198c2e3864aa50f0b8c072528585ce0392941c47d0ab614aa120c27b03160cb41738240a4b7169c92d45dd8bae177434952818b521a4a93fc38b07121a4a93ec34901ad48c617392310e52077293dc81707651d4e23a849c84831d4c12052798d0e1b2293bc6b50ac21b9a93ac01700b949ce2cc85baa4e3194431c526f8a32048a3a7c32d04fa1cbc3a7926b001e0902936c22f054149ae196811ea4d30ddc1e25267808e0eca932c817076d498e00b805ea4930dfc1e6523f8b3218ea063c067018e1c263908708a42f0b94930872903c505ee90b817aa46f1b8432e520d85ca49828f8c37f0765479e01083b4a3c746840e7482b895e03b2388c0e70e220482408d1a103a51d4e4088752904f1ad4371415382a601ea342c7c10d092096219807e90470dfc1db481f8072017240bc38507061a4a40ac05323de4982409c6b50ac21b8a408d21924a5203607e926085f300fc0a991e285e30bc434582f89013078c90680728fff1b0c19347558eaa1e2c1ad47fd889a47c23fcc04d23cd1d0e02687428dd7013c37544d189a2134a39ac27d0e6908f6035823c8feb09dc91b471f850249221fbc0a90e3d08fe13d823e878f0fe41fb40578092015a029c04900a50166024805880ab012402a405b8092016a08fc069023d)) (q (ReplayFast.packedGroup 6 0x285e1a285410a8626aca688345142e150c2a08a23143a52b42018a190b2652d45108415071a0e3ca39852d14260cec23786a10d261ac435689bd28665352a6bc03f0105535651194cf1435534e34586c8a6ef0e349bb54d1a8e21052a67c5950c92189aa5ac5430a8252d2a66c3451359532e35d9406a9930ecc2e054c7942e3714508853d1451371629f85451b89285e2a0853b0a86285aa54ca330a8a373aa44cd0f0a8a27a2a3dd47b17c252a4697547ba91251eaa62d3410599530e2f9936aa98319245d854bf8b62461c9ae54bd8d3634f2a5dc38f0b5152e61868a74a96f145c9ab54b5862a279aa59c485026614b2a58c3630d6e1b9a6cbc4e109ee365aa57c2bb260952b61c38414a9570e6c4f254a985fa3182a53c6b50d25529630b85ff15f1528e0ba817112a9528618d88eea93f45f424e849f070252760658022a9374d4494f946aa813008c06a9408a93335741898964a84b50944f8549782ea215aa4ac32112995206a408d689c73153c71c52b187564ac2a49c7f30fae4d8aa48c0af01a9523e0ac8586a91b0c5418c8abaa9170c5418d88e8a9130c541818c1ea90f0c6c47654859ab60c2464754839ade0c4c4bb5481862625c2a3fc309176151f635183550dad51ee5d38309170d51e619088a8a8ef0c844565475889e19aaa39c5090d5e133aa38c38f070216eaa37c19f032216f2a36c24d0042106aa35c5f926d551a618a8d62a8cf184436254658c8a17e48ec5463862a34a2a30c6050cd9517e0df85c2a8bb1fc4401866aa8b71a7c32286d483f7504433681fb0ba1515ea2b8e2ea8b307dc11754578c8a389aa2ac6410c9236baa29c2810e9539fe32086491cfd38a632086491c5151468ce8692a87f120434951a78b2650fc9b243c7a34e0f1aa27c3151c3151362a88e42a897120407992cea89319248ec5447818a030c4225445808e0edaa21c463252951061cd9116a87f0eec316543d8c7e38b2a1dc3bf0b9d50e61a98ce69b6b4d74362869b17d936b66d68db4a86f19048ec54358fda20c436b5433855a1fbc3f954318c8a4c9aa17c1590b1150b61d6843aa85723ac1df88f2a8530c547185427a53e4daaa12c17311e1508e3039364a8430c54499541f82ee20faa0ec1970499506e06281751fe5506635586e6a82f05d46b644dd89e213cc26e8d98972b2ed45ca8309180d505691586d6a82722c444d8309112d4f0e1848b98a7832e0c1848bca82f7025c0bd406784ee019a9cbc69f27854e3e04d93968e9708243a54fa384ee4e3a7c7cfa31f1d4ca60269328a3eb02748fa435f84fa0d7a325c44b0c9548c61409230a48f113c92353b387d24eca9dfd3bf27812a061908a80a63717cc98d47f5813a1fd21fbc10907ed48ce1129232a82317c497c540f86aa4702a06c0470769502e20b841508ee50261c084a0a80f0aec17954058a161b2aa01c69b0d8950062fb81a725f11e7e3cf8001001a4a2a9ffc18f03e54ff634785eaa7f703f42f64055a3de0152949c69105ed48ce01c9232a3b7088c8ed46eba5261baa0eec18703fa077265bc18b196d416e2b380de942b14d450a505586420c5444c4a158a86150450a4f8ba0aa418a7c0cf811f16416a769cfd51dba03ec76953f98d4a1a6c3508ea6924f249c29c884aa7ef3f540838ec7821e3b1a9f7c60727dd4fd630385fb0c223a4a923c3e327a536ce6d692471b6536b632286411b594fce9f985f90c262b129f9cac90bfa36c29dac90f0bf224228d3d3b5234d4ef69de8ba3063623929dec315064222721e3d3b51e8e0f1c7a553b5a77a4ed29f8d3ef1b56184c56153ef8c2a184457e53198be2181c3028db082f336ac98c8da6812703fc055813b012605e29f6c187050207729f5c191039d4fa623b852ca7cf1a4c40b93e58b46008a8c0c69723021b529f1c197048d4f86088809700a505e61b68179250d1d5e00d8381270a0acc3ab53df831e07da9eec04100f54f6e76981031fb94f6627184e909de38629ebc01b07994ee60c393b8866f0cdc1314f81827e04e47c053d5895e039a9e9d3d307de0fd48a753d3a2760fec89f472181921c843994075805e024c03a53d18b764f3e34684a0a79b145c28a93cb88ea12829d9c3e1276505ee07e817b00a54f262cb85baa78f1f3c39646f38f6e124a22fc6f308bd4f1611d9178a78719142e743e587ca0fc479553c1a78244f41fe913ea7830fcc1fa9152a77f0f741f483e7228d4ef61f383e307d2459238cc27b0e314eee79e83d91e654ee60fd93949d873d042138ec2a76f4cbc2e753b5a76a0fe41fd9152a76b452c1fe914ea7670f6c79753b18b2e16f29d7c68d0d0e13529d1d3a31e114b462cb85c0a0b316442d845ed8502492a2f4c5ed0d0e17a203ac13f00e93dfe7bf9059027a3e227bfc13f02723dfa770c47525a13b2e34b86d49d93103c31a4eb386a64732758ceb11d963abc09d8ec89d633ac4759813d1dc13ac609f81391d611c260d585b680eb01d438480c8a527004c0029292a75b11bc8e553ab81f63b627a6c3e307c23d329d4c6af0d914e9e0fd81ff1e313b560838ed4a74b03fc76351719daa03ec7654fd5822204340818fd481db079439480eca2b345c48ab85c922b145c62e585cd22e14e8e0fd8f1aa7431aac364539f8b2e17aa0e8c1d1273b0d1c0e746858d4a1a148e5539b830e) (ReplayFast.packedGroup 6 0x55ce22c889ca7b3184443d44ddaae61374ab2893327b2380aab9d5772aea55caabbcdf91c3213ac6c2557589c213dc6c955739b46137c72355718d2e1a7434c8c9aaadf13f444e556d8b2a18fc3144b9791622e5c1838bb6aad7145424e55698c2217ec60155678cb617925f6d56717e6152c5f655678a9e15345f24a7f94fe229c2778be694ff140427388a294ef29fc308861314ed29fe53f861717912f1e3088bc695072a0c5dc55658a02139c27e890085870b0c27785031b250b0e48284eb12710b0616082c30045558eab18301062e2a1aab1c8b705fe219aab0c69d0d363082aaed55d2a3e0bf418988ccaabb547caae8c2eaabf11648bd555d860223e2aadc41b08715566aac88c306263092aacc2fd060223baaabc69b0d3a319aaaac3810829554e3208ecaaaa31aec0f585970bcd553e2a78d32a9ef1014a7b554d8d121254363554b8b2e0f3aaa4c5511d95551e32285f90cd5550e1819542aa8b0f342f555438636230a705c53b0a66382a9f3c6b327cd550601182c127cd54fe1df9396aa7b1644a0887d30fb245fc3ef882128b64e5c254946aaa7714fc29e8a1caa270e0420c54f5863623d2a04c53f29e937966f2854514990ce6a899409067138e62a68e38a8130d1420d8021003e006c1c69408aa730d5490f55378cbe19d2a9acd4706262542341c68305991dc60d58770aa671aeca98c5a30d2554be2a8854d1c8d54b6a958e630a722942a95c5330a7e291273cce670a6639e2a94c6b90a29549e19088aaaa4b0c845d852e98b26533c2f992e894f30c7c53c552380ee0eac21d53c3a7862ee2a90d521136214e45f755218a6614fc4d74de99bd214cc29e8ddeaa3f0c54181831b116d37a66f485371cc954768c386c493df27b429989eeaa370aec9b44e418aa239023b8c7710fae0b34a8385b4aa330e4c2504c7b88ee31eaa8bcd530a7e27e2a8ac59d036e16f2a89c3392a2311dc098852caa1f0c4c4ae550d863623c2a85c6b90d2551e6a3c8bae98f7127496d838118f554261878b80aa0f0e4c05e84a09bcf379c510853d14a1379e2a2853f1bcd37866f0853d0a7e2862a82d5051a2a15144f755058a7a14fc4f34de19bc215145245503aa0637a42a28a52aa0714f429f8a22a9e31fcc3f185d0935726ac5e78545136126ae29e853f1355510e23b80470086128219cc34329e20ce41a294431451382670485371b91540632494cf23d24c9a703cc550a66315a5adcb5b0a662d72514ce070a6614e45144e079c0e14fc51354ff8a6e373aa7ec2bb067d53eea6785f3284d53e62998bd4a9ef533c8f494ea947b150c51e5477a8ee2ecaa7ac533148553ce29a853b1cbd53c62a183390686510c1a28a3d8a6a14ec51e54ef86422292a76cbb9064222caa75c6490d3e1b52a65c1eb299553a629a853b17dd2a0e18f8a82a887510ca72c463082d510e20b858908365394a2154e7862a2ac2a72c01b02a5538e1848b38a9bf12bc7b554d98f961e8a1b2c54f0da90ce619c813106ca14b434486e6a99b14ec4e254c1862a273aa27c7df10311fde41087e50b9d0ce619c94c1299a1fdc1a289e905fa1b2435889be8fef530419c87f7068a27a23fbd4c10672533418a834514650ce619c94df0fed4b0e2ca864928751fdea6083390fee52cca2794e50816535418882fd25ea4b0c54554298cea46ec32f52c3a5922f72959c53f1c312f762e185bd075a4aca3fbd4c106720d0c20194e708c61fdc5ee8ba71672349c9618d2a97bb2f74a1494d925860c4c49754d9862624aaa14c2fd25ea2c825eecbdd17c62f642c992f50cea2e1c31e862723d251f23fbc4630b12100c3fb8ba71672349c0d594d91a551fde3fb942929c60c5471192c383564b0a3fbcbdd17b22f842c983090fee2e1aa73d4c10686100c70d944f29aa14fc70a8e1116ba06ac2c98d8529d216cc2fa94e6a9d314fc3e987eb299e539e8dd8e12a89f5304a2794e58a7e3492a27d4d50a7e513aa71c31516cd535629f8bd69c3714fc70d54c18672537c1a28543280e53041a2854329c614eca6a54e3a9820d142a1853b062a2942a60c3390a865304a6fc4630b0a537c289942f0a5a538634486c8a9bf04c406f54dd8d760bda964c1c52591536e23e9356a9b3118c20192c38b264b0aa6ac2fd25ea2712961d4d52585501e29d89ee8fef05bc33a867b0c7a197c14386270d760a843fb81eb0f2a0dcc1a79406a587164c9898393087619d433d806f0c7a0a1c31392c304bd53563e987eb0c4e18f433a54c1868a52d629d89b0a8e7118c2c4543388c61612862c691067d40a623186749b8f53045dc4dc58d761b2250bc60b26c90cee0ba8171114d0ce619c94b1068a0cec50b89bf13d20bf44d64dc18d561b8a50bc3390676285ca588dc1183e0c0c9d08d2e9b8352c42a282fd188d2d362a28dc6942f0cec2a28bcc86770ce42a1833b29620d141c7854105fa26f24cdc54114310e3e2a089e686770d142a089aa867353441a18345142e2d344cd89ad145606ac508853d145228d4a5689e9062a28cc20a802100360e341c781d328e614b4512833906761a4c3589029137d2d36a688343142e37142a28dd1179a2d341a294ad1b8e06aca198dcf29121054010801b071a0e3c0e994730a5a370419c833b0d261ac4623902982c20d5481490c5095e4302a19c3152911))) (q (q (ReplayFast.packedGroup 6 0x59bcad4561fa7f2587a53ad57711360c8c53a4b7face22dfab49c4af24015a4667b835119455a3e2cc968d8c760644b36568b85664d9ab44c40b08695a1e196886490ff0c7c190887ead0b0f6c79c5683890a04a4b40c4150a6159fe093852cacfb0d4c664567b88ce19eab25c6bb2c6e1a4a70cd64b1c3159e65448309159159d61a98c0aa2b359d469750e1aa9e34148ac90e0acef1fac3144a9b86fe59aa54cca9915460d4455d4a8595362a1454356758a76354aab2d66d04950b0eab282c294f329e45d48319155559ce17b80b50d2559c6755823b19ed459e8ab8f4d22cd59be35e943eacdb091431d566b856e0ae40115637857a58da412c041104959a62b18588a2df45bc89986d322d558de15f802295370d541ab8a9aab5b56b447f85011b0956b627d84f31209560e5f68bc28db71b5436d869f19da0d4c6b24a79862a29e270cccb906ae30ba6e3c54f1c7d13c6ac184f12b5a3862663cdc7176533166628cc6a91b58ccb1b4a839506523458683111add599e35e8481057e1a4ab32c4730aa2472ab31d17d0046032c24f5661956617fc552565f8db64c9c735854d1d0153b645c84eb117d4d5e9ab86bd29071a441795415a9da5054a4154ed91f635bc18d8bb8a82b0c54a76433386a650541994c0f86a60d54607557faafe13dc2798d00acbb55c4362565b97e215445f55659914a1544451561d86a2238aae2d5c5128e154449c557592a6152c4a2479f809e1e7a540c0450766036c1598816862f587418b8a812ae90c5e55c831711f1595e540831f10c1594eb299655acaa0c14183887cacab233418e8a96ab9b57346305653985e2ae418588f8aca30c84184831f10c5593e6548357183d59366188321119d592e1aa8353182d10262918408ac9303d4967564794e64c7698e8221043a082c7804a73aac629cc53a830710c102c605880b30d25581634b960495072a0c6045221a4420bcab22d3f3158e36bc3008dbaaaef0c6cabb564386a650c2b20c4850a5958fe2b180f509b158f65d585511751578634c8e50aaf3578469854b9aaf252e2b1bd6371a5d58ceb1984e12c6613ec475563b89061052b1cc641236558b618a8b10ac5713bc49844f9ac5a58ac27c84e31b3158de69d84e311f158d694a84369bff37fc27b84fb110937fe5a28503111124be49784f709f6242a497cd8b0a0624ba5acc307125d249627b850312492d1e5ac84f709c22d1a5accb5909d62d126cbcd971b1613ac6ff563399f613ac6904df79bee13dc2708d909bef37dc2758d82ac63137c27c88a2ac5f1ae42f3562d9c0624cc2768d8cac57243c26f894296d72d9c5b584e31125133e26a8169099d58a667e8c1b01c62392b13cc2b11ea038c69b56258b264d7aa8fd35d0d8a0c54a5e5509aa3e504e360941306425422b11c3131ac958864a885371241587e34f8e4eac3b2edc54088b0a907520c604445f887a117ab0dc37f07a158662c98626ac2f08c492c822cac2b17d475256138c1618343028ac6ac2310146ea51b78aa246dab07c6bb0bcd58361848d4488e311c42378d32a6231904988935ca36f11cc8db5601873a5802b05c56126dd50ee31f943aa56b156c95a560986262f82b03c6a12bda1b52adfd5bf04bd581635086a318dd53feb02853529fd581670685411bb9580e8f69410ac030e6c6be51c38322470aaffc53518e553160d594c5262557f634684792a8957ee35c95f98d264f962d093e4abef54cc01155f5864623baaf9c321114d57c61d184a0abdf011c1da8021039d57b691184b2abab069caea55eb86422202af4c0e105e12e5eaae8b96aa6b54d45f855e7836a0704011494b8642252aaf2caa906122a2aaf1d29f25394f0e9e18303062a30c2af0c31517c5577e6048d6f05fa328aaeec47f2609576e30295c1ab8245caaecc16b26dd575e1848d2aa927524cae155d58c1a574e3629187267d574619088c0ab9f0c3c47655cd86120c1c49955cb983e0c8445e5343a6862002ae4c44f086d56561858aae9cff39fcaca8e8c855b0ab435487eea3d3570c8f486da9c7b15342a78e3cab8f14ec5ad55c58a9a153c49b554f8a9a553aa1ad4352b85558eab1831305fa0c4443155c38b2618a212ec1ab04ba570699f95bf8ebe1f72a7cc53b29f14d263559348ab7b0bf446055bb8b2a1a9c31f81d90ba156e6185889aab6f06acadac5f525f14cf6095933cab670c4c481527fa4fe0f52ad8c5bb008e0732acfd59f1b26138c48255af8a9212caad6c4ff1b191e4e37c8792ab57100c9a855a988fe462aad3c32311cd569618688b6ab4702d407b51d78806475aad0c47f0d254a9e20192a6ab3f137c27c8938ab3b1b2436786af0a1d566e3e5861c9b2b1a7c6ca5599851e19b2acbc7df10015386a708530ab2b18fc7414bcd8a7a14ec5e655938c821a8c36a5591aa8e4c3ca35558f90421f942e8558d803200841d953038b2e4c0aac3cd710a7a361255fd5870bfe180455f558b838a170aac1d58309e1562627984f709f62412a5cd589061252e2ac4ca73063e2e02ac3cd890c2e2b72ac2c59d036e1702a16c0772859560e27a84f91b4556060ad9190aaff349427e8cfaaafb4ef45e5890f0626342aabdc53b0a6a34faabcc31506320c0c54353f7a7ee3b4aabbc3150632219a278c95d121e13c44995575862221f2a09d55d2825) (ReplayFast.packedGroup 6 0x4bccaa9958f063e0c341468289040617443f087e30fe220149a886292a8e11142bb818d0f86129c1be85210aaa1f1c3d68421080d0636195818d0eaa48baac7c5950c821a5c98886c50406563aa2ed45d0c4d4a26023969888bb159c94443798142117200ac37900660052922c049248907ce8e881f2adb311249c856d788860dec1e2442f849209140cf863480fb10bc03e801b08255b562cc8636ada7194431b56d18122009c40a56cf8c621052b5cc2af06615ade17190d6ad670f748a1502b85c60b84815569fa5ee174a0fdc591105a20bc41887d50fc61be40fd54e5a79e1702a36d4e5252928f62f081f080f301e421c4a29947a28a29cdc63128d94c7e010931e8eaf0e343ab47fd850a1ff29c7c217273547f602591fca64b0e04992528b85c24fb238bc2770e2e1da47d1401181fa4e3c1f191a324820044001928aa40301a4900568588c6193c20a5669808a46bc06b4051877e014479c565b8d3613bc36255d9abb24752b08c0450765562e29a8c7894eb30ac19088c890530a3c1b941478aba1622078c82926b9019e1a4834b028e019c53a83a901e129d62318675279216ec2cc865e81e3051c033846314ea03c42894a7583021632078c463030259a2033ca75028e398ca8a80670752527c2dd868d293a1282033ca75028e398ca8a80670b761a3c343859b01e2008cb208169172e560e0b582f481e3051c03393c914ea16ec2cd83cf0b32145c731955b243a03c426e957d21c34efc79896851e9503c6a8a85bb0b36008c1e7851701e24eba033ca75028e398ca8a83a50046019c34685990b2e16e487081290a62197cb4f552581e64eba870c6870d1a008c28b952509ba15bc1e8957d282a4384393916eaabb017c1195525a1ca48ce07983cf09a943960fb96be80cf29d4a8a81471cc60e9401185170b7a019c24281290a6210b4abe8b972c6e5a8487283d124b20f1a033ca752a2a051c73183a500462e5cb1b90e52cde137403350e5aa9e049635d81eb01e60bda033c34514ea54540a385170b7a0494abe90e51cc60e940118b97026e03bc03350e1ab8a371c18d83212c79019e1d28517172e398cb1b966f07a215bca8a824b282a55f42de806724b2197c8b790e12b8a0bb405893daa2df45ac8a883e91e91019e2b78b97282a0bc4b619233078e10cc32f806722de57146e393178bfe0c6ca9250e5a1ca5a3c21692ed262e0f1aa97d6372cdd049653a9515028e398c1d2812500454c5e114867aa1c315bc26e850d1b8e4c5c18a90e0a62f54bcaae9582a1c3438498b8d430a663532a7bc6890d1602ea87bc3a90b75398e1d6958a8e671ccc9019388828f0d2c53a9515028e5b14a4f8e6321ee008c2af9640a1ef29d40a3949f068a2e5ca0a961129a25acc87b85972a9d43de1a295152c22092cabe83d12d6e43dcb5c965b17e2300c60294f717a15ae61899620a1ef351c69d8b411ad2359468e8cb9080a0efc11d90f6ad6f5adc1909055062a0d4c45688ab114a5a8c44f56b7ad6e0c6c5d58ba517662ec4b1e94f6ad6f23b429b88e6ad67398c53a9515028e5b14a4f85052cc558462cc96110b79398e53a81472d8a527c7318597172e553cb54d63726d1553e35d81eb2a8954bea97954e9cc7398cb59549f8b360e9c2dd4e6394ea051cb6295150b3216ec2de83a71cc611dc5cb83452d1e527cb4c9637093604a407780ba9cc716642de83452c21051e53a8147279247c45cb414794ea0d145cb90ad2d6e5b3c88492cb2a2a5aa47318147235e5a6429856a9aa2a01fc73196b9235e5a64b5451098cbe19da033cfcd21fe44248399131012a019ab63c1650a55557698b8bf6a827170c2de859b07652e5e5cb955d28255ade53a92cb2a2a0714ac58041007601142de822f0d0e07dcb6396b70a26463cb1f56cfa9fe5b2eb65831b06425b365d3853517555b2eb648315114214d445256c991d214d447656c794ea07142de85992d655b161d7958a9cc7170c2dd82231cc55b0e17882230b7a5b06347868705e95afe02f822ead7b1c9c117561f8d2e587ab5dc5df0d255ade0c096b6ad73049c0ab56b78b0e05940ab56b586a622d2856c59925ca42b28f8d3b10b2e07acb2b81c523e15ace32f84670ce95ac6295969182ca14c2ac3d5870a7615046bb56578d7617aaaf0c59d037216f2a97c31517d9398e34786872441371ea978dc71cc535beb488d6eab431af4ad05577a7f2578253ac349062f0c5c53a95772cad5abead28a872d5b0c3c43355a586465692982c2b326094b5611d92d4ad57052c29856a9808a052c1d983830a61096611d8258ad4f156cb5281470b0d5a962ad80dead471014a8054c9874e11e4250543f8c9e18da874c6b9287d43962cc93b10c9e5a3c31b90afa3125a72856d68f29912c9e1828b269f333e3c8728f9904ae42b27d3c46f1b213e7e29d8ae49f233e448748fa704aa42ea7c8cf9104a2095c7cf4f919f22094c8574b1b86aa0d4c58d56a1ac6e4d9a59ecb390a762cf2870d0e11a015a7e2e1842d0ce95a762f4962f24b959060949640a6cf11f49b3569b98360c3c47256978322092ab08d6972d1d064e34781932b614f6e9ed810d01f63b7294cc01d2531394e71f96111ca55a661c08022a9931664b36801900425322b4bd47108255a561c68412ace31284344869122fa063c91055a9ad16)) (q (ReplayFast.packedGroup 6 0x14e469f41b98b3a06e495f5409a812293429c8e5e8a43181c29045ef8bde497431a57018af205fab7dc15d25995bd618a88ea81d3029c07451eda3da16c2b79cbbd062a33eaae2c6fd00a510ce2199296ab8307dc115559f9c261404496557589e613ec4ab55439466030c4da54cb89e613ec4ad540389f624ea951d5c52aea257a8e2c6bb05f54596979920b267d43ee2cf86369b8319446e049478b3e24e632a863684b7096c87d48db847657023e4d6f510e51e460d3933e897712ec92e448f871a149420d425b84b62564b7d848f118519fe0588022891f1acc32a842586ce1b9212dd16504b60d1c447425d8566471212dd2a307261f244aa85932bb2256c30286b32996236c11d825d084a19fc34e869b118624e424787d30eb21e442d981a7035621cc45381eb05660d2417988ef10a20d3c14788290286096a247d2130fd6500a12ec3930c46136c247892925de127425189472a8611e429c891910a2556c068806f04ba229a212c3930f9225542c995d912b61814362881b10421fc437c862d0806109448c8435089e45ec47754cb8f922554aec895b0c0a1acc1a288510a72150c4a3892925de136ca6595d303560d0445354cb8d3a1a6c461893906c6159c37352a38f9225542c995d912b618149b187d30fb2484c3f588212546136c36296f30cfe1a7434d8873118624e4a0188db06c6532aa01c23b066a18b408c851f20b6251a951c7c912aa57644ad860526c61f6441087d30fd6484c2c986b32e02236c11d862d08065c1442894031252567cb8392ef0946251c068851f2546229aacfc6910556127c05e80d1298a229aa01c7c912aa57644ad86050a6a251c22e89392b3e500ab83d70708ea24e434d82c30d895c1e40b8693093e168c0229662ae0b14e42a1894712525c0e23b96b0ae030d1442885450a72150c48c8947125211dc977849f07460eac16093e7019a45968b288a6adeb0c1447756f1ade213dcb7a56ff8c7a19aa8f3c01923cd5be601e80828f931f242cb85bb075224a49d883ad074a5be443981c3114e5bfc8dd895cadff0c0c29a88c3128e5a84aa755438a6e15044a384771251071e0e393b0a2cb0c5447747c9abb2256c48287c90c2243ea3e4c7c921f74e844ae47c9adfe2464aec895b120a115423285972e025bf444786b30d8219c4402881d22ca136c28a85170d8a1a7446187c92a36195446d824912b208ec87d5165920a4594ac496f112521a4c2dd83af074e59acb1b9542ae0321ccb7cd3a12df1550eaa188a6adff165caec895b11de0a4c1478873111e5bf60df85bcadf70c2447756f9ade62572b7bc3a909395bd624e8928aa5f54bc01156f3863e23bab78c4f7058611d449455ed8d6a15b4373543b8d6619542f353a388fa5a52869c5fb287507fe0ff93a31dfd07fe869820503fe42f2869d0ab0422434a8dec0490096013c76c4dc19b8205ac8de4b538d4257b436c4427884e09545a956ef942e13dca8e56eda16a1414b75c04509395ba61ab82b1065d5b9e2cf88aaa87f167ca1f56e5815e02cc29656e38be2191434f91b2adc3118c21a56df8c9e4a3ab6ec2e12c1d5b6e422885b061221027bcc13f02723de2b6bc17d12ed393e727896b09c638aab07c28103c5520e34494829acf093c19482449013172c14088089967359c65983571851415e0488056841f083c10e82170416429a107d05703fa083c8695057a17a080c8554f87873216c27becf7d027a04e47c34f7d9efa04fc82b4fe59fca3d8a7efcfdf1eb13fa67b48fe702763fca7f2cff102763f927efcfdf02763fa257cd60f2dae5b6c57d85f915f15b6e2f9860515fd5b5e300860d0c263a42b07d60f15922bf43038b08ac1f583c6dd96b78c1e3a6ab07c61527e53e5e1028f96a93700aca4d558f843e016a76ec0ff0222045476e55538156039aa9ed32d0489526e1088052a74b12b44805391880614aa7ecc3e31fb14d3600b934c86630ac4198538f821605bc7ea93a48e770624128873aa69b007c1da5345938614dc4de5255a4aa039294dc2730535430617296b6a10b292c42a817713e53eb67d690c09ffb229c451854f11653eb68428ffd25363eb2971ca0f140a153450152ab832e07ba94dc2cb021604fc41f5263a4c603da917c38707a9475e2e491f70e9a1e3c30d4f4f8b964e3c0394b6ba53601cc00680130ff12d765ae817702ea21325aec8eb02e627aa405c80b1aaa23ec0b989fa9017202c529817112bd202e0bb817510b91f3e37b85312aaa16fa3e4c1eb2c1d1f1e2f985d28f87157429647bb815a03da0e6c1ed03991bce3dd83930de51eb60e182888eab070c9d8473f8b420f2c2f546f78d1a4d1429845778d221a2c26945738ae6223c27988888ae7140427d8b5c8aab2d1c5b5452188aa0e64254c66b269a16c2253c64528224d34a30445b8b3e179a214c5f92a79108631e91d886fb1f94418432ba3ae526a144d2e30d910636208852a82fb50c490594108147198436886230b8a195c2ca81f90c821a5c191830d063e1bdcac792f32aa60a243368803100a202c3f887e325564d4431485cf0ba2111413e84a90412028c11d835b0f12483c9c8914900c23d3a051c27d031a203c29084a906f6013c22285730aaa1f243e387c50f9e483c3d6808f0e7e5b5c203845b0a8a10a40be80a285131a5c32085950dee) (q (ReplayFast.packedGroup 6 0x474276ac6c72c3a23ea762cec503e91b1e36388ce9c33386477681032049386608b8ed49adf38646b74ed98612324a3e3c5910f8d3b169ef82329d7758dc96644d381ea1af42694d8f9b1e3ade2f083d29b83044408190209b2b248444f831511cd363e2f095ed0cbe18ec347819b03ee34f607a92cc99bf03f40754cb7a9ce29ea06ec03d01b930ce02280dc91bb0bd43a7c16301751cd622691f88e430e041db445b8c9e116a388c711215608847794711842a085c784470da0564362376c6ed0e1a3aec1038eb68e1b083410f8f948ddb3ea47cb8ec48d8f5ad445b412183fe048201ac0350d91117e1a9835518210ab629d853f130507fe0ff817702e625f20ffcaaf02e2261a090c87310ce05d441d410983fe0484376810903fe04843768ef6806b00c4b3b803484db0d54b3a421398c6336c1a88d308403337c63883511a7904860ff8213043208047804109840e3bca01ac689233e119c0b292c080631b3c01886750c9e18f426d810924e600d49a3850b04da048422f92f505590f265a28543132d0ab62a486d5105e20b41e4890911fe241c45c846f0b220ab4407889d05620d04469445f9b02150429a8d73236a36421e4c5490daa20bc3de83c9186a46dc2af8d82879311bcb0380e30a8214d461991b5187109b66e08d8f0a8214d46bf91b51b4100d608480311b824ea42b791b52b0e11dc250826d1aee151450280d1006a2f0a136c53f0a7a27f40688bbb006b4bd401a41218d423652084c1650e4e19d433d815f072600c4327863d0a9204249a3850b2e36157c0b4816b024223fc29a8902824337040908d8f0a6a3682090c4db02421b2407c8695017a1b5441687b70a6a3e9c24941219b02360c239960701c60bc461a41098212467c36441098e4e19d433d815f006253841c0874f093605a4364868b0d6253dc01a80f9113a0d1c16b95e7054103e67ea938f22e100d601a88b90626306a01ac30105fa2392018c0350e4e19d433d864f024200c4367803502be3704136810907d20f84775816b02ca3c8477283c908be142c24d84950ade14c476885190c6203e409c87111e260efc1968855068a237222fc6750c9e0484018826d02120f841f481651dca05ac790867b006a057c775971b1e0a172c140820b01fe485a1e4c4a50a0e5c6c78285cb05020b9c9c4872b0e5a47ac3d28cb703ca3c4c00986310792110c7a0426d82d219d43278121006209b41f483e11db509b60b486750c9e0484018826d07c63b7a084c6750c9e0484018826d07c604240b58f2682130b8c33a864f024200c40af826d07c63bc436486b101fe0422136cf47006a370436486890d5e057c84f8111012e05ac0b48165225a412c838845f06da0b8c055922924aa04dc2b89297258215ba01ac6750c9e048401880352766024c8a183dd1e8d024e1f183d71e6500d633a864f024200c402f803502be05ac0b4816504da117c1eb9041222e3f0484a809320d5117e838912d2096427c0498fca84db0f6c1f09113207e424c83480931f79048697e83d309961b1a064c3b7070210da018c03101923cf40b4816b02be411c84e80fd22421b2435882e302130db445b40c9806248747e4816b02be05a4890909d02ca411c049906e806319ec0af803102d605a40b28b3b00be00dc01d86c90d160b5c90e81090192425c1f69090821341b41f690668193055c7d680c907da410c0498fc481933ee4049903a806319d433d815f0c9e370433083c701923cdc77483ed013e3cac01881090ae2142cb8d816b02d205947818f1f237a3b64771828100d204840498ebe824309b4386804100fe3cd420e845e8213027c2b7816b02d2059425285071e3e3b64771971b01563c0c08482e7087a4e2479a87250c621c343988f111d7e04ec93540318cf619d4327815f1dd2146439a8f0326625c6c77d848909363b3c0b4816500623b6477180ab01f204e439081208e9f103c9c0871c8e6b19d40af8ee902ca188c77194e1081e4e043188f1103161c7424d8ecf02d602a409c87351e3d1c7697283b0821315bc0b5816902ca129478f8ed90e3e3b8a064c67502be0fec84b93d31b82188cb8c90dd0912141c24d84950ade402c0b4816b02ca04240149043223614c483680a70c6204e487c80c90e9e1c7286ec6750cf6193cb8d90dd041a19ec33a864f2e3643740af914d212d5c6633a867b02be0fec84b93d30c9e142cb8c90dd2e374cc495292f503ee006401083b6ae330fec106914d812e04440b4816b208617b488d4f459e8a0fa48a657178a161b3ab3bc57d0d9d542e2a185451b913fa623a950a9f033e047f450578d820c5a7f2c29f03a51d6612c823b2cee1d62310c0270c42415c3c787069f070fa49e946ed841a087c10c90a68237046c3764f3f8b963cfa7bfc13d1f053ae67bf8fe49d6b3ae4b8b8eb504a23aeab8bc25304aa3bda9fec68b27f954c67ab85af1ec13c3624d83b69deb07ac2f5868f05e53ae675c8ef504ae3c329e7c3a9279e4afa668c6b32a61276e305869b2e1d275e66889db0a76275a668c53f0a863342b8ac4832d615c4e4fb89fb286227cab88cd250a7e27a2b87d51d26c55c3630596eeae1728cc29d8a50ae1314fc29d8a2aae0f5c1c29c853513ad5c1e4ec8543199d5c16b828ce10a7e2762b82c5390a66276a732ca470a7e39924f7c9ef0a7e) (ReplayFast.packedGroup 6 0x7e47ae870506de23cc3b4877b064e17e47d14261812e0fa425784490f3e0044142827704fa3d9c7b78f5d1eb619cc1118261054508667af808704323d8c225848e86f7063c7ab421982de038408c816d00d2021c31e8eaf0b5e00840cd818f032e13147ab83d50432178c8fc91d1088e0dec7b245af81563d7c0438eaf091e111c7b285af1eae00ac10c82e3102916fe332829a8b5f0e1c75784ad05b24cd47b08047231e5a64b1b85db2cde0f32256cf5f23b63d741b782e3116d123e055806905c647f2043ceaf010e09fc14282791eb63d7c7ae819702ba059c0b1816b1eaa3d447a993091ed603f42308f570056086402988150dfa0b6439181f724824f542528f630bb649247b085bf2a620fd44834461a3b60d8499143f180d2480438784a5005a49247b0428380920a0c2e487f90fa20014ae243c582ba05ac7aa87351ed50e860f492fe86f718dc24740a186f61784050437b894a00841ea80a181423d8a19bc2151ead0a5e04d81112e010a561748693102e02d48be8486842f3d841bb8336840f0de40c380071eaa03fc0f087492346028407540ed8726001c7aa836d03463db42df83db0b5e340a003cf6d00e605747af80ed1ec6019411280070e4e3d84a9883db0b86056c61e818b85c63d42003c72706f601cc03282251eae3d8401980ed1ec60ddc7b683db2a62062c0038f6702be3dac22482d9040e12bc7b483c50b061e743cc83a1083a119a103c4ad0f621cb43d296d908c1062e0fc8f6d042e207c7ab40ed82b63d44032807302ba3d7c1138f5d05c60a52039cf6d1eb201940fc80ed040e3da4393815f1ed601cc7b1829700be49647ad801b004a3d5ca98818b079e0f342e284c10e323d443a28741035a09447ae82e50ddd01ce1bd8f5900ca07e47b685cb0e4e3d841ed837702be3dac22480730f4647ac3d091a305ca0784007882a840f01940fc8f591eda1c9c7b083f1040e3d8c1bb815d1ebe057c0ad8f6b1ea211241738808840f0dec7b687271ec20fc492c805f2a62006c1e792d1020e241a076c7271eda3d647b785c9050601940fc8f610c3a18647b483f10f1208a47ae86c30c3e1f9c8f996dd03be03b41038f5e8c333dbc30e8f611eda3d642e4806503f249647ab95310f1247dc1f6874d1ece1e3c2c186190d824f3230ecf611eda3d642e4806503f2198433186651ece3d741148f572a6247dc3a6878f0c3a495c7b4461d87e21b0c30e47899eae54c48eb42998036017a003c00705311bbe377874b82ba3d7a377cb3b1eda3d5c10b874b1ec61e6c377474b9eda1c9c7b0844906ee0f6c4048065044e3d62377cf6d16763d5c10b87b300ca1cac11391eb27da3d62323d2ed1ec90a5613b836b0f123abc04c874b0206086c7ac87050f1a1da41ae835b052a0a6c3688329049e19848c48f5b00d61bbc3238f6f0bc219723c4c36b04ee0a1c0af925900be01947b5801b0f8a1e241ae86d3079e3dbc2f0822c8f8b480c3d987b5894a0f323d9d38901d63d4c07f81591ea91ec6256810701d50a5e0ae8f5f02b60a040ac8f511ea60b9c3d8872b0f1a1da48f581dd1eae06443d98f5d04060dac0f1835d06b6171436883290cba0914330824f052d1ece114826105411ec69c4879b894a07969eb805e81db080c04381df030e49647ab400b80960b9c0059211242a486400781e48017002400580ec8e53062c17381e50e524e223b5c46b1ecd1c1e13b87d08ccf0fa411080730f36016a325c3430499186e92e8f648ab3205c98343798b963db2050c16b29bd001e1bb8379087e001c1e2815b1ea2057ca6f40078b5e00cc3d287070f461f2c1bc80a11d5e15647ae8669000e186a050c09b00ad001e907843f009e0284003815d242209dc7af45598e4e3d841bb8379087e2cec7ab95310066085c7a78f59044e4e6402e92c5003207c42e292d100e629ec43a87a30636566a0e8c18f03a111860af8f6a86f7056c7a8437987c60f5c75782998e4e3d82003c06d1eca01ac7ad80070b963dbc7ac863105310cde2e38f612a620f6c98094d90c350a669f18343283908762169554840f1724103800b02d63dac22682750ff24ee40c58f57066e3d6a009cf51261a492a003c21d0b8e0f8433380a1087e001c039920f0025001e33380a107c210fc00380138f661182003c3771ec2004c003866704f202841bc8299049e171c1f0843f0e0248643f4805703be186c7578f590b5600ec1bd8f5704a23d6c9f186230c961eac3d8846086f708944db437987c209e421f87650ec21dac90787ab0f6a4c04325837906ea0dec311841d082a3d92230c3790a7a1182266cf6f079a0f3c25284cd098217147b58f69089a059c7af82850da619343fd87c50ab215c48cb92c709e13ba67748f3107c64502774c3d707ba3d0a278c4f11dcb56b4ac4850309fa24a2771c4fd2de1305660a85e125da0f3c010838b03ee18ec1b3865e9baf0c844b04d958a72375a6c7cd951b1e0c6c1898d1c9b1f2e941908bd099df1b5c34b965e9967296429c8e689937352429c89fa992713ec2808e10982b17849768d8e843f087c10890ca982750e46ae4b33996633bc1a88c9a9657324c6af835119d12c7658e8c2706ae32c258ec35506a6304a58dccb306aa0d4c60a44bf897e12dc34944cb89962c7459583571685132e58d8b2906a22cca262c4c50996))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac3398f6f010e1134908409982b6062c0d2400d801a027404c80a19eaa001c757408584c21c8c082800302ce058c1428f5126123d8c04280e71ede0284985400d801a0dc41b5874b1ea900361308723001a1d943b387010e7a016475780071eaa3db40bf819702363d8a0cbc571000e3d541428f5f03523dac2bc81971ece198423541a982d205947a89309250d065e027844910721c5a08dc57100063db413087ab020a046c2e285e103523dbc0428f5102ce05a47af8f6b0da6113413c864c823707dc01083ce801b0a1c0828003088e065c0068f630466063c9858f6d02363dba006c1971d5e0164380804904c21c8c08282851ebe09dc13993df1eda17141f88f6b08924844006866684e70a1c1198002832f098439181050006111c00382251eaa3db47ab811b1ede09cc7ad819723063d8c02782851ebe1d8c12782470c623d9403684430e0d0a160b3816302d63d4498493d51ed509860828003088e1bf439c876100b23abc0038227044a3d547ae8f5706e202740bf857104c245dc7ad827384e609448fa4261888e000c7b682271eba001c7aa8371013a046c7b785c503d217842ef8f6303521fd414e929b1ebe093c7ad816702c605ac12386331ea23d4c7b586231eca12bc20441a98cc219a43b5411b84f216fa02ccf6d0006111c08d8f5d04463d5c01581ef27c201647aa83e902b63d8c7a885e1010a3dba08dc10500060264948958f29363d841fe83e91eae3da47b193df0bc249247b784c1010a3d42082c00303d60414757811b04463d747b6809904c21bf494881a92b1d0986082800302363db41f88f6b1d5e088c7ae809900920b643c38723033206947af8f5504ee0dac10c835d1ea203d447588390aa61c1a08dc1051d5e000c0f582d9088e3d5c0158f6d03de1bf43918199023507be02c83f503530fa47b0918f1ec5046e7af81051eae3db4757802b05b2111c39181a51eaa025c1b6821927c23d4438180f50e7a1de40bf87ff064e15c408d41a582b605647a892611ea506660ae816702c63d542628f50820b000c0f582d9088e089c0828f51000e3d547ae83711eda066425280eb0e561dec19388f30bfe23920ccc0071eaa3d741b881991ea605947b588eb095e0f4c7b14199800e3d541b8809d0156498492a872b0ae21dec19387ff02371b0428a8f68820b000c11292c503d60b640038f55044e3d741b8809d1eae111c0b3816105d20bbc07a8f5f1ea6055c41b889b11d6211493f883911e609dc7b183c30782478494681a50352046a001c00300d7019475740038006056c7aa81110006056c7aa81671ebe111c1b688668007111c7a8806b1ede01941518f51088e3abc1bd8199012e000c7b484ad020a468c381805b07fa3db2035cf51088e01ac19b81ef02063aba0f7cf51000e03fc7aa406b803201747a88eaf03de3abc7a880fd000601ac7b441ef820606667aa815d1ebe057c7b581591ea6111c0cc81f103de0cdc2e282d91ede498422682850e56123c3e68099053506667aa815d1ebe05647a984470332065c1e28f5a80073abc223809701fa000c7b78337031e3d5c01580530dfa1c8c1308163014209fe98480e680073abc07e8097088e0d7c15185af0002000c01591fd1eae09e413f82611eba11847ad45af81fa111c15180970b5e014c00493328b5f0dec0248447012e0a8c40a91df1ea60a140b18f5e895b3abc7b4811309563dac1f88f6c88974f5c02e4447888e07e403244479eda0884757433783e23db451e8f63066e3abc1f4886887e305a40b5815f1ea208647aa43379eda0174030803925a254c443a406b9d5e063c7ab802b066e01ac7af815d02ce058c0b58f551ea24c247b580970956014c8f780e680d73abc0c78337032e3d6c0cc834f00d63d540ac8f53078b0cfcb43406b832e3d6c13e834f1d5e063c19b806b1eae00ac024809723be0f147b58f6d02d208647a843c5889230547b143a182b604547aa41139ed24c34089815b1ea90dee0888f5502b60dbe0818f5086bf112c22684471ec63dac25d8f6485371ff47ae408583f202140ae816302d63d547a98f6b06f601a407e83f11d5d02160fc8f5f050a021400382271eaa3db47ae80ff06de199404e82e305361d943b092030f0e49841ae8f530da612b2042cf5f03f23abc1af8069000200240428f5302b23d5407e80530dfa1c8c943435f9d5e040c7578f5f050a09847aa815902be3d4c7b5844d06be00ac7ab8223091e02647ae435f82be3dac369844d02b24c247a9828503f2012c8ef809901363d747b38f6d05c64a1c39591a30f1a1c0c1af924300b23d6c19483fd032e09147b4829f24ad0dee0b1816b1ea63dac03483f11d5e021c1d083c506f50fc622682271eda3d7413c8665013a0dc49c3876905350e860b58f6b089a058c7a9806926123abc04b80872d260fc47b14087810e3db2151c2d903de4aac0fa818f1eb63d5c035827f05460f141d08eae85470b8c7af42619eda086675782211ebe0b8c10c8f6f1d5e025c1308f57005620540298f530dfa05943918f6b19be12942578eb71ec5098610c8f6f1d5e025c7af82a31ec60fa4130805b1ed61bf40b28723098b20347a944ad82ca3daa10cceaf012e08647a98165010e08847af82e31ebe3dac36980970e0a1e3490342a3895a0b647578097031e3d7c2f08a3d2662) (ReplayFast.packedGroup 6 0x23e95287ce811b08ecb74408b8a2a127a044c60b0b6d021e01185a704860216207863a80e75c2c2a192b280db01ec21c406b8d1e1a1c179405b85e20584a7e40598c7e16543ac4057837e4ec202ad3db020e045c76340538d8e3b541aa835711a1013602690eb04aa42f2026c25704a642c2024c673054900b625c84c323a100960bc931b263236ea009c18f0ab100468e881f0801b16642e0400b8a5a106a004c5db0bc61a4a003c5e1079d00162ec96ba80071b8c34386348003000c7578001000a3d9c02f803b1ec20fb47b64003800200147b383fb1ed900060028f67000210f47b284411ed6001c7b1800309763da2001c0031eb200147b3800108823dac0b58f5f02d23d44173815f1eaa059498480110af604041b69254800300147b38011001a00947aa80011d5e00247af81671ea203fc0b58f6b0af2058c9848f5300063d64172920d24aa1cac1b891eb1eba2cec7ab818703fa0782004c0051ece004400680011d5e00240128f55000e3d8c0018f59009a0a04047873d00163d440b48f6b0af20db40bf801309820792009c3a11ed1002e0018f59000a3d9c00880090502001c7b182e700161d0c25281f9089500260028f670022001c7b180031eb201b4034808b1eca3d4c1c3816102c63d447af87b5001500060128f55000a3d9c00880031eb2004c034800100123d4c0b081631ea23d7c07e80552509004e0028f67002200340018f591eda083492782811ebe059c0b180131ea23d4c02d86fd0e464832012c0051ece00440018f5900e6056c0ae8eaf1ea2514c7af40118136027c050400d8b8a003475780071ec60a641e7400d8b8a001c7b180031eb200341e792ed06fe3d947b0806d005a0824922400d80063d6414081db03ae3d7c00980490331001e0018f59000e3d440b38f5f050200147b3815b1eaa027c0068eaf07c610fc00882090dd5004600183791eb100360018f59009a00147b380071ea2056c7aa809f087e05847a9806902ce3d7c14092112432483c008805f05b200ec9318f61094a0f5c9344007800a3d9c21f80031eb201340038f55013e00342578f6b02d605947af8f5326120a041738069242247f490c80fd1d5e00460018f5924b201947ab81f927d900360028f67000e3d5404f843f001a3d7c0b18f53002203fc900401180063d6413a8f5d001a3d7c0028f67000e3d5421f809f00223abc0018f5916763d5c0fe82e5040d00360028f67000e3d5421f809f00063d6414083790015001e0028f67087e000c7ac807302b2057c0ae8eaf1ea63dac7af809b095e1c7a002c0031eb23db41058007001a3d747b680051d5e000c7ac8b3b1eae4a2c0c38f5f02ce3d44172805703c1001e0028eaf000e3d540018f590e92468c3bc878b004a3d4407f8053241a0b947b58f5301ca03ac0b180a5094a12bc7af82f11ec60a041b6835b07a60f341ae8325065200841c486d3058e0b142ee8f6e80af0a6402b402580063d640b38f5f050205847a980051d5e00347ae8b3b1eae061c3a4878b0e8a1d047b680071eaa1c9c02f82e106da1d44a988019004a0d6c7ad8d670359015e2e285cb079e3d8a006c003000a3abc92c800d050e08b2029c16b03523d7a006c06b000b3db40018f59041a003404b8f5502b605640ae8f511ea63d7c173837b034a48c439591a3000a47ac38181ef0b8a583a007c67308d5003600680031eb208340078f630b960fa45b582811ebe004c1428049a3de016a007c37b001d004e0ae81671eaa03f47a8400f801e3d9403680031eb2083400682831ede004c7b48049247248f40298f611eae0094002924906fe463c35c84b70b8a175c34987f9272a0b0413d8f5d26463d6a024c06d00063d6437e87010e464ca47af816702c63d449068f528027000c7ac820d00263dac1fe805b0dfa1c0439193291ebe059c0b18f51095609fa007c38700063d64106801325da49748d285c5001e3d8401683f500ae1bf48f987191eb601248d4932b08fa04c4027d32d049901262cf86310bcd003e92e92ed085a119ca5690b50b3e1c72006c0031eb20834044800f1ede004c7b58449088a3d8c7b28387001a0fd49768f61085a119cb428468801b003c7b7808900263dac2248f63001a1bf42228f65070e016c02b8113004a00b47b0925d085a4934233401380063d640b4816b02be3d440278f5e801f022404680031eb211341af8f6b02d205ac0098f5e801b47cc3978723011a000c7ac800d0b8a1c640ef81e31eb6061400780491ea20b9c7af815d02d63d547b59241088a129430d404982c205a47a98f6b088a3d941c38631049a106c194926e801b1c8c04480031eb201247af800d1ed605a40af8f51009f4fec7aa404982ba059c0b1816b1eaa3d449848f6b24821114252922f1ec900362228646800700340018f55000e056c1b78eae8007003400180591d5e03fc7a882271eba3db411284470e4e017c00d80491ede199410b84cd1ec5012600180591d5e08947b6800d0e4e54c47b081151ed203fc7a881611ea601a40b48f6b044e059c7af8f5d013a0dc47ab80491ec6013c22480ed07b61c5c2ec8d030cc24a9432c405982220032024c5e109820f4a006c00304c21c8c0068f5d044e3db4757808507e2012402c8f5f1ed61c0c380873d01323d5404b836d02fe086414b85711ea23d9c0b08f5300d2)) (q (ReplayFast.packedGroup 6 0x1e6c3c7834b068e1e7429f89a68f3b1e6c3c7834b063614fc422479b8f1e0d1c3c9d4a117591e3e1a383152be60c541a58347064214fc41f478d82c60bc23c5d0db047e43ca3c4c35106611e1e70d8a348efb0d4c1a889d08ef7474ca6347798a8652d23b7d7110a86501a3b5ce370a763a323b4cf810e6f1cdc3b489b50642269a3b4c73706360c4c4fc400980120bea3b3c00905ed1d961908d568dc31b846a78a4d02e225623b1ce8b282e29923b0c8470eb327940bb8a0489a311f406f816109a11d5e2b3905b0d6a1d460b186e68e9b0c84457474bad4a156ca174749897a058406f47458e6a1ce639c94788e872c74595473fad4a156ca47473d86a65ae239cc3152a191cd66ae896506262ffa027c68b0d22013a397c0b7026912c6239855109611cb634e869718e11caeb0286a9194513166e38e7289531a7c26243c58be212a217fc2ff07890d96350836481270f84049472388165c5238fc6990f8d06a62b881a883bf1ae40ef426584ca470a38cc59f28751c5e35c873e8e231b44b0f47018d821c02387c4752dd91c1e8d78a808e0b1af43ab46db9d961b6a381c2bf2ce51c0634b957689f31af4b1f444d889a13e237ed6512ca91bbe2b895c68dd7166caa54631857a54ca218c60b29490e261bf838909410fe66c88da10a9e36721f9c043238d0fae020838108620ed21efc63125410f6634492928203040477483e707be0f64797410182020fe41f983eb1e6d0fe689d83f91e550406080913c8dcb1a1c347927e8dc31b840b9817713e91b86a4b88f48d8f18f4aa846c388ee55aa341c3bd03aa4d5a334c531029a10da333c3a9293e16ec346859d09424ac4a4e46658a2a4b6a331c1ed034119361df915a83f719140fd945a8c8f057493b4447888e127230cc619115a2ecc97a86468c9701040a94647860e2e4a319d1f12791187e23c81a52be1187696d847718f65aaa30dc6bb1de91866a3b8c048bcb164497041018202452a2f1c4772886478a2efc4690b09176616a80d8806300c4a9b45d7876e010421b45d583564be21e4c5b326820f222dfcb950b7e30b418a8ca08b7f0bf41818d6c8b5f16bc75286491d5116be32086451d45162e9e195de8af73a9c756863f1d5515e620583a50871133635c84d4898b165432485d0898715a4b3f44c18caa4a3a25dc6b7096f0d9c17942718c9609c2256c40f2d62121406b8045007a4d62255ce0509f62512254c59128b60df49cb448f8cba18d2230d3430cd503ae32280ea889b11342758924889b113427784fb1b01113647f84e11201112e0228f0c889311dc282855b25060e0410e84d102b6162a223d5810b0d11162fe95ba8887142c97740ed81da2cd21e4c2af059903b60768b1106262212008c01105ed03b60768349079103b6221850b01d9110e06889970a7e2d22076c88501da2cd2220c689092e1b2a21fc2b32b5110f6158880e8847159c23e92b8881306ac3ea876f0d0616ca1fec0850d1a4b021f8c353243d09ce92d863a8417082c13943c5860a56e2061c0bf018627a21e1c5f5077e455a1e0c1a50b5246e400c80d4874311dc1bdc40f2d610de62cc8085001a4d6401f826500f50dc635287b90fbe4eda1b7c6a5265e174a1b6d6c702690d7e79784231e590d767b9903c866f0cdc45c830511c90cde18e830b18350ca600c801d01ad0c9e00e80212b1a2f741db42e980824992173d593058b482c9b142a38c82570a14ec22703e10a6e35986e685330d441ab8d0c852f08ecab6428589d60efc3fb91ce850718a47c2832e85030acc98295f684ff5b1c91d427b890a120c8c54279981e308213bc35122f21df41b9425d9b8e3a3a105c20b0e21009601293f504ba182c2ff8e9084bb4fd412e8e9a84eb342c62182fd179509ce388820903fa3bfa130c55f2cfd09762d593f52c290226044860b2a39093601082448487103c9384219803a005c0e74217ab7e16ca106c6510dc9078e23a84792a9d075e1d584a08353075c0d488130d3634cc190893683bf16841e585e4835306a40eb41db8566165cad493b083af1a5c4a983211a9106a60ef81db03c6194c0d481d71cbe18f433e820d042e19b440187f10c520d04670823b068e2db210bc34716da0a3c69f420d83c6077c0ed86530352075c5f7831b04b507be1c0841a83af075ca4a8d4483af1a740f7820d03ae308a106c1ef0d3634ca0f7c1ef062a0c84452834111b1081e14788290f2619b20f7c63d0cfa07bc227866b10061fc4314823b062a0c844528347111907be0f785610dc21a7434d8c650d2a0c5418f8be504ba2b9a0f7c6950dce07960ae858883c71a644a58d4283b71a6c34c869d03c606a432981da83c718446ce86950c221a742b286e706ce30e20f0c5431405077e34d86990d3a19540edcc771cba38ec0ebc36724ed06b62a08dd88353237c73041a5803e006c06a41998332289c05f8bd48333030406189ae832f55d4acf418ba44a22b2026c04d1f523e4c1288fa0830f061c7ed810d1db5061e07d81031da106162a58e5682ff38ec2a78e5c82f3398471e8e70823712842894113877e1752082d4cf0b2a53c2080cee907de3ce2076c321060e2d2c8e48b1e81d717c42c884a881cf3b7470c40e588ee1a5c96d84a109b602861c9970e813f046419685310806540204ec4752ded026631f85fb0cd5) (q (ReplayFast.packedGroup 6 0x37c638c16126c131be2ae85868baf175c8da4c679a0215746864c658746127261ed4670c224c3c7bb4c3b9876243c1838c4298770c2419088b886bf0d7c75e4c398b2a434a619cedf0222409a602c59128d6206c3ea843d091641625f9c51300a90e7e08180ff1de10dde1bb839e97e318fcacc4bef8d2212825f6d25102ad2f9e2c883bf0b624bdc9cb4be5a18240c25eac2031ded2ed631f866a97673b2434692b88423084478346a98b2217c42d8460f8d523662301cbb30c063a4c3078db08c07180c2fb8daa97672b2457e85f51601024e0498f472d66453a5d5c57b2271047e347868b0d22047c2f54ba1aa7a18ea049d24701263cf25cac3a927a1190e099834c88a3190c228866a972744e4893862521e52dae058849907e52d262ce818f0b792cae1b395ec87770eecb0c4b1dae123844588c54314911f9e5f687e717dd2bee3af825895cf2b9cb0993f11b52185c57d4ae795ce36ecb5b8b0895cf4fbc9f8860915912a4674585331cdd0896112881e8a4b1494b4a42e385c64482540c6bd09aa4ebc3488a3c85270a2c1498b7c8e5b1a6c3964a7ba2fa128251ed5a12a5d26d634989af890a120c0114997932e3244548831f184d265e4cb8afd060a35724cbc30d06122ac24a9c953132e26e418689f8932f0c1418f89ce92a725ec4c6830912f90e361c693049297167c349435d9ee60d747ba842b209124961868c2c91c72c24537828f1571237e10a93e0915b16340af8584907312648ce48378dce05742c34809901234223a6c74d11ee0c6c5da474d862a1d32415c3530db120a64ba8d6d0626301a406ce55077e3a92404cdbb062a2f223ffc3bf1d711ff628a8c7a8ff7040c07d8ecc8ff33f5c0868ed68fef39fc74247f589c258aa3f4cd791b920e6c6f5407d987632041df8c66802b01f400a89e28fcf2ff42a88be68fa3390473d47cf8a9a152c6cd47cda8d64a7cab647cb86724ab233fc0370cfd16be097856901bd138e2a2854113fd0bae17581f6818f151448940a9a952150c2a08a20812b025405488cd09c222fa054c4e309f631ba04ac8bd18a613bc630402f805e025412980a9027a031a274c72f0e4659aa252c4a50586368c274890e8af716bc2bd47c7812e02447c447c588c61ec23dac28b034e085a3d9c2c31286366427f8e468f6310dc9ee84348f574ec4134867a8f4b14d452247a3889e051a3c7c78f14411e7e2fa85911f0d1e3e29b8a448efb103c9474733adee1a3495f427d8b4e0682004c00904f909c614f81bf254a09c2398c533114909c61a581bf28be19ecaf08270800f15dc003878f069654b4003878f0696474c514472984da33022bbc0070f1e0d2c1a385772a41002609a80b9003e1af4397816102ca59240b18009079d1c96b1b80230b4e4da2389c3cf2c911b4e29a89ec8aef0d2c00383150f1e27ba2abd4871755134e0df829f0b865784952867b04e310cc138432d939e14e463e40bf8ac6134a003c0bf068e0d2c3c78007268e0cb2291c8a10a8620fa196c32d062a0c4c4a884d78a72216a196c32d107e14e4452432d89b61e943da427d8d1e1a3407980ba84df41543cf41b38c1a185c681418b9562182c55240bf817e0d1c1a5878f268e062c0ccc9f90a72351a0c5c31b0e6e062629c88ec824714e44dc40e9879e4eba05fc34706961e3c5d58539134d02ae4fc85431a5d029ea6089a480fb00543894069836606f401140158efa00544fd404ba35e30ca00ac3571371001e1a583470f46001c85a80150e1e0354056815f0f6500562b18586800f158c1a3834b01b2155c3e287a30f1e12941a1948f0b0a161c0ad815d017e048c034800720663e2c02580ab2aa601f4133826f0866468c89290ef218644540c48014800f0d0c3d18557291e16141a5858702b605741a3878f0f8a02fc091919b0aee135c06c86d100a60b6435e82fb2b42001c053916d202604f47e6807d04ce457431a90ff0c4a062a053c78f094a0d2c369901720a204f405380e91fa21c9403e82670e62457c881832d2715048e8cd857709ae1b4483990630da6014c83b86bd05f6568400340bf8b0e056c06c80bf203603ec7f340bf8b0e056c26b815d01b2129405f811d033240041a98bab25ba1eaa05fc0bf20023f7413e80ab195a048c1aa8732817f02fc0608b9c84fb404c7ee86d30a46405c807939b235646a42068ff7079e09f42e285e10e523fd22abc7c50f4615c43c784a506960d1c1a187b10ac6523c2c3815b02ba57b42bb87c7017e1ecc06c8c9b1fce40047ee90130aae0c549a38cf68aaf0d4408e9389278e155a3e3c95311c6047483192cd1da91ec63e2878f068e1f1c2b087b08f8f1f143d1878f068e161c0ae95ed0f611f163d1834b068e1ed696e87368f6711d48c8849c8f4b14e41908bf08f471e8c28285090f1e0d1c3d287b30f6a0c54189853512a11ed618994208f67150c5f0832111411ec629c8bf28f4b14241a583470e6d1e8e3c783470a0a1ec43d187a48f631414b6647a58a0a14243d247ab8f461e966a385351a5d1e8e18d96c88f1f1e3cb5281610ab64ea41a38b97062e1af49b081eb0f1903160629543018202fc5f040c59266216c06288b08f3b141439f478fa7520d2c3c7879d2a2d1e8629f87368f3f2e8418988e08f3b0d1c1a593a90f3614fc4da831310b51e6ea878bfa8f1f) (ReplayFast.packedGroup 6 0x1f0c633c15928e50d7e1af8c770a7210bc7f0857105361b4470c83211a0e340c67e8b35194a33fc11d84ef18ce4dbc9568d050806578ca614e198536366c70c8d3e9cbf08ecae1451f8a3e4a7263bcc772af936c63288d9b1c321ece6d887b298ef0d24506832113c9310e621830f061a21a2621c8b906462a225e2c30b188518163e987eb2b850a6e3028bc513ca0a6c2178c771ce133de23a95fa98ef26a463b4605853646643024ac59cbe4b12302c42f053638145e28ac52afa18145068da313523a42302c321108e384461d86051fc226a4742853919ed397e0e081b5178745f424f49a988ee1f0c2ae948e85372f14217829b135227945e1850b1ce12f0e6858341277926a614d8bc5085e397c28589a90a7e24141898341178526a642383131351397e099829a93530d044d449fd8a6e27f26a1c6b32bf10a6e9d0829b1a86397c738c53f1a01397e72f8da38a7e368a72fc3211c2314fc4824e059cbe36aa14dcbc50536136c2178fe11ce2350c73986b72afa3a3c6848d0b19fa2394702965b1042384463b4e8f85661adc2178ac51d1e2b9c012860503d6078c17b81610f863a4629c8d9e9d1f0acc35b8fe11d0a14e42a28d9f1afa157423b814719824ae49568693089e18f46db84030b1e5172742c6b70642240434d83470d8a22144108539051e1be448194610c7a3302739cc3b2d36342a6a1cbc51a862832738cdab1a06397e19089069c231be40a38cc1089e5bfa6ddc4730a3a12ca6c8c23b253935de05d81d70045281650285450a7e35da502ca050a7a27f206fc56701bd31de4f2853919fd107e234858885372f140c1842f178a107c2bf8d91054a0574373829b0d161adc1a68c7724b2482416b4c779d8a4c741188c769b232f14217841f06bd36360ae86e88f470574373441f8a16060a13ac7a304e90d7e1a3957c86bb0d74081835f1d86107c2158ec09b0b103c99e4cf79b3e240c2778d90978b4e845e24cbb99760bf418988b899772e0c183889c8f471e8c60d8303174531deb3c8aa4978b0d24abe41e38d1a078a562ce111b75183630685f31589280650684e114011ed62c880710f692d2e18088e48f470c549e0442f969633ec21788ff06821e8a5a5cb4b085e0d1465d4b4b9696362c5a5842f178a150c0f089a90aba52c472f4c05873a23f25e2c341085d2f0629a85411ae92d2e1a2842e8c1f15743e1963b0a5d10be9d0842f1782183c5e28c0513fe2d2c29f8d84980b36341a496f2885f2f043078bc5085e362c5a5c55d26de31dca19442f97822f143078349180a2d2c29d8cf71a01090e328840f085e090a602c55d180a144ca194e618d6e337a720c651244e1b8c34481630a5938ee2a1854113f9366e328855d1982489c34481630f8536666c2853f13fd362e2a1853b140936262c886a52c05183e9d0860e9b03150c4234cbb8a862792605c2b11815124624884089817164c5dec23b0505281ea5684d88f470c4c5de460f98162f045038bc50f4636343078b4b8a76368a307cd8d0c1e150c506460f8aba363465d8d0b18860ac41a8834b169632fc6db85930476183c141846f0c7a204c6cc4cbf8aba103c95c852f0d121d42307c5930476183a3d1c7a3197d35261848d08997f38446844b458b2610f23d1c7a3168a150c29d8a051a020d2467b44c1881e13025a2ccfb1b0a14fc72047a39782281c3028c0b0f4633ec65f8b4509b6337c35b8d48997f157434a86990d3633043738d891b0218f41a7865508fa4de46c54b458d8a208437c8309186a1adc660863d2b322d123d1cbc10f46136c2708cdf0d6e1ad4b198309186d1e8e5e08c0b0aba281c2a18cbf0f46337c2c38d838d1205643e14cbf8aba1a5434e869b0dce0d9c4dd8c37180b11f413047a38a86157430286c510421be46c18cbf180a361c9b6829b0c7a05743d1866a9b0f0c246824d4393ca0c844234cbf8aba18144dd8d6718ed32f62ae85de978b2f1467d8d711b1a38ec2714b459a862d125e2ccbd178a15046cd8cf8997b15046be4bc58a8615041a489fc940f36ac6818a07178932ee35b937a940f361c2a18a06981732fc65d8bc1197a1574a0c88d306ce32941838c0a997f329465f8cbb17820c246058d83197b14ec65e4d838d6e4df23f7c7ef1b05397e17e89ba9caf1a3c15b8e55848a5b4a0a9c4630b1a58d40a987b10036106a70cc4630ca219d26d4ce1919fd2f065e08cfb1b522ef418988fe9b53360c29c8da89783395429a8cff2b662f020f0c53503c1395629a834903c12bee57d933e8fdf14e44ff460f85620cbc14187810c7a1fbc409860e9c8327fc71dc349062a2ef270dd2a72c31386618a8bc09c230c844864e059a1218146854deb83460b5a6e4caa50646239257dcafb0fb936c621796952a7936a61a489fe940f0d2450347b3a4e21eccb694da1880a4d4a001c651000618d40b586870419109635b84249b3b05ac3714d9b862a2eea6b3d36d0c7a51d49544d49861230d26a1c315068e2ef269fc5450a7235d2043c3a30756021a4b7c3af12de1282699c40f010a18e42cf92369a1b3634b008daa831b26bc0c6802282670d04abe4087876a4b040998086978b0c545e24cf7862a2f0a670d25b0d25337e2ae8836998315743714cad873a33ea651c1b52bce16944da47b38b4a104a252c4a50f6531de28980df8d6a)))) (q (q (ReplayFast.packedGroup 6 0x57407c8a808ed31b040ad8161089a144c3b44ad3aa2a4b7c7318ed11dd64a940e187ab869a03bc1b096c28c671aec9e4859703d618cc1d28f312a890a560ef82950d82062c03387ab1e66062c36081c7062d1eae96f84630f5654dc13492a48f57118c3d5429583163b7c360806703be0a545a48f329313185c2ff89890a8a2b4a799c4e30c2e17fca8589889dbf077c36082951d97144c6d84b49a7924ec40238b49003e0e0c14086fa96934f249d880470b2e1aecaa28ecb2c6e07b481492df0f8a26d432791fb28d90a5607a86c10316019c0ef8b491e664a9414a8f2d1dbd0a5695286bd03260a52799d53701d31af423192cb01d215f496783cf231e4ada5a4c6bd27623cc41e5847f0df613641598b489e634ec4798867b23f63a949e480470b2e3b2cb5092950f893cc62cb846325963b2c1e584f89e5f032c2504f2d8b32599a789c0e725463c22788c8a106422e9a784cfcd1e924134b6890729df703cc008406b8b3a07c4035474f863e20ea0efc18b0e9e3bec0ef84d5aa2a0acc0e191930b7a0b5c2cd8c452c21077e0ef93bc81d34b2c07484d50b760dfc76541df83be17fc7618f089ddb0fa47764f0d8d7a48ca784c5ff1db9255e842817102ea255a4d5c31513553c161bf85ba9d9716ec93385bc9b3f170c2de83af255d1d3e0c58efb2a2a398c77580ef03163bec360806703be367c76581830e9e070c06c8a8124b203e2540ca810bfe22ac18a88f29503239418a889c8e9f1b040c5806703be367c77d81831cc62a0416185c30b7a586c34696c10e9e0d1c0b5816300be01ec29680e7254641cc7e6916f214204ec423474f831616f4b60868f0d1a2f7436080671b3e3b2c06c874e9df7077c778cefb1de13c0695785590b753bee19083232cc13bde191897c9deb207c03085c29de33bc4300861712113bc643485ff10ed3b2e1d492f12ded2a066cf81df03163b2ca8a8e63150203cc775c023255e3ba61d285ba9503398ca8a80e91502463c2dd4ecb83163b2c0798bdd20ae3b7e8c5859b087d3b2e35e80e90b760e941d6963705292f762e183a517b9367e0ef86c10316019c28b8515293e0ea45ca85c30b760f3c02191ad255e03cca258b498d7a560a59ad62d16690a5617b8b4903e103a62cd80e883bf062c35d93c92762165c02381df1d961b040c593c927620a540238633259646bc1408316852b077c360818b27924ec402385970d76019c1d483a50a1a1374aa296372a9e07b411289b5004615bc0589303052a02e40c18e3b2142404c83981210272185c3b041df8d82062c9e493b1008e165c6cf81de9d97527c266d54503da3a120efc1df293e11d4b2541df87664b2c28b8717099a077a6cfd3c92762011c1d296370b2e1aec98196670026367c17b4e05a37202c26fdc6b706ce4dd23b2d0291d961f120c5cdfb03163b5436087650bfe381276ec8f306362ec26fdc60b0be6062c72d8d0496a72d4ca018dfa925b3b746fe84ef12593b7627d84e1127925b6190896c9db7150450d4ed59aae17fc6814ed18cbe40a2765c63d26e5109632884249d8f46e4b3344f392aa13cc4954e759cea14ec70e4ec3862a549a5f4c31517d1396e190890895630c8c5584ac38042006c0e747e782c20bc23e8c7e7202518363e88e5a898711f426144318b4e18da217c4310c1a10c42178ac29d8345f43494eb788fa15a4b2447e7a5460c6c3f34eafa30a14ba753c53b0a822b42752c64f0ce93a4623b86929d1f00dc2504e85a2fa592a738c219090d38ee8ce8ed32545386615d92209b47006c98f4d9389d6140c4374c4581a63112174c43505d210da0c5cd9303160c7c19088750c1621a2513c5450a6e289a2edc68d0bb613622f0c70f1b4513362f080f5099906ceb75849e831706cc0c54db1a866057c95e4bc189ee2f026d4ccfb0c16349a6d3c8f10c1623926d1c3b50ea5367e34684c92cad36661f984a09b2735f46c5c1eb0d7635c25e9cd8b114213bc5e94d8b89c213ec45144ab8956138427789349afb1b04abe860b0e7135ee20192ac986b11dc61a4d718566488269fc9b7244102be05781349a0f15447594cff8642358a652c561106d31de2ad94da988b03340114b5389de138449542f38aa211cc17982f7069e03845a94c3b8642258a558c321156130d6a21881092c335649798d5e8ecb1d944b04b11ae122c424f2c9e50a8a33e2505c47f2bf5280e05780d6940345f463249fd9b1636624d4cd3f13fa280a271ce3b09c635c2480cd7b0a8a282a469c9bb0a8630d2223c475088d22162828752888f1414223481d87f215342a88d928fdf08eca1a433186ae45fc90991c10a920cc408c93e88e534b64224435fa622094415141e183c21fba14cca0113fd09b61368c1b04da0a64652426d8e520d441368c4485374cb41254133a74204cc1af890e826704ccabe8c7705360d7c708429b86be239463b83470535194e2ac82d6885f18046d3429b885e3f841af829b120e234c48088850d3630ec35b8db1121608ec67f863d0ca6570c48487f30a7217cc40e89030d8a136c4d44cff998214e44814c7786be0d24423435f98ee0d7c6d18c7706be14fc1908d0086bf31dc14d842f0a720d7c6838d9f068233fa683c29b085e0d7c63b8539068236a467fcd9b0aba1f2a1afcc770a8a14e4217829b06be367c6be84770aba) (ReplayFast.packedGroup 6 0x9d405385e70052185c3088b6d03862a5655b8309152909d613a80a700521b0430885be96db4ec42f34b5b8a86273250fc5430a82287a053c5e72762029c01486c128f6070c62186172bc9047e9d881bb03864f2402385970d72047c34984810ab12d262a1853b130d029e2f393b1014e070c36095d900ce00a42a18952814f1b042f395d900ce00a42a180a706060c244d34aff8a8614ec52940a7814e26e2578c67723b649242f44ae18a865332569c9af025e14c24bdc54312f5205676c8d5e8df70c2418788f08bcf179c6be86fb06922054184854313e11bee0148c5906921bea13ac02904e926b63608e7284eb1b0413a4989805225a4184830f1b4d25a66138321118920561848da88df7150c4e345e780521b043058e7289ab140c27b892a899314d463a41dfa7ca179a0c5c34106d1047e08f83cb2cd500a60c584c91312135440a81df0992062c4b480290d6e1bea40ac18b0992262426a80292bb220524c4c02903161adc4b484c9135a026c37dc5970df5132626480290d6e062c4c482b303860b5c1a49193008a2a0606b80ad06ce0bd24c4c989102b2a0498b93bc83bf077c40a46ef8dde2d6c29a8b6c94131c0c5044989805213240c586b703d625a455e8988899313246fd8028899326b4264809a921b104c91f47ab8162035a264c18b121a0acc01493030b2e26b44b486b70d8216ec2868abd0f564ec41128013016202d402a831f099129de05a82f4921b26b44868a76957b165c9cf837f2a89243618a87ab921a18443d549ad8052576477847798ef253544d6497f89023c324b4cb2b0051077e163831503be17e43088d04921b1eac30b8ab689ab070c962919309aa126c3994815921a17e45e34809a2fa1272025c47b259100a640a802915a625fa014c04b031600a440481c3068e4b148c98909808a0a94aae48098316012c0148809157a2b74486481595a624240258ad3102a25a255ec31b15792b7635d8acd8b2e07ac566939e957b2af456989098bf218444844ad38052062c35d81eb273e165c4048acd9e0a553a55ecabd159a062c93980290b32202435d81eb273e0dfcaa74abd957a2b36163804b03bd15de2bb94ea958f26bc2954abd8052012c0c5865b2aa1282678292c890131b040c58029052a202430893b512ff18442fc83211a09243660085ff179120260c5802900960a5440485ff102a0c8468448158bfe2432404ccff12d11f4694194ad18ed184ea658e170a0224c20efc6c1101217fc0ef42958b2e07ac38b966725924ec2014c04b0136012c01482950c26062c2cb86bb0df7527c37d4613831611d4282870f013612742cb83a72c9515dea67854927210a56025809b0316165c35d82950b7a06ec15981cb136a0d242bb861103c115de02585770c2e0c7c3d54577852a0d24025898b0a862b8214ac2950c2e184c0258bc906320a56025829514ed13269ec886887ef2b342a2898286c315044c04295862a1eac3088ab68053012c014809a80d7166c2ce8c4480231a1c347868d0022059c03541dfa8d230020e4caf10a762b720c9caf30a762b8204dc09b0d824fcc56386011b5d026e30b86110bfe2bfa014c18b0b2e064caf085bb0052527c14a40298316165c2dd804b00520e941b040298d820fdc28684dd0316064c77a85970b7a072402581c714ee57840ef86bb05b2008cb1b964b016226d405a80b90ade01543e892a320e641347a491630052026c18c881487ef15dc0c9c18b09920acc0c993b10376072c8be93028327132415982c703260b0c360851503be062c2cb86bb2762207c0dd81cb136a4c0c2b78989102e156441c80b501720d240c18e3b20e642848098f4922c60fec1fb46fbaa8a07b414a85ba8993064c0c585970d7625fc37d84c92a89064e0c581db12fe062c2cb86bb03264e7c264c1ed2b61064e4bf86fb2532062c2cb86bb1312011c0c9964b002613241ec4989a792062a4bfd3b103150d861b095868f572a943098d0886c3185c3088ea715c10a562cb83af1d09077e025846a81d3522c788404b831603a4138818b009603a477882952bc20d82074c04b0d82062c03381df01d225fc4c48ad309aa0a54a4f951500461eac33d4989852a54541b0d17d293e0d824bfc0e9054219ea14ac017075e0a546cf40e98316077c360806708c603a426a87698d8218ce6c784d38a8a1cda266c5390a8a37621b0c5972c9503a60ef84630d82062c033804b01d226241b08545157a18046bc436192fe18045044295a93e16ec34686871b3103a6a4f86bb27924ec42cb8047099a11d428280be80971b040c58067052a134c0c581df052a1b04033863315a613545a481c5010603a433d93311c322fcc93990ad00960d843b482f09c332d2414a818b03be03a433d86c100ce18cc9988ad30d7a2fcc70c90ac97e70a540c581df01d219d436080670c66197a074c6c10316019c0ef82950c662b4c5a481c501061354a8a8edf01d23cc493990ad235e012c15d83611e022fcc177961697e71b04178822517e53cce27185ff2a153cc60c581df0d82019c14a863315a62d240e2808322123b7e0c581c509aa1b04998822901d23b7c2dd804b0ed22fce5f98a809dbf1a3c34392af01de0bda074c0f501d12d260c582950b86077c36080670c662b4ca09803b0b7a1354025934f2596463c27c87692d82)) (q (ReplayFast.packedGroup 6 0x11c46b384c90a325584b778c1e8a33574429a95ca88e3029c34e86c51036208440c86f90f72146428f8535168a2534b86847116dd146605387af0612253429a8d2a8247392c359825b0ea214641a48b430246308a5a1d5d10a722c4442049c7938e14e463a45198d66392c12d8751014e04cc19a83490a321ebe34e86c510360c241ca85932b9e14e44f589d308e610f23a8c4770de315743a887c28a330c244fa85391a890e564f885391a810cd62758503117e0c24475425b8266029c3608b430a2a3a9c19a8c830d3a1b1441086f904b614ec22c8d2b22f6538a12dc25b0642353a19ac0a7066a14645de8137072a1144378853b2b951bc6aab96ef18ad114662c853b18fd0e56053869d0d8a206c41087d50fe21be42288d7d0b264d8c50b935f072a2d64a71929d080e1ebc378845922f6333a19ac0a71c0e1bbc34e86c510361f543bf87f11afa0cd4a798e0a866b285c19a8e1e9d4f0d2471d847725b64bbcb8181b3019a4f9c1c0966a9c97392c742c349192d39a61a48bbc9cbb075c2fc4e4b8692392a0ebc2b7188a075cb354e4b9fc21d5c71dcdd113dd2d0e27e850304b522565a183071129369e184830f11e935e61848da69acf562c62e4cdd86a650da667c30f11d125364a683071a892d1666e88d908de359a238c77f278a11c45a28d408a3f029c34e86c510321ee441086f910361fc43bf94e3199e35e4aeb833585624f1411d83350a3e348a667cccd199e23542398d6781c656bc6b34b59a9c638ec5ac8d2a9c7708ec70fc3091951381e703853b2bfd3866187830911d1382e7058e149c2f38cc2a18a629c2724d42a1885c9c0334842a189ea93232c842a1899092c31d0c4b04095a91a0c2404a4ddb8a7215146ed4de5aa7637926e8c3090642210429f88c29b9b12742518dcb88f231126e1c9550a7e214a52ac53f14a924ae495854310a52fde5fb853b17b536be7198cdb1a624f145b44d61864235826cac47923152d967178e3716ca023466b426b82525a9203fc26b00fd2ade07b87bb08f6127a492d175124a2ada4c4c9890a8a36526d4c5411091369e5498d308feb1fd470084fb128136663598cde9ac714e46e14a4b9ac614ec2a18a4a9ac7384c29f8a2c949f358ca858eda943b293c51785411439293e2a185451b95287e50f8d98946331342a289c69027204c518853f1c2d204e29d8543149d196632c88129237214c2a2891a9b3337342a28a308be717cc58d4d879c721832413c56d104d2cce098853096372c6c5994d7f9fbe3de47bf90528993132462c4d7d861228ae6a5853b1a4d266e4cd8a2a9af3316470f8b5f278a349a30bc6990c2d15363468f2f255d05fe0bf854d2899324e6bc8c930be61bea6bcc02912d217cc6494b4d871e0c241fb4a2b969a28aa6b1d50b145917e62fc9504992700a467f9371064230a252fca5f0a8638b2279cc9309e52f3e11993df04612f365e68bd70a822f3a628cc510a82318a6afc2130a82314468f835119953526467830911f52afe55f88b698973524625854118ad320e641853b18b935560f493929a9314f429d8c4696db355429d8d308bf30c242fc853f16d9345e68b8a350a82288a68bc5430a8a37421c7d4890a860e3a684d6191ad5325e64b83210612329e45e85431081325e3608c01061e5b6c63bc54311d130064dc8543183d2ef63b7830915c32b8462b853f137d2d2629f853d1301266e2a1899a96230c3c19089b895272a4c59c4abf91ea220c04688d0952732a40468d2a8c8f329c0468d1a8bf326f429e89c487ef0fdc6238545137d0fde2a1854113790d861fb854306c1159668b854513e10ab65a482ad15b5029e2b28a93014e191c2fc8d491801191e54980a70c8d2a4e30885650bfe029c0148c970612358a507c2b11779191e0148d87187d159601489ad141e0d242b246178d361a7463545658aca283c63b949f0c2e070cb6295152cd6311416b46178bfe185c0538029152515962ff80a70aca3ccc76d8a2c8acb17fc3058617141e029c36085650ede191c55f9193074a0f3c27885170306255c84c87271dd92afe5a48abe8c8f2c4470e4565814e1b047688db10aca51cc323851299ff0c2418788f298ef17fc30580a70052322c1848ed4989314dc29e8e5c95272a4c1848ab2952b118c1d492df087647ec2e147e9872e1fa2507ca95141d30060148c3f0bf231025f9cc5b0a86272254ac5ff014e00a454a947f17212a562ff80a700520c0c18a8c28814f029c507c0291359179e50785451afd111e22383090b7f0c3c47b4447a6fe30b2053c0290c2e184405384470c1652143aa8611014e1b0401485be888f00a454a41c78ac6111a053c0a70052179c02b81c7297104b67c193b31e560fb479b411f9cd2152c72540a78c2e029c01485e72762047c950812d0386218e4318b6baca20c3c543486390ce0c24431412d805252e4a4f93c9075e00a4aec86c100ce4ec45b58af1069a0b04a8a92c922fa00140969617067e01240f2c16b03c92f1e2a2853918912dae9e4949f2762165c35c8b6b2169047e2f380a727920ebca4f93b100521b045e381bb023e31145e4d17d01152f1e014950896db15146254a3f967e35640468cb094332cfc6ac823b1961262651f85371431179e305898884eb271c29f8c7e814f029c13a85e700522db40e18c42814f) (q (ReplayFast.packedGroup 6 0x25ce0539509012a185c36288190f7220843f2881b0faa28fc16e86c10a2625cc4d695cb142e31a4645846f0a82472c6268549286611424b9c617135a25ccb8695ca94a730fc58f8bf1188129266368c6b17e22c8a3b2c3f70fe2150c5f9853b0b2a1d944e24a3f861210f2517c5431b5126fe1a48764887b558416e80a70d8a206cab09509012a10f460f8543069226c221eccff061e165447488eb08de10f44df48d582d2056c2c44857978e4d1219dc33b10ad0b7616e85cf8692542216ec8d50c2e029c36288210fca1b0473989b105ba173c6148c2b1842165448985450a7e0a142238c1d0a7230943248c2308c630c44edc4770f8605640a345cf9362185c0538321117e2324463854512260efc2ca88bb088e173c31e86491ba214e446784631182051c2ae8d8c8e370d1ca8442dd8d8239cc30b80a70d8a20643dc88210fca0c241878cff11ea23ac2ca83bf050a174c31e864905ba0b9447d871b096a11cc2a488ed0dd2058c9f449bf868223424d8c6c116225b6a035d2bf00d64f3a4b9cc8f191632344898c68912b2254a5194251a95075e34881d692d3199c54a45db8d0e176a301c6b5194910be21786028e571a6c39544b18d4212c20fdc69f03f5135634584d49073118c21d4383870620e246fc02b11bd258600f9682925b166c774491d88f257c2382c01f0e0904163248104850b17fc14241fb8c1207ea193c019064d09fe23e827e8c0324b472740a38c02028a489c6a51871235604a9508912b27c442981771491215ea0f89b0902b00f4aad44fb902a13ec27b88e4902b23a42818cfa8e77140c4b944ef89de138427d88d689df23542778ccc8de3448479383dd222d191e48e854510ad16b620a9702812b0d1c04a44d58d221bc2245c04507710cd61cd839912250b9e359873a812b1d546c5809482471a4423d84792bce0b5a04ac341066a048c17380a709aa5764323846320524b7c04a863d050e122c8c085492552325a245c0a70e5a0254362881b0fe220542458c19193e397c594448b814e118c04a88150e5a1b1440d87f10efe1d6c4b08daf112a0e4c245843b2dc201bc201825f2c3216b421e8cf28c8f0da439680a70d82144c2268e7307621b148a391330c8e206c3a187d5137e0e6c62340958d82025226ac6b92c161354231856328e64aa40ad81590f8a5a9499591a908fe136226ac6c11ce6029c1d884d50c8e314434b896926ba206c3ea89bf188e5bbc62749bf814e15041cc936318b9191e053869d0d8a206c3bf89bf06122a4c2a08646937f0da405388151abe51046d744d586d2135427b850300a6244c1cc9116866b0d0419a497389d623aa1e5c475216a1c3c06695fa866b0b9c09186c1079639cc1a4833492c3029c39688152e1e25cc1838d6a866b029caec872d066a1b1440d87f112c226fc81487c50c7a100c4ed918123b215243a1801528e6586429c815927d231e24edc8152c32327a4dfca3113b615144df8c1c93b727044e589bd0732276a4dfc545064222ea4b0c0a70e5a0cd4362881b0fe21dfc4b090290f8a18f42018309137e476451f83572c3232d24dfcd0910292586053872d066a1b1440d877f061215944a686470a8a0e64b8789f48c8f191c59b494f929a132c00a85450c8d25364fd85451a3d0f2e35c8475237e1e7428284cf0796054c2f042e785ce39a24a2c2130642593a173c34105ce048c05386c12bb20da416183491ba2060c4f784770a2a44cc851849f00a603fc3dd904e85cf0d2417384750d723744a8289ef0e921c8c72e8e910b46311416b8d7725ae04bc2ac42e788ea1ae4963849d03660b9a091cd8b024524ee5b28c5e8247048c223492f990a14ec62f48d9929e14cc4ad47af8a26366239dd3e51d81048e6c5812286631aec148c1eb2441096e70a853f145d048e12d812306821b047398e850e7607e43d780a7052229d4396894d014e1b1440c87b910361dfc184921b066234dcb138dbb1a891ebeb268309061e23ea39dc4eb0a06251446b88bf111624ec49f82b106ae08ec32085930505147e744853b1c651346712853b1cf50a469ae881b0fe21a5ca1b864126221d0c26595c30522574c147823b0e75096e12d86c11ce6048c26883410a3e029c46c935d10361f543d7896914ea285cae547af814e23649ae881b0efe24bc3d795d70a6a5834b528119243625361848cb4925f029c9ae881922fe1a5c184896091b32054b2680a70d3a1b1440d87af061235aa3d7c77f0faa285c6bc451f89ee140c6ff84d5125e22f446a893504761a741ab86412869134635c850508ea42d4387849d05cf03342678a9b2bf5096e1a4812304b60d0405386c109e22b8434e86c5103245fc51494c70a2e275c39184d10a920c3c70983572399096e1a0834902461b0473982e704b5146673285330a72294a12dc475014e38ec12d851f10361f5428c85f91fd21c8c72e451fa8ce4d7434e8dd11861096e0538743102a50dc12d45198b1e16842d185b1188a5462173c4750d72029c26d84fd0a063b8c96381b31186223c4ac895512be0e4c06684cf0c824d54173949327ca0f2c54d851b04763a44aa088d88247048c15984b78d6607ac25b41238682048a264c4c90a8614d44e144c998aa14e44df44718d2257c40eb425b94aa39da091ce4b0d6604cc05386c104b60cd4091851319be) (ReplayFast.packedGroup 6 0x2b44229845915a92b46579845515a12c962cb8010834309240d042578b3a1702108cfcf2216432c7a5904f04ae087c1084b23879a438254dcf1f07ae3c824add0a301fe413a48cc9cf0a7e321a161c2c312b6115448c4a3f98862b24621890f18862f12513c9750c0e25922e5c94312a215444bb44a5873e172c54d4185830a1292395cd930e55247e51f8a268587114c22c891e830b0b0c0c24a9b95363c0c2e38f0a8b970e7c08881032046172c80e4b21a7d6253a58fc65d0c6d2c5e41d8b138a8621b24a7d25b0c6d0846534894f10bd081610893a71dfa081485d4211a1a208448544b0f808a1eaa36fc6df0d7d2afe02283b69537172479f4a95952a080c1048f18952b3c1c10d90d095270f4c1c8439f873e30ca543ca610a8638c253ac3d321c129b600f801b01ad207670888468c4b3e6c7dd86251f851f3e10d82150412429a1fcc81d07f21f3c6d243bb87764cfa51fcdb3147d295678782551df104b66c088fe812704b40494a53821a040c7ec4a4d8bf6181c73a4a49a77e4eea395c87d09da2baa27fc87d15d62a5c27f80e3208d13fe57583bf160111864a189770e5619042304185830a13fc2728942830b25742768e4682f306140bc4a4199d62de2507c16711af05a4373488b927a222c45f88d70b2a18fc5074a3fa8aa36f251bc9431c8e05cc51d47a58a861e920bcce451d1a15440bc41859c7a06140bc4a3592ce32540718e4c92b3389c0be8e32927f0e6c23791ec921724fc48584e512b1112e022844b003e035a513cdad1b71138627084f709b615045e087d11ae5288e493850303c1286e95796a894230ebc06792d68a9b0ea42a649e5935206a44f284cd1426284496185391445284e6e98539142527ae20d96e0837306e49e749e7989237642998de293cb14dc2a28a47146e4b0c52044cd899a286a4a6c94d13ca279c2a289eb258627ca508cddf1aea4b0c6ec49e79a3e344467c92c31a3106e61d494c92ab600fc53d81b900f5276644f8537114927565138d631421267651a85391c1d11262248884933326642a28537133926664cc8539169d26b64d685450a6e27624d6ccc30a7227520d4c69b035214e429b8a12930b26b4689853913cd260e4c28535130528c635b8cc093d327a429c8d2293f727ec2a18d308f2f1f543f88e1b26c5151e5688545130d101e2a38797080d28b64c3853915d9289634c869b1a69285e22e905b081604a401149ff86d619b24f6c6f922f5274e590853b164927164e2853918e527365f782d684b7096c29d85431499115e22b917a8f9b08ec27b87cc8da7150c36949bf873232b24d6c5450a6e27b24c8c9911a1e14f469249918a76150468a4937a57a053c41c491585720adc2e083a5075a008a374c1630dd10a663608a2509d60a62460ca25145a0efc4ff48bd962614ec58b48b7973a14ec5cf471b8a86274a2e7c92d23162f7216ec4772d0102860508a751b4e028605082dd0e36173c45e84f71171173e16e871b0142136c45b8915013a22ec2e788418a8a210245bc2dd0e3622dc36088c5122a173c42095090dfa02544638dd1110a3f841c988cf25d214e420192831181245616e871b29da028238dc0a10a060b741908c1a85bb0c2416e84fb01410b7618485cf0e360c3c422950905ba070c035854511cd240e48184eb122a14dc49b490391fa14dc481471b86121c6a48bc9910a8a14e448b4991909e14dc424471b861e1c6c05388f1132226b44428fe1072623ec9b187d30606484c44d8341157d26461878991014126b618780a10e7623924c8c8ef09fa2392375c3a52d11028605086eb1322594445b497b92f62a2a4c8c0a12ca21bac0508323150d1bae05086ea929f038c53649319262150c42c479d92fa1ca62a18aa88187511c06188e88dd71b0437e82dc8d3b033c06592ae85bb0c34b5640a1814229d405082dd014e173c4a78a170dd61ca4a848095038626fc34e8821135a1be43ce8990937f28c40358c008f3b2fccae58bf116b51ca605086eb142e253c2e782dd014e542404a879d0d3a206c41087d50df21ca45f9899117e24e0c4e6479d85ba02842e7879d129d1bae16e85cf129e285c4df89c7014254240e185bd0d1a1a1c1fb85050dd6133a518c9b90a8a30724e3d5151cc61f1449680230b5e106a4dfc0a1129e173c16e80a72a1202543ce869d10361f5439483f70992118c3a5479d937214e4600879d18451ca6442839326c628c439489c6935b1414442809d0892215a4a7c0a10b9e3744612853f13711a769b58321118d02860508da68b7f381406b40a18142173c64b40a186120b744df80a12a12070c38d806b014e1a74362881b0efe02542e785bf135a2534a1b8341129d285e00382dc937f0c240509509068e070c2de858f0b9e1a740538a170ede0e3c362929f137d285e04a81c30b7a166c343868d05ba01aca828505079e133a4d6cfe101be27ba4b9cb6917e238b2469cb391a5a34a414b8ca88ecb11645da443d91060c6c58740a18b9e02842448c9682df05bca3940a19c325424184869d05ba029c18786fb069226c421e80a1110910f629f88ee85bb0b7453a8da705bb0b7405386c1087a144c51f9509012a185c36288210fca1be44b9871b0eca292452984470642244c4634765814e185c362881b2326586c8a9834911a61d9462983bf18b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d2427c1831ade1d0c029860b12b50ece1a091bb05a20da41a483f713d20ecc23fc0a100e50ece35c859f0d2611fc23e80af0a2e060c27883290f5619fc01e8c55109d0b0e16183b3140b534c16b485182c20db40b28a0688bf0f4c1f743b387660b0c8dd845f0cae0d041b4834903061eec4288a05123e289c40e4a05858628143674b378ade31ac9518cac940b0d2459b885107660b0c8dd846506820da41e98c7a90a30d041a4842088bf0d1c16191bb0682117c3bdc2d709971a3c15b8b9c88bf0d24a63834106920d1c16187ad23760ecc2108369140a119422f802123ce0f4463d445f819a034c92d8b9c87670d243bd82c38692314c1d982d70d220d24161808b298d108600a95052a0614fc22f42c386820d241a3846507660b5c34882b705721a3c3458ba11ce6132ca63836909424d3cb4c81830076108462482c31ffe421c7d78141828204fc42d4141828226c2265d4c709425a640c18053007603e4210c16102d24c921d9c3490766314a1fbc2d11fd2034c06693e487670ecc9528349298e0d041a480d3030614543dd8c5700be21421d9c46506820da41fb84cb08422b546878599001a01141d98381091d343e73983b118f52b5697683cf0716123a210c4cb07ee0d041a480d3019a4a940c1846506d239cc01296bf225a42348bb82c3101604544a78b1108423252265c2d106922b54a6343f785a20d1c1a4834104da132c6b78d0f163617fc1fb80d32d7e020c8bb82a50099343e56a83f69a1303ec8174c859242150449947fb84523212172d01f05ca41ea3fcc7fb0ff133fe81c81031e5106362ad818c861f0c841878c1c99f743b485f82551f55333e15281f7045904ae0958483082214c25cfd13922460fa479443e3a24644bc1f18f28948317d43038a411d41147e63f853b0fee39fc5cf851e98ff333c71494568b93387471286451c41171e2e485c721ad31ee63f8c7b221e0fb488d4c7fa24231fc8964cf383860032675c5a512cf09344b34cab8b4a59b22f9c5f30e8635bc2db91872cb9303e7938111211909e6ab880888403080413c8357181e32aa667ce37287a38ca5b2c309099105fe0bf8b64999b3d141fd8f4d1e7517a62f480490461330e2ff860b1c390e462088390996b3c9c89683e3224132b6792911f07c644aa5d5c0250af6195c8a44b7b804a2eaa4b9ccad196a388a4acc60b0bea32b47d58def16f601c452e493b92b24cfc3e987d524261fac401893b11a645944b9495992b238ba4f4c0150a86084a3d2c7a51c1a14e451946d38da627a2109c2132c9e0d4c1aa8c0c81db195c48f80ed219243d412a8fb6998337d40388a66996b0e5c1cd8dec995b0e641cd8dce994b24745bc8c79a8165ac20bec17d12ea25acb6b896482fb31e4223817b061233fc0be88fa993f2c442a195cd1a5d325e4b888e112ea224c97d897696b7014c1b481830ade4a8c5ad908b21e208ec370411f8ade047a444c8890a76223a645cc8b1927216c29f895c9917324c6454c9582e605c46a94c8f99420c1c6b64945802a35bc2a18944991b3dec5884c8b81e23522642d0f3220e094c7da45f38e8617cc6b74027a0ca422c7929035004e3eca63fc3d7222d31ee1f083db2225289e84780ff2071258e4b18a2698f3232c46388c502fa233a63ac2a5179d1846308844698e7445479183f522650fde1c78d5f06aa0fda4b1c6110c16258a1aec35d14432f1c5104c6d81420da4b108d6f020f041c81981031e4531ae6348107820e045c76b4c69a2523c8c1f1911c98bf0284b10472d86d21cb46b7962118bb1fec0c38a531dad1cb6396808913113166183885698af31ecb814c559e4604448444c538142379a628c053188e0e7a627d1d31bcd2f1e29c8ddc823f2f1c08f8c4e840f1ab4a94417580a6028473989711126216c4ba897712ba23e4513864102ea081a627d03501fe422a626c369030609b440e8c499892044407f8ed69893407c0818ee68ec3060c3b04bc18a1e4ea428b42b5856a59ac1268bc0988f2c6c2fa87428ec34b8c3b0908a909f4cecb6d46fba87e167cb6f864f215d05ee4b286fb118904eeb4c966c804f009c09d884f02f521461b481850a2a039c0298c329093014c1b48183026a3dec428853d10912c4658889cf060e27e2620c95711e530fe79183dd223930e6122943f03ee49b41154c338ade4a8c8984c19854a57025f9c2a504652fbe8c4822a978f40dc07f908c909f14cc4274bc588225c0a5e0c68f12ce59aa5cfc6451cf905e62bd866c823f047c0bc4b9d848a2c7a5bcc4112d612dbe4cd8a1f149e05f468b4927924e150c29a884e92cf103431d446188c225d2306cb1d2ba6096a2a5d5d325f2259a08fc60d02fe17c471c811e82ff05fc736854b1ca118365b285f10c192d960bf8e82898b14e4737425d9b8e0974262854b1cb109068719101209e41d4120913296b7223c299888c8407438c101910a96b341041eb90468bc3141444288170bc12d3e5ba860716f92d1629c8e669687024c59b83c684133ac41048d7e966f126cb344a5594aa3af254dcaef0a7226321f2d0e1277e0f9452443ef966e2a6c1ee83ef22352cde8898f1d07c6443a594c59f16512bce75c8eb107ba3df40008af302763f8a594d0e91416008a579cfef07ba3fc256ac59f1fd121b627b886c95a310d4976809288a7) (ReplayFast.packedGroup 6 0x106c92e83ea88371ae42ad96a502c21fe426c85dd192d0e268d4841b003e282c1f542f998f652b48d4925d0876156c17c8588847f002c92c83410692009c8dd817500160b540da81c30382048c24f8a7b216a02846b783690712113c2198583047e0ad4308c16119190e260ba800b05aa06d40e082cf02461844b588349004e46ec0ba834700160b540da81c303820b3c091861114f642d41c487b126990e2616a8123093e136c0e081b514f60e4c0e181a306920d04af380f707122474396461194f60e04b4c940b03de17cc0978d768be705840b493e88b8b1c8c3d2421d843a171492e8513089a31a22e2c21d0e9607ba005c34106920d1c8dd81750016147c16b86910d160a6c0508d6f06d2196c64f8c968aeb0fbc8d4874b24b90fde05080a88107477421d400ba76205d401391bb0016020c3938341014235bc1b483f7216a0b5c34882b92d6203dc3fc84712c410fde1a080a11ade0d1c1b4834907ee034c3dd9703093631b403d8107086e113c11f4083843a020c1aec2d708e2502a041c49b1159002e9d88175004e46ec00589cd01a6017c4428341014235bc1a383690692034c3dd97030106113c15a823e8107028421a808306ba5882005c027110a4ec48dd834102ea02846b7836924ba002c230851982461282230c0d300bd002e44283ef089e08fc15a816101ee05a405a801f00150ad60838583189108fe4b8896308c105d61a091bb04c605d411f82cf036a0704594834706920ad42ba840f0f4a133e5b286d287d7144c22683eb24b230fa15ac9e9076239cc1b4830f07d508fe13181750682009c8dd859f068e0d2428f82d70d221a2c15b8ba10be60ad4207872f13d2133c11f8519231239cc1b48bf321da445c37a93991f1e18445a7423f847e00ec152822a847f27a431185c506d207e45f990d50dea091411f44cf9ce627a42cf836907262fcc37a843b0fee462431b930b0f16133c226913307b644723c5c5830f151fde152822c8f173dec4d88a57073628ca2f9c341068e147c16b826302ea46ec1a481f9076239cc3118369061e27a42f99189222e02043088cfb169d17ce15b85c521aa0914040823e8a3f0d1c262d20917e508fe67d823f21d90fae289844d22290c3e4b9899b066a0e64187426383864a920bac0270b3e46ec1a08369068e0d247398175216a048c24f84a109b60e4c28f81a3036a0b3c349869504c615d4944925d07d64d34207842d264218dc00285f312c62c442628611168913163058607098917ce31185c503f232d43fd878a8aeb167cb46451f82ea048c25083410b3e0d1c16b868b056e0ae45d096990a3300ec5f9417585aa034c1a0834705a205d40f496be85cb32446ae830712c905f61529209045505d62cf917d023e091431b411f800a5afa013c34106d20d1c1a4802703460b540da81c303820b3c08f817d02ea46ec32b82e513d22c7428c8a290a3e1c8c1db91188a3327a4570881313fa292c3538a4d073624ea172c24b06d2247453d917d23a616a41e88393093e1a4c2008695030615d428c8dc304ea225417245758cae247c40e90070216423a28cc1830a321f4c8bf85f30dc2202c97986d90dae15d43fb45f3a0fa290484645198b6e4c4cada86071d410b9683e8307143105d60be80a1069201cc1a38027038605f41a081b503820b541a4917d093e139428a80a11ade0da43a4818302ea1fe448c82251622325417244e5814254b21d9cce704762dd20bec11f004e0b3c0e081c3068e0d241a0817d0766499422fc3b70d0e259a1d9c07b26b228a20bec341068e009c0da811f07662b540e081c305aa068c1a4917d14f6127c1c9840102fa1b243438b9c82fb0da4012817d200910862078ad282fb060c0be810b2119100626d801504da1d0c58d8c470be656d48e987db0402060c02987a9077e10047ea816100f63ae21d9c2cf038206d41a08347069246ec594859f2cda103c514856f24ba0d040e18e73059e07040da82d503460da41a48a7b22fa0e4c216849f0d26136c34a82630766097428c80891b0d0ece895911f07c244da131c743011235ba08fc349298e0d041a48347004e070c13182d5036a0704a6b83b3084229ec1da934d22fa329432b80a106d22dec8e9818301ee047c42443b381420d248dd8de684c7009c0e18349038206d416a8263058629eca6342c3876a4d34b4c85a5091d098e0e181c1036a0b541a083490b3e531c53d934d2d32098c31d40278586009c16b868f122a0ecc01382d7058611c422f86570d160d040508369069227a43648b7a88bf02841a491bb00e50ece1a483470586009c16b847106821a2c348868f144e2e82013c3b3004e0d1c1a48c32804f281c1d982c306820da41a3834903f201ac06980cd03061eec427865700be3154624881d08be586c24d80272e0608741f18c69121639fc272888b1281009e0c18c49015e15bc59b92a30866009a22fc36908d6117a62ac26d0f76060c628484f909e5afa503c3b3068e0d245038c33a4120ca460c4a27881e28a2427d177109d281e1d982c306820da403591d301a60334b5f9177109e028432b8d6f16f5213e92d8b1e87670b0c1a0834923764ec41d9884f08fe137428689e906d2060c3dd84ad211240cc07f8c32909f0d047398369068e0d240c18515030a1eec4279089206603fc6199703081e)) (q (ReplayFast.packedGroup 6 0xd241a3802b000a0d04a2c81c12512314c92d966c82831844076402b8016464c007800506920d0401586c90d5e1a2434584a105ae56741e989e924b20504231843b23f64b7a0a0c3690282138c103c2071e3a0fa4887420787ea0f6c78f4141a22e40143788f27005b043447f8c05120d00ae1a08349068e002c002800f005a00ac739814108c610ec37a8ad0828339cc0f48369049a1bd4103895905f23fec0a0817b02b6342217cc973198617fc3f442079ce607a41b48207222d093673981e906d2093423196e125da0fba126ce7303d20da41038ffb1e3a020408681411f565b6c09e815920c1081e1878e7282833eac7fd9083021605020f4cc4704261d0c1cd8174805739cc1b48183178200ac2789001222a422408588952db60e6c29f8928805b1464007c02d008a0b54002834902fa0f8c24d86cf069200b400282d5008a05f41f1800b000a0b54016804502fa003c168849b03d236c48f341e9819a01140e386bf102e008a0bed51521c9003e016834907c600b4022805f005a126c73982d5000a0d24a2c82332d7a00848f3917703360f3c1e3800f085a18dcb8184e482eb2c6c6b780530e864164ab885032a3900b61a4802d06520b54002920928b100b616a800501a600b40ba88851ce61afcb5f805f28b200848e883d1092e0f92016c17d0142002c16a83490306034c06685c305a200141a083692d7e017c1199459004200b48e980f707a231340498c510ce631243788b9f03d21b844058649188107a684183f51dcd00b60cd8369009e39cc6b78c730a2a00b425f8c490de225ac2fa896482fb0d24069834705aa01ec066800506825afc02f9177046651644a78273001e0084976843b0126104c2f98c4c823f25c44b5950112ed013e26d8753030900168dd800b06820da41a383490df602846b7800508fe013c0968727023d04b60e181c107620edc1c087c4823f1bec8dd93b11ce60ec410e87c4809f0d041a48347001646ec37d800508fe02846b783691ce6047c02786f510720fda027d193068e0d0437d91bb009e04b423182f9086904b64b9812d1909013e8c9834706821bec8dd834905ae013c0be808108c615d421a417d907225cc0be812d9e3a04347fd411f868e46ec1a491dd021f20e40544005a3760d041a3800b0df602846b78369021e047c0968727216a0d1c1a086fb23760d240f481c3059e2bc4739800525b636c455b810718bd001631e90b50142125492480050bd2235462e817b12e223344498c0b11c107a685a86fb06ba0b5c3e28691057203dcb5887f918bd047e08791bb06820d1c00586fb014235bc1b48519068246ec8c98e73110a0d1c37d80a106920b4416a80d30f765afc02f807b231220e40be8107056a125c08f867482fb224c4b28921073233ea087c10f025a0d241a0834700161bec8dd8123093e081c28a817d036a0b3c2ac80a10b5e54b20bed1bb021e04b41a48341068e002c37d82d708e2314a096c34700160d0437d91bb05a20b5402280cd09365af402f81e900465a6467b83a32e061eec636410f8a3246ec16882d5019a034cb5f81e9004e33dc28a40ffa512496c24740ed81da042c07f8fd681db3fb407d901e80572514029402781a62022005c34106d20d24013800b005609b40be841b0f5a0e2432b891f01da401c12686cb226a1a24087849f025909369a3850b086604b2076d3472c36195c48f9123068e0d241a082d5008a0f7489a83eb157e01ec12680ec87d7033490480f708624e9481c43dd8a16112a1c4c7ad068e0d041c483eb0d961a24345849f07b90fae1c487ad068e0d0428583eb07bb0b5c0e083e687130b541ee417d868200ac0138349083605f416a81b5038229ec9a38388886710c407d926320710e2692c812d04da0da43fc816101ee05a405a852d03c105f6015841b068209b4005802706d20d240be86cf0cae247c9a3850b025a10c49319209071110c67948cff021a1eec803441b805639ca1f3d26508be0ec2015c02b00160d1c11cd25918e900ae0158a05004e00ac11c87ad06925c5c1f1ca6d157d0f763d6834706820f8c1ee83b087c70d1c1a0850b24121b2c3438b1f054a2fba11cc02b047228121c4d03901f6401a11cd2090016009c015834902ea0ca4a2c417d80160d041a3877b00160d041a392090cba05f42d38c1882fb18dc8c4817c82eb142c975402b8016009c1a0836902ea0e2405086571ade2dec01581b185ae06be34785bc8057195c5bd857b21920d1c1a48341058e07e420d92090cae2dec2d5857b1e5200ac1f1918f22460f9c54391350b06423c46f86ff0e8209240d781b1047243d21f1d18f07c5106e0668d9e87134a941c4800b068e0d041d883eb05ae0f766758abe8713002c1f582d701a64824b5f94590cba45dc218417580160d041b481750142195c2bd8d6f22322dec2e0868f0b360b5c1c483cf22450e261ee92091e5105d60ba800b06920d04679802507d60b5c56a838887d70d1c1a084ca87130da44f492090de105d6005834106d2273406980cd02ea028432b8d6f16f608fe95785c082eb273406680d3109e002e8dd8e7302ea02848dd83490016070c0e0823f07ee0e242e283b687130d241a391bb02ea002c11f83f7038201b4005925906820da40138175237602846b7800b047e0d1cb4b82cf038206d416a8389135e) (ReplayFast.packedGroup 6 0x245a2bac6b71d225c0c25d81e7297513a608e906e89cb0fd401484e909ca068c0e081b500660d2435b82b309b245f406686930b1e00242188559872a152e19089490a72214a218c4310b6513a627281c107ea1adc01982b30d821d5c6fd81ef019a1992218c7d9104210c436244e587ea00cc15992c501a6033426cc6b724b61a4c91081e722f900ce1a48032899f356c6588b3f1aae0a5c6ac44bfac861914acc8b2e88bf3a5474e8ce916ee0a5c74c444b8d8a574c40d87d525f235842a541ad9c1214d40d644318d321a6c5128321127900ce1fa82b3066200ca192c2b3095a103c16b81b52cda1a3434392c12572058421896c080670d041bb832500661a6434b8a5e80670fd419280290d8a20648bf84cf006610a635e855b18e25a92019c32507ea00a4362881b0fe210a40198a5f086611fc2a189f2886712fc40c917f10421be422585430aea1392019c42907ea00a419286c50866208437c881b0fe21f5416c81f9058e41641c98033071e11fc2a189f7065627d2019c6c50866206c3ea9059072600cc22f84bf864224c222fc81922fe208437c832b0896385c2a1964309c910a61fa80290d8a10cc40d87d5056610a452784ad081e0b5c0d181b50b66163cb36443392560c8425f4429864a0fd401486c510361f5416c81f9058e4be40d192c5095a0e3c019ca1f064200ca192c3f505661adc148832506ef1b4c1908926864b1d5c192869b0d3228e42a18dfc864b0fd401486c5103620843ea87e50df20c946fd825b1496531c58e970f0726204c195c32b17690c961928b1d197e266a192c6b705660c945188cbf0c7a488452781d506b316442e843259496531c97c84ad1bd50a162898e6083bb1a64ae940338e021b1440c917f10421be401984bf03ba150c2e4959916bd077652c857513b900ce38086c5103245fc41086f90fca206c3ea81dd0a8615141ac843308be0c947008d290eee10a42c8864520b21e640199397050a0dda22fd64306a63acc2258559149d10ce3ea8a5f13f6345c5b49059089645ec1c9844f23690d66219845f19b6136466a41dd8e021b1440c917f10421be43f2881b09ca13a42ba83251c0227ccb89877508521644322835923e607742e8457599ba590c1a98eb3149e296c2acc14123b113a63f887d514be27ec68b89a320b245ec14b8393089e46d453144e58866117c4f189df09b31914acc44cf9026292c4eb876f2c862bfc3c344cb8b3e17ba09cc99d0a8604e225fc9f10a86349a23fc8d31a55112e63f959908962cb222fc71b1951112e5b0964316d110ce4c98543165910c6a9e8d3287eb0d2400280a107ea10c44d883eb0a7210ccae78c2288670c24ae843eb997e0faa218c3f5099e00140508cbf1699106e6378d8319bd0fd61a483f4880346244a343f587ea2ef21fbc78904f245e21fac3491c76028423b837b069217e2045c47716f20014359859f1d220adc622808a87df0914010841287d7157423b852d028f0564234814687bb19443d943d18a76338a1c4cce50a76335a1b6ccaf0a7632a21aec171133d0c3e447853f10790be60bb817114a109e611a811907f9093674b8ded1d263a7cb518e66843b11d46328c45258d081e97692ad079e4c541e941efa4b63a420f4c8f9192a27e20cac835264d05ee715854314b905d68d895988283152431e8bb2827f248c2a08934827314d4523412d89360f8a08fc513079a0f92064c1ef0f61029624f92c70d1257f203ac46308761c843d8403b934214e45b8402b840e1bc200ad2ed079e003e0108caa801705d476681111fd90016015800f000a002c1a38349002a00ecace8727025a0be201dc0150016003c0d8824d00560d1c1a4807508c6029437a803b01910296005800f0362093403a846306820d1c00280151ce607a40158369014a192c21b8381076e00640e08c390439029695e94730ac6144a03ac341068e001400a800f036239cc0f4824d00560da41a48183178213c423f90012112042cb6d813f02723ec4831804109d20f9a00ac00b001e06c4126802b000a0d041b483470692247408f86c90d5e5c5c39383cf03062f3c17c91fb04464c8c0da95e7002a050403a8c4d108e05847bd407586d2107424497170306029403a86870d161abcaa6891d02f635dc0b283ab06d20654216863b255a2d6c951870d1169065666692a3084254da03ad0051f6a01d4846417b82c205a42f98f7b2546215442985f5226d05060c180ed181e05840b485f31ef61d840a090030216422a0a0c17f0bea361c52c4015802a09b458d8c51040205843ff411f8056002c00781b1049a0eac48e8005068e0d2408f90b508c61afc091966b0d260b5c0ca85a90cea18bc3e2411f8682003c0d88e73005609341d5891d072600141b483470692060c39383cf179e0be409181a323f6127c20084db028205ec08f85f50c1625aa0bac10d02163b9a08fc17502f6322c2a482790a564ae420180a1023d09e613c952c8363070c0d842f985ae0adca2c424d80560014393824d076256340e19458849b00140158727068e0d249a7800f06820da417c91e7269a048ca2c824503820b3c94485592d620db4139824d0d5e5c5c07b8183189a03e46288b5b1ef6210a126c02b000a0be439391e728b24d341678559001e093485a86be85f3070cb62817c849b00ac39391e7269a))) (q (q (ReplayFast.packedGroup 6 0x4e426d84f1089605ac26392cc82735c1c369813906a604e450e94490359138e9b394bb04fd0a66004802d07160d2401486c1298e0a6422684f908065ac42af8eae853316946fb84e309ee14e414c45a58e0228744f2944f0d8913e650e899b149e53ec68b43e7935e1092016c349005a1d5c1bb402d87160acc9628349001200b2041c3e5026500b635b86c1065216fc5368513002e16a4349848719be531a004c341005a020c0e081b507160f9c1a482d5002a0acc51e8eb7001215ca1dcc3b904464b7c0e082b3036a28f43468015178252dc0b493ae87cf00b404181c1036a00cc1c582b30d820f9c8be8573019a127c1eac51525be088c07783d487cf00b4041838b002a1b0401981c105660f9c2898db1069227f492c83e487ab0f643c680ba805b0d0404181b5038213e41c5808307aa0ee41a0802c877307040da82b30d7a28f417b85a501e6579a016c08305aa020c0da81c107720f541c580290d82585c114844d0a2629d480a8f4b005a451a1eac34101060f540e081b509f30b5453d83b5269a16ca1eac3410106088c1c581c1036a00cc15983d5147a1a3433d801509f2119a1eac083036a07041dc82250d820d241ea851307ca138a308c3b5269a5a646554391935e0e421eac3d5245e32aa1dcd195077216ce9448caa8b1f088c33b410185660d241a092c50652091408085b306521af42c7862f147a2c3c01e843a820318dc33a8463002a2f0407a93ae810704041c58341258a020c06980cd0b9215ca1c3c56f1e25020e080838b05660d241a092c50066020c34383870c5e16cc2c7c437086a00f49324387895a163c33a40838652091431b85b307c6020a080c38b258a0acc080838701a6033492d9368870f0e2c08086bd05660d241a092c5065229b41228d71070e1844309868d0652091469e816b182a5922309c4130c711846b4593a32cd90e1e23e8425259a0584b5294c682030e2c1a092c50202034c06683870be6482411745f3a312253c2d9d2090ac50e1e1c592c50202034c2e4838687eb10942f982f0870f0e2c9628101019a034c92d803306920d04011966d178a0e1c1fa96be89171c0436086c5103245fcb828de9130a0d4c67743f58b662d0c4d4410187160d241a092c5065229b4122848b07ea00dc08085630c6e18e4209860b8d1a1094b60860382c205a429641018d820f54289810109c50fd61c592c506820d24194824514da5be401486c101ae02b41fa86030826144cb3686392d8201240ae816b009a161c5a3895b1111180e3608513115a531a253c4252d810fd61c592c50692035c05983412dca15240568329048a0fd401486c1084a5b0431b863d089a129a2d9c29d0cf5163e2318a288ae7496c4b380228ac70124119454b809a2662253d1811a2d10960b1816b0a591046011841104e50fd6019842507170d0401980a107ea0e2c00243f58066001405086510682395c16b834907ea034c066894f23125afa1fac0a10ca2209c19480a10d820e541fa851307c624dc51443f587ba1a1c72a43958ad639021c5c65126425b4c3438d9d041904fe4d48503120500ce09f858f036a07048be803309b60b5424f430f83823b0435b85a9070a0e2c1879220832f03340698023102e009a0bacbc5188904fe1fa82b306620d041a48197072a0fd4014803302ea0acc25381a3036a04fc1bb84f38e4616a49b3413f89b604fc3e8854a894f0fd40148033072a05d40cb84db05664b141948a6d0b524d9c51485630897161c07a96fa82eb0d040ba439586820fd435b81970066136c15986c10896006400b801b069216a43498395090e180c514444b86920fd435b81970066136c15986c1072a16fc16b81a31452180c36084ef1b2e2d4ca4685550c161fd20cbc341069216cc1fa80290066112c0ba82b30c2206d40e08a3d0d1a136c05f8a28827f184cabf8573032e13cc14784a7064204fa308c3f5005200cc225817509b64b141a483290b6628a45ce868d017d17460598f0c8b670fd41a480290066112c0ba84db064a1cfca6341758d8212ac277948d0aaa1fd430096430c8a05d22a5d7070da604e41a98b6e897f06d44d78b792bcd112e01983f50d820d241ca8dfb14510e5635b84db19be1d5c26e430f89b6089452481328587496c01193772cd900ce1fa82b306620d0418783f500660d24014858f034606d40e082c3097e152c64d83950d2e112a2a5c03307ea163c0da830f03820b0c25f802903460d242a5844b0d321a5c4b644cf8d2612841c285a8897f0b540d18349005229ec1c980ff08be1c04362881b104220643ea86f922fe16dc65984bf0729117e00496668587163c0da81a307ea00cc187802905660b0c2fc86950d8a206c41088190fe21be48bf844b08be133c25fcdd7097e30ea161c03308ee163c0e081b5061e0fd41598b79188a0b0c20792c1257259b40b086872b050b0e1618a7a8b1f0fd426292c48ab3171401144e5a58a034c5e285d086bb05dc1ae430f86820fd435b8033069200a415984e50b66068c0da81c10bf245f4349858f0ab210c47f094092e0a27bc190830f11b2182e11d95da8bff048c53d86932372194a2fcc4771d2217bea5d96b08b6713941fa82b300660d242ba85b30bd34b1406986b706920acc2eec5c50ba331142e4c1e72d7d17161d1937700d916ce4c285af8642) (ReplayFast.packedGroup 6 0x535c0e081b514f6544c2bd8657004a26a4b0d916120323f4c8ad8e53077e051452e42998532379a09dc227000a002409d92f5015104ee11385af05aa089c00283470bce00542d780d3019a496c2e4813b2d7e17cc4d4867b053a024a300cc131d3d179e11385af0bc3034c066925b068e17840da8b9c8bc300141a396bf0b6b079c5ce45af800a0d1c13192c5036a070430885188aeb0acc96284cf836a133a1dac1c30b36167462292c4844f0ed4a6383b5044e002462743b58012089c9a38fe10151051e2ae8cbd028e14b434483b4883f0ac46c443dd801202a21d9c3b31d2d0e461c88022844f089c20f83dd05661adc6fd855926920f746fd85748ab316b49bb970287bb4e840048de70ab2107c11383dd18de144c2d680d3004207dc16a96be8ab34e842ac43b58aba0ed22acc0091bce107c11383dd18de156428942f58d6e235c17a441f883e4e842bac0091bcd107e9d08dfb0012261462c962087df0b5c4e682b7083d089e2ba822700120d1c72b83ef09aa16d49a485ae8b6b00243d68de68b0b24341c0923e87df0fbc2bac22705660adc16782d1139a107e0fb96bc87d72e8438589cc844f4e8411343b58afe107a113c227072a00241da85af038633ccb3482d6876b089c00483b5019a034c0f786ab072a0fac6f343b584c6089c23b8b7905ae4b5c0e083b489b328dc0f483bf12ad089e11383ef80121612113c575019a034c26c857501a6033411391990d56125c67042278aea0b542ba80cd01a6496c1a382270ca25b4c1f78634844f00242ba83470076098cb7c80cd01a6496c2da94592d7e00941139177009916d6010848b22ee5afa2c2d3a129fd15d61a382d7274216140e18575027e283c1614585801253fa161c2d7038206d41a3812301760b0a2bac5750b0916ce2da93130b223a8a2d7c513004a04cc1d8844d12e6451a1eec1590c1d000e00183dd07de1a1cb69457f8afe1e8a2d2ca5d0be2295a2c7c307139d15662ae855885cb0b942f88d6519320c1c4b545858d121a1c250870b0c7515d634484a123ce09122b2cdd50a6e38fa2acd40b2559155628b84f11da509de11d827689f3144c65e44ef82d2056c20f44e182b2059420f44c7991e25d2245c4130c7504fe0b181650dcd0256374852c80130d1c00440338ad659fa004c0090066098c04a40338012464c004848b074a070c09f92c5008a131c035803306920b6436081f91406035c05980ad09c216f439383cf1da25b0403d84f11782060c2129525070d138600481c3027e242496244c78012131c8c944cda3ba556a263c13f0012122c0e192c5008a0acc35b806b06922a02245c0090916464a255ca1513a9122e00481c3027e4b141a496690012070c09f844ba58a0114066838ba55e16f214cc4691159096e3468f0d0cb2145a09fc0a10067098c004c03300120254aec8005005b1aec0f5845a80130d04004838b005a04fc12d8299019a034c1a486bd05660bdc010815285ef1af4159802303ce0ba607a82f6853324740d4425b80660e2c004802d027e0ba41a4846305660a6412d812d14da0ca427989ea85d30d2409f802d00120e2c5e082998d7a0acc14c92c5035207049c2881700d90a66536832907c613cc2e8955b007a035a12dc6bd056606a49c282e883534b1476395e6827f00b40d4813e83bb01ec41c41a9871600cc23180091bf654da09fc02d071604fc00486c10a2a0acc56281a903ce488434381b5034106a60698a011889054e06980cd0ab104fe019802d00120e2c360813f09b613742318153053104fe019802d0d82144c6d8813e82a70d247308152827f0d241c58029001204fc38086c510361f5436085130c1a096c58e89fd03464d8c9628393241229d209fc38b00120acc1a4813309760754014813f10421f9440d87d504b62c7452593650e3e23041df853f1bf101d603d8074827f1b149b5869b1c8614ec6fe402d80120e2c15986c1005a06a409f86bd08ea0c3c0ee84db093e136c0cb91e7009d0c3e35e85e083bb11d435e834900520acca818de11bca541434b95d303464b1406688510d261bdc2d7413f83ba00b426d834918ae04fa0eec38b001200b40d4870103ba00a436288210fca206c3ea83490896100cb81898913ca0c3a225c7010d8a20843f2881b0fe21f54225891b06421592225c701061e164c4a6862d0c4e112ca678e5b2c4a331411d8b508897179cb128ccb04762d5a187c64712020c3c1908d1a861f15143cf8a5a83bb1c0401486c510361f541a486c12a0637846f2936307261b0c245864913cd06a601681a90692037c7f081dc83530e2c00482b30d6e00b401484bb03ce06a418784db0716079c1598197258906a61c582b3001212ec0ea802d069200a42ba844b026606a44c486c5103620843ea87e50956151429b9625148512ae50984cd077e1c7a225c00907160acc01683490aea07762d79504805b0d240164139a6ce52ec941402d871604e4004802d034600a40ee84db298e1f4401494c703ba138451141dd943a266c0ee8a4e82730d2409c42998d82136ca4685550c0213bc6cb84ab16a616141a98649047615248f4413982721c04004802d03460e2c360844d00522874ae9899a835b197c2c7413986920e2c6fd94c6805b00b41c592c505660d2400480290d820a6435e8d7103ce138c53685a92d16)) (q (ReplayFast.packedGroup 6 0x9c05580cd01a615cc0da85c8815700ec00292c5036a07048be849f004e0d1c01282b307aa15ca012c03b000a0acc0048027019200940558103036a070c27987a482070454055803b000a009435e80c9004e29b409185bf020604fe0228814824700ec0128115000a02ac00482b3004e1e9423e8425259a02b45ee41158156009401d8009009e1e92055c0c90076001415980250d7a002401384750156045409181b50bf254b4282821c8247034c01382b3068e177208ac027015615d2012c02505aa147c01240ab838601aa012c0c9007600141a38009258a068c0e180ab019200ec0028347258a5a5c0e181a3001215ec32b8519072600948828b7f07661c442d987d30faa45fc40186db0dae15242f383bb0806146c9568e6b1cde351c5f88b708193009c01d80090192178407fc4ad0f49032601d8005068e009c06483250472032601d8005258a06d40e083470a3203fc8be82b3173a1a1c07788dc80770d1c01d82b306ce0bd203ec2b3004e48840f3815280770024013803b00fa0514039807d0d6a11d406482d505c9032601d807d0d6a04fc013811508ea4b1c0648471099e0b5a064c6b50ca2395c16184bd0dc501f606482630012032409182d10286081c0c285150306324ca8b82f90b1e426429f830700f9050e064824a8247032428a8123093d032601d80271d9600ec013846313b6009c06480d31b62126c0ee40c988c6146433a86510191045601381c31cc605f201dc347007501b651e80230ae652ec1c2806c81570454055817b0286150c52b8a651342169446d8a6082872d9c7118e351c620a3c2f88afa822b27842a18cd88077009c111803b022a050c11e84230e46040c0d4423d828608e600487a482870024175803a822b00ec11186b7004e070c0358299258a1d5c53684cd14da1adc1d68b0f04b6035a01dc2230d6e0acc0138009047206d40e181c100761e9419287230b5226d201dc239038606d411186b70566009c01d83a10bf100ee00482390386068c11182b30d6e04fc099802524fe093408a803b07260b5428c411594ca33d4737880d09d100ee2db87d510061f743af87950fa61ee435b819900760bb4acc825f0c7a08f4371834f0a920dcc0a18a4514ba216c51d8473022a472a126cce714ae3a4c7338e49023a0efc83742398446002411c8dfb00e508e611185e9004d088e0138009049a08e417b830f036a07043d287232cd6088a187cc7500be006466742f784720024175cfe101be54b2172c3ef01a65afc8e881f68473002411c8073001208e412684c705ca0bacb81922f030604cc28a8185044e13648a942eb8472092e004952c8473002411c8513049508e611c82ea85db0a3c01d42eb898a0fba126c0270012070c035824d0d6a0a6432c80728533070c0358cf30b320e941d687ab05320b5a126c027038601ac126826285331a3cb3583ad0b81098e0048072849b009c0e1806b0a260024125c41b0f49089e28a81852145088e211872308fa16a4a534145a4ee15840ae9472820b27e447c80c11a5d009e1a48341044e001497a802682070acc19484e2804f040c00480270151013e00282b326ce11f496281b5038617bc00292c5038206d435e82b3194603cc1f392cc804f089c00286bd004e0acc02780cd01a6098c2ac404f800a16bc0274103801202a40138227000a0d1c1598009040e040cb7c80cd01a65c0c201824d18ae1ff424d82630ab216b434a8021049605140d18299056a075417782ed044a088c32f81050cf2024c012857b077636da082d7030806041215ac47707e90a666f68a5716ea392474983b31b5601c41df8f9c828b009cb818227019a034c13180050566156434a824d08060d1c00496bf03aa0bbc176865f028a54dc02f81058b02041414c82b505d629742fa8a0c820b0ad408282eb8a8a24841758c48820b29740828a60856b37d42a28a66853337b42a28a56828b16b4010824b18ae126cb7c80250af611a45d58b7b22d23f4c0a2842b05d5098e00284bf09c9093606980cd004e070c13185ad074e08fa081c02708ee089c2d78c78804f040c013824d268e531a126c10307b905166fa8b7f1b7e3ab422a90fc8207009c8e98227000a009c159800902060c3c6f3413b85ee0012081c475076a5a2a027c2b3258a06d40e181c10bfd009e113800525ea0024054802705aa0512013c0090276089c0a280cd01a60e2c081824d004e09742b78515009e4512013c009044e00141a3813b028a033406982990716093408196212df2017c2f981e7004e54dc20b85630b060ad22f9c14501a65afa126c24d13520e6451045658bea4b0a175d67d1a390ad69f18999135a261415a8cfb05d6370452a42b58bce0d4c6608624820700246f38227000a002409d8347028a0334069838b23ce0acc09681970496588490488ad2d7e0bbc17682b50bce26644d68565135208ec276902d02063c522f3ceab1ad20d4c6784299844e0514069800902760d1c14c96f90af6195c01296bf219a3f4c9f1910504aa2d5429b8b708533034c0668009255e170424d8298828b089c00292f500120514054429d92e634320a2c227000a04ec9628145035a00241a381c3038206d453d8393034626644d689890b661f743af9617050e09646ed8a60849b18041264145801202a40048227000a0d1c96281c30276) (q (ReplayFast.packedGroup 6 0xa044cb490a8d000e1a3808900060adc345809b0d1e59b42078ceb03ae001472b82a90d2207cc16781908137032462980c90332001400186910d1607cc72b81010136531c00282a90d16178c107810a8137185ca63800505520adc34585e302ea4b6c10784db0135040606480051bce0514186885681930664001800509aa03240508989130a2a6c0818153051610bc0d38afb0285032600184d503320adc347868b0d22001472b824505522be40d48101020606b406494fe835b0b4cb7c804c83532d340cc80031cae001457c82a9056e135434582450d221a3c06482d32df2152a064c00509420fac064940c8343082442d419980060b3c0d74015a5a606e2001c003002904b66b481238bfa048a001c003025a0014b2980052e06028420796512a09054e0508147993a0c146b4412d8006001471d96528007000c0968d9b0111022e0029652802b054c002808b002904b60a9800515f20aa40018015240a4774739814703ea4c7416a812c8323083c09d4003802a0b540a98015000a000c045ca6d07c648140454003802a000c0c890290f8a4774328946c83230014154801501a601ec00a8003000a48140a9842f1ce604b40fa820a825b48143dd872b042204b421d85830321000e0028199000600920ccc015000a481473983d308d22d0a0c8c39f0dfa219a0becb27168105ee56b85451319054e044801505aa4a920a2ca2d0a6614f4567414399da278466487b5197104fe57d89e08277260c29c854315b1048e146863f0cda200c40287f10fc60a5c2228c16823f2b8c2a08ad6822b14f46f9409b800a026c57a853d15ad026e002809b0d8a208437c811f022a310c184845314d245ec492411f9302262c4c3897908ae25f208ac53f155d042e57a853f1319041657185431319040e5938a6e8203351c6ae8ab9168230bc6b28d3b197235b423981a7083d025630a9644802b001400a8095072a0092057c2191641025616b8005002a025405780250202103cb58868d2d19040633294c6815f00140578cbf004902be00280af169a594a057d5ef25ad025616b8005002a025407f94c7004a103c9ad4095800a009416b8005002a09ec3e181610836136c2ae859925721a4c04a84f90dbe535c15493ff25ae018498e8101157202bc43e8a9706a21fe2080c6950c7a28fc22386fd187a2a9a057caa113c2332459880710dd9005600a80ae81ff06ec0e58bc88193532456140af9c7654b200ac005004a005400282d7158633ac9ad870b24e5005600a8089800a00960509652802b001416b8015004a16642d380ae804b005400282d7004a0224057c1cf0072011c045c11f1ce5022600282d7002a072c9ad9273245e46342898063078e28fa012c00527fe00640c896d32ca60094289844d1ce6018c5914025800a0aa4030931d16d62c5a00ac00505ae005434686870b32169c25082190ca5005600282d7002a00940e782190072011c01f81350942128c344927f1ce615fc5798952804b0b5c0e5918b14f645f41d48693000613bc27094f6802b001416b93ff0346006400e8191037603dc09a848b2da618ec57c82a9245e39cc031931d0e5613fc30b80150d2600940b5815d106e01ec1cf849515e620ea012c6230dce090424a857d15a1005634484a1072602244cb4005868200548dd8015004a001415981eb001303d4a6e4005800a00943ab8349015e00240458072815f001401280091fc202ba045c005004a00247f0810080fb49dc0b196a4804b00548dd8015004a362c0024025804a0acc25b8014804b0d24004802501fd01d6530853f1d0d00961a380c9004a19940648477002a1acc045829b00ea009406680d32e0601f4b3587230ff9022e064802501160052080c3492a5903fe012807281930d2400480252a5902be1a487a4804b00941598331002902aea6e86bb246900961a48015000a002401287af0f49009600a80050d661d440048199065a009418384d680fb00549f286b305ce1a4c0da8d5480eb1d5400a406d88021c6200ac06d25ea0052036c005274200561a08014809f299429f8e8a8077268429f8b72802b0d2400a402786a61fba012cc7d060e254200ac027007600141a382b3004a013c00a807500fa02ac0da81c11d8e01b2055c0050d7a0acc01392c51ae2079c27185bf14da04fa03ec005068e009c0e185bd1cc6271c0d8859b01ae2f042e840758076001400a86bd009e00941a3802705320ee4080401580ea0b5403a804f004a002400a8073068e01f401340158076001403a8015009e009c01283470b7a464c7318ed100f61374286868d05b207e406b8a030e4e060c05684a7070d01d60278027004a00ec002834700124b140d881c100ea01ca00ac04f002a009c00480fe80fb144c1f18936802b013c0138025007600141a38009258a06d40e080150ae6144c6d884210306144c226856f04ba404c8a890a1020a255c51b810b077e243a027c03b00fa013c06980cd004e001435e83470566171409d404f80fa00ec00286bd05664b1402793cb036a117c329407d80fa0b5401d800500fa02ac01281ad004e0acc9108689093e3b4428a407d815600ec0028347004a009c15982d9258a034c03e868708c20324b5f82ef015e1c8c62240af83f202bc32f867508c601ec0c181850a2a0e1a064c1e7034102ae01d8005068e) (ReplayFast.packedGroup 6 0x1c3c23a8505034a3c3406a4145aade229a0a1c6512da904ee0d285ac817f58cc18a8bd2814f103c24740a382c248b2012c347069200940a180a30d7606a496240a38b86029c01292a501be028c0a186c1000604ec1d283ad017e035c0598f0d1da2145a09dd55504fe12aa053c025254a037c05186c1014e050c28981471b6205d205fd2c50049028e05180a78682050c00280a709f60c844368868814f029c0a186c1000a02fc006814502a60644156813b08c61d2c28988ac832300141b040bf8286009495280bf028e1b0400180051da20ab20a3d669258902fe1a092a50286051c36085bd0d1a0094053815309b6113405f8ee482a70014360800326ba04ec219879c828f1b04001800515ca29c45518acb160e2c0c3e68b0a828b1b04001800515ca150c4c740a386460c7c47a88f3014623da0a1c14329ca034c066823e8287112c01240df8d82000c002887f01be2aea080c3af074e286a06fc6c10006001443f832311f5029e95280a680e721d418f88f080db037c47140038692000a008c361063e0e3a001c00316560042017c23b020100461a0802f05aa0044017800500da0ca403995d903e101ce1a38153005e01b419482450a2200bc002920505420662036c003002201b401780030d6e00140a281f10042474424b849904ae050a008c02f05aa0d1c0088005028e01cc1568175863e1dba0a3c01100060a14017800302ea0acc35b8011028e06440d48a6d07c613320c8ca6d0b3e12b4a284175868e051c0c89189128e00bcb7c8011000a0aa405480a7009a05d418f8323110506461a381908353165c58785c08323000c01780110652001415482451bf614449028198828f00bc0088329000a06e20a2c145000500461a38010828b0acc25d401180060acc017801103521adc0a284991b9a07b491041458022000c01780d3019a0acc6a140118022000c0a9818303520014154802f01a61adc57c8145010612740308185044e442c7a5821f0241051600284790932050e90281428023000c0d4802f019a0acc0a280111b46462c01780cd00060acc0d4814500224c0c24c92d0828b5bdc6ca8732802300bc06980cd00061adc159801103de1562008c02f019a000c35b82b300221a4c23c918b005e000c15986b700221a4c1c185c0802300440014083800a478a008c005002100be1a08347000600bc0d7806d86ce4752017c1b10352020c346814500061adc1598005058e0aa40a981b51272070403684dd035a1c8c2428147038600bc0b0836705f6004c0c8402f89ba060c017802900e5070e0a3800500061adc0e082b3007e34fa0d6c00500061adc0a28083035206c40a981b50d1a24e40e081ad00db0aa4346847908ee11ec2518135075601840c28ae72a8a01b48858f4b136e087a0e0c083028e09ec0da8153028a020c34681b11272005451441b582a6060c00281b10352020c3468145036a13740e08af92146225451480850dc2164c0a381a3086201ca0e0c0830d1a06c42de81cb02a606d426e81a9028a173c05c80b500f6001400182a90b76060c7c08005058e01842aa802f0052216a0dcc0030d6e0acc08d41b58006054c0c18005055206c40d48083028a1adc15982c708ee11ec2518135075201840c2842f24fe04cc0178825078d06c61a381b1036a06e4a634191903e06420dcc1a90106000c0028e61035906d600181b103521adc96282b3000a48844db8047094506c60da81b1298d06d60d880a9000606a473083768363020c23c847b2316051a0d7c0030d6e06ba017d10b202a440483a90a31f9e3e04017825306ba26520d7c2b3000a05f40a341ad828e2b0c73841a98a2a054e6fd8002823707c49104083868e000c08d815303520acc6688147000a073c02380828353054c08d80030d6e00140a391a1068e2b0c0e78039008e050a0ccc4dd03060814090817520f241fc128908083232c8c09940838566334400281cf0072020c0b382f481070acc35b8767010505f6403922082a7054c289417590be479453541538236000c35b84a1258a00148d080472739046e0ba800305661adc349811b093e4c0c0a385b902a649fc1f289fc80db060c0368121014e428a0bac11b00060acc35b86932606127c0018e610d6e0acc0a385b902a649fc1f281e082a7001440f411b80060acc35b8693028e16e408d4147a58a000a0a2c3470682000c35b82b3231248820a1c133079e0f92096c98d15ae01c453740038682000a091d653023b5944b5740df852635b414980de82070a748a341018c0a4cfa045cd1d1ad210146a3407fa3424a0203ec03f00fd000e1a48002804b009418f95a4804b001443140038006022c012856d26dd0096002807d0049026e35381d90bee5a7ca00408b8136022a06fc28d1681026e04d8003000a02842cf86552c5e195495590fa81370d1c001800500fa1964050809b16fa328467a8b091ada1d8c754828b04ed026e001807d0cb20284002810b013635940968b4081370014001807d0cb2028408580a102fa051c1828123193101f604d807d0006037c211952c81bf026c03e8de68137000c06f8e3b00fb026c0018fe100fa1e9204dc005000601f47f0809a80070d1c00140c98f1e15145e3409b82760c342644003800a000cb29406d855229bc5828aa1131a238c577823b023a4172001c0a100da))))) (q (q (q (ReplayFast.packedGroup 6 0x10f401482f70e4a00840f7818d1b1e14dc2ab40e1817e051436080e101d214d42ab828501d214d42ab86c10a82363ca4681bd087a00a4a0a82cf0586206c07883450fe21b04a4681bd087a00a45cd822303ba0bdc2c9823b072618b415184032dc21d32111c7b70faa1b04a4681bd062e00a42078223045b1aec2cf82992cd903c6248822c81c31b0411e81451bf60d1405f81bd087a00a4161881b05222ea436088190f7245fc1679415062e0a4c2ab963d08e6552407884b30c7a0d3c07096c105e207ac8c48637198d0a463ea86c1062e00a40d5827325f21a24348829103610a4e23b8261028909ce3ea84092a0e1c2205fc145037a00a418a8321110209cc07480bf06420c5436085410a6a363c45292d9256a4a0c0ee826f080608ec8d3957c817f03a418a832100521b0405f88a30d36150429a86c51b1e229440d82f506420c5401482f902830c541a991d90282077466e86490e9a094c0d84273837a0c541908881028a00a43608273216a3f8444280cb282a0e4c14981dd08924d8c45287d3068a45fc909826f25aa147475942938e1e1414392802103de06344ec42738d8208f418a832111461a6c0a280290d821b1440d881922fe09cc14982f5062a0c8445288a31a0e0be2149c0290d820bd423b87f1062a1b0414981dd068a15dc13781b119ba094c3a642938d8236140a0835304dd09ce18a8321028a27640efc47704c105160ec81450d821e820a2c1d905da09cc23a81bd028a1af40ec86c1062e16ac29e85331b1e155c9588c3503be172450b41df837a1b040ec853d1b1e14cc2ab82eb03ba164c9de84fd08ea4ac421e8317005250541a2935d103620643f8917f05262e6c07285770476032c0d886290c7a077a175c47525624b0409581290e490a4e3ea84090e1202f41c993cd258d05160ec831506421cc40ec82ed04e6076436081450a7a363a0a2c47d037a0c54190888100521b04958814505260d1422e8423142e09bc20181dd0c62164c11d81b1284e18b2149c315064222043609415068a4d74137881b06a61dfc07881410a9207749f4811925a909ce0ec86c10f42076417681d9052609cc29985568527076418a83210e6209ce36081d9052614f46c783170d6e0a6423b92b10a2a09ca149c1d905da0764360941500520bac161881b103245fc17d81d90d8214f42998d8f0aae07640de80290d8211dc33292b1017a032c149831b0812220a149c6c1282a0c5c5d483650c7a077c1498cc683bf1aec0f581de85f70c5419088a307e20be61a28898851b55ec14642e597fa14ec5f14265800a1e7401486c510361f540de86d304ca150c4ca94ab2695099601486c510361f5400281bd0b562ce4a0095d5269634a417283930b3e4d6413291dd258909969ac8265010908b6362881b0faa1edc116422384460be417d8bb085f30be41cd822d845a16da128c12b04a1094e2318ea52052094c30c42fb8bca2e9a17cc1d72b6e2ce217bc6c510361f54b8787090c310b4e695853b1a9d0b3e34b94bc858f2eb429d8ba6845b16c4340831503560b2c2498b38837b0d1c0de4211896a0754af441bd800e06f2034c1eb0e2e5afcb1b82d300d106f63608317005216ac10881eb277a06bc11680e90a260e6c8a396bd037a511441185a12cad08b63608317042207ac0f1822f069608b2117d6bd045e3a3cb5f422d80524ef40d786c1062e08440f586bb045a1d343b482c7034637eca0a82c30d2e208440c95d30df245fc16781dc84230b1c0d88591277a06bc10886c1062e00a414f92df1b1e37ec1cc94bf282908469de81af0362164416386c100521d34a35881b10421f543f286f90d52084417acdfb28290b1e360831706960b1a116c6c1062e0a7caec845b045a50540ee81a30d2e574a176c53b01d10bae0ec8a7f09ce1404b7a41ad835a0c5418f8a7c85cf05ac38942e59a560c7c56f42d381e65372168c54301d10b3e34b86bb0d8255f40d787370052132c910863d0d221b5c8c094610a920dac95c963d0a72521a163c0050d821cdc29f81d88587547c6da42b787461034549429d8ede0c543bc41d983b21e4a14cc2bd03ce4882149d25b1d9104ae0958cea851b348c2998d2484ff11dc6c2840f25624b0495c812924b63b2436e8ba084ef53a4a7c8bd684e707bcb31422b84561c9c90e843884cf26942a18b8684c714e45564141a3b20504078425fa242173486d425ba8fa0504a07425788c6103c8da84370082099c1fe812f04e5021e23b80872369094e31e879684a3103c2eb424d938a14fc29989c28497103c3e2424185664d9c2cf8428847f08fcad38aa6847f0c8418f886a847b06bcabe423984720c843a742399dee2112113c0050021088e6828ba30baa2cd210fc6b70caa07ac265421d8b3e592a108d54707ae4e5a107c53910e1082e2c8953e818f28bc063884a840f210445d4205a2fe516a04dc591013507ce00f897e82a7168c0a941ef88f23192041c083102104ee23b813b18f107863228f7683bb186418a94f50c31076618a95f283af518c5ed41c3ad322b1a0e0c5411b1d06e61d383af2c6e25849578e90836b15146c741b19d863b720d7c4eb0a061cec18a88a2835b2acc18c8bb0835326aca8241a5877e3f1a0ccc69b0d322fa451241918d1a1a74250417588ea0e9c786810082a70af43314147a16a) (ReplayFast.packedGroup 6 0xd3c041d48305f500b60108005001e0a8c2a085351b1e150ca9a840f0e6e0d2c116400f8066001401085ab010e42d400781b3089254d4016808301ca09bca8d8345078103960028fe1282a00841328649110a0e4cabe81470bea3684a4993531b1e08ec20184631a720b0a041d0b508ea1af40f580e50e2e0fcc117402d804200140438033001e1124a9a81b31fc2505444283930e1e42d42828829005a099405286a926aa1f4c28d8204805b008400288290c82164c23a80e52afa03542908d8f0c62020a007c033010e1c3c85a8505000a03c40168007028e07cc1a287250e0a003a078c033010e22141c980051fc250542828021105203c413280a50b221a7c32286a90fa645fc3ef943128b64e5c1ac834f0a921a0a078c021000a021c019870f216a11d428280e5043a03c40f782232a69021e0198dfb027600840028033282a09cc14c8087000a06cc13282f5056a54d429c82ea856b192435080050f96152436a882f0fc61594abe4087800a16ac1a287370a721514a9a8d8f08c6021a14cc13b000a09cc01082f5059600840028829056a0992139c2bb0661060632086d70c0e0b1209dc0331bf6008400282f50066505414c8265030206cc32482cb027654d42a8853729d6363c41684632afa17d43cb413b800a06cc32485910d4209bc23b82f305860d2cabe813b0bea4b0c231827285e708ec31494350fe60d4c5db82af0ee10b2e01080050366505432b8021000a0294132864905ea55f41e9864c8303164400294150d42008413782b510520b2ca9a85510a7214dc23987371b1e118c0c0957d0b1a0efc26d84b10d0a1f04157883310562eda165c00508ee0b2c231840f04ae19a41a642cb88ee00146c7854504c21cda15ac005282a008415a95350aa20f141df957c856b0014a0a86450b220ad417b8d8e856b11dca0a92b92afa15241df83c48533001401085ab0d7607ac14c82cb056a54d429c85370e6e363c23192df03c608bca918fe48597008400282cb0366164c35d829903d60bd4a0a86a11052190417c8d8f056a54d42a8853908e61b5439b882d0106203c26d82ab05e50ad60f582b485f7180c17842f9800a0bde290957c85971aec14c81eb000a167c91087030d220b2ca9a85390a6e1cdc6c792b1043a15cc1d1840d00f10b2e0f586bb24421a442af84250fce14b2034c5352a6900ce01082cb00420014034803304c909be1378cb885eb2fac4a183131a7500ce0108005059e14fc29987372a6a130c0108005059e14cca9a84770a7e1cdc0198005282a008416785332a6a11dc29e8d8f2afa55ac2fa839320b21f4c1bd917f0fd615dc0d9426592d635941898c02814b20a413285f12c4625aa041c1ef2cc60eac06784a280d300840028291014a16ac0108005059e07ac23a86bb000a14f429f8d8f0e6e4ac403480832d7d0bae1a28736859f1e6c6a940a5814a0084165c005052106cea408618814b14540f186bb053207ac05281b3093a0394910802306fe4ff2161c89316320c4c5a042a392665824697429185224564189829397f614ec5f0429192ba14ec49940e5857e02b407241b383661a4491042818fa61f548bf8803031109ce3cb87e084cb301c2f88c02844f2edc60482271805098e3ea87b70b6e0b2c249425188c60942129c3530c8a08f69a19598844f082c3f287e3106220140c4418d831a1d92107c46b236906f62a783c4831319140c4418dab2e244a0c4c9ff286105161c08ba0828337541df8dee824f049c9604125a4fa4b12072c1eb29b902fe7cf8af68043008400280bf047205140a083230e52008400280bf02820c8c0a28239024a039485a80cd01e2098a072c145004200140a08323017e08e406f869700522aacb2d88210a8a14e43f2823f155a11dc1d08ab501ca03340698281154a4b0c5594141828a008400280bf047204940a08c77216a03340788188828306f4002823901be1a5c3608141044e5234132414191d60014159814109d623920a0c88310ce1a5c014935d2baa206c47a85390faa23b40a084770d76252a0a2c021000a02fc11c812506420c7c0a28b13000a42d406680f1041d05160028321063e08e45898321063e0014437814509d621a20a2c1bd000a0c8418f823901be00a49ae881b0a8a14e43f8823f10e2001442f834110ca0e84b818879080636420a0c88310ce500447941258042001405f8239024a14fcafa8aae824b0c8418f853f10e502fe1a48021828a008405f80e18d821cdc18b85450a86363c07485050e1e42d40a381ef01aa58dc09240bf817e1b040108737028a06f401485450a8614e46c780e90aae37ec11e82cf0d82505423b843d0d8a206c41087f10fca09cc5d483a103ba574c9de92c30362094c1af874c817f1b040a28dfb047a0c5419088a30d3600a436288210fca206c36080210e6e150c0748539114a15146c78145062e50540a08899057602fc0ee93bd25860cc40d840bf88ee103c5994021804203a407080bf028a1b042a085351b1e155c96c81dd1bf6505436086972e1a55f2010c0e1017e051436085050e1e42d444280bd01960e4c01080f10aae0634111c5371b1d06360de843d03de4ef4392850303ba0d1444d88d1055e5312078d0b50e1e141422492830e0a1c92010c6c1028a03847f094150d2e22141c990b501961c3c28281bd017e)) (q (ReplayFast.packedGroup 6 0x1bba013c6e52c3616ea010c6450e29007e00b801f01e612041738eba80270aec2dd85bd008e28f2007c009001e2fd46a5831312a9003e004853f1366370c29f831313e1002612b834904ae0d1c00980270d760af412b82b325ea003c01085ab006e0d04aee82b50072176401e8249008a002401f804700ba02ca004c2b303a20022022c87d157226345828ae315422a6c0b880c104765a940ac8fea807b095c159802125ea167c9b387a48073008400792f504ae0acc15e8027002600dcaee92c50072013401e804500fe02cc54d407f85661aec02ec73f0ab64d9cb5287490bb6028a026c02704ae0af40098037068200e4124804c807316ac0078257057a009c0098037258a0ca401092f505660ad4aee86bb0b3e2ca49b3867f161e00f454d81a7005e017415082eb073a079a01bc2b30795004e12b834904ae0d1c97a802104ae000c01b80270d760af4159800f0b5600e4082802f00fe08645619221002626dc01f80b30c1602bc41c83cd2acd02ce017955b015f1504175407f80424bd400782570b56041415a81a706820924962804d007a0114054805d907209f2026c257258a003c01092f5056a1aec09287ab015a02ccb608425054201748ee8a9b1d6a08840264039a5ea00840078037004e1aec12b82b30b560d04124803904322b0c2f19221002626dc01f955b019100e615992c502a6368c622403784ae0d2412b83470b56008400792f504ae0acc01386bb0b3e48840f680370d260d048c4863b071a00e410c8487010a02a201cc2b30d264b148ce84ad015100de2cf869322fa3a4423d834701a60d0412282d7026a50fc112803f00da0aa45738f1b20be3fe47d4810d027a216a013c2570692003c12b82bd004e1af415985ab007202bc1a38037158601fc07a880707b100de2d58021001e4bd412b82b31d8e4b140928a6d0652011401e81392ab600dc08f40af84ae0d1c010800f25ea095c15e8027056a141485a80390d7a0acc1a082d5240a4da40cb824903360a848ee81091d6a3e4408b887c8073095c15982bd004e1af406685ab001e0d1c01c8037015e00640f882e8815f074491040378042003c97a82b5034e095c962832903e202bc01b82a10275033685a80cd08ea1c3c6704039801e4bd4010898d04ae0af4013824104e5009e12b8349004d00be499831d1a5d009e15e92f5001e16ac0178039085e095c1a38021001e4bd412b800302060ad41a082d5004e046c19481f1015e011401e810e8237000c15a8341004e0b140d382d50206034c902807b1da23bfc7c982eb043601c409f402795722c34580822d160a2a843248026820701b4154828480734bd400782cb04ae0d1c01c40af8042003c97a82b5034e0a8402e813a80730af4017800f00424bd412b800306820b5401c9205056a02bc0d38eff04360a8485e40af931a14e41254039856a16ac14c806d05520a040d38ab9161a2c041168253154100be15e825705664bd4001800f004216ac1a082d7068e068c15a82cb007200bc16287910faa200c05781030152118c40381ce8207046c00c96711da257ba057c29900da05e2017cb0d16022c145508649005d00e6010800f25ea095c1a382b305ae16ac0d182bd000608741798039020600640c780af039e144c024844d0405073e0f288d505e1040e0e7803f008e20e4289844d02050bce12b82b305ae003c2d58347023600640c7806305424c7208dc1cf008e1284344811a80730aa401c8019031e017498e4039839e00e40f8931c843b2ae4586898d1602087429c8b0904972bbc2a2824b15ad0bae490831d1a390ad615a8a6e859716ac21742c59ad20c744b842bd84ae0d2497a800f0042042c649831d2a2d0ad65a0831d11250a666b68b09063a25d2142c6570af64432140caf9217909f6154806d15ce42f2139c53915dd098e57a853b15c5095e0078251a5ea0c5a117c22f15b614d4576422f8a6614ec56c422d8d3e1a84574422797f214ec5ef42239a5214ec6a6420b8416354210ec28125f107ce159834903e605f60be82d6841714ec6964205823611048e8922083e70ca408d41e7a16e086c77c413b8f9e2f5477941158a8631fa078ce870a7a37c2072c50b2391021e15e81e723424cb413e40839d0214f46f74069822a3a2a019c8ff0a762412007d2f5001d00b65dd88fd062633e2007c02d165600b40108005001e0a8c0199415010e06cc04182650c9201a494184032afa17d41cd93528107008400280870066003c151802d010607ac38b80692d4a4a0c2ad8c670829021e0108005001e0a8c0348021000a00cc00782a3005a021c041c005282a00844148083036619040108005036620a403485932506100c31387f30fae508cabe40838042001403492d9038100b60108005001e0a8c01980a500420014041826505ea003c1519415005a06ccabe86a50bea4d9497b92c2805b0014010800f054601a40108033000a003c151802d010f16ac00285410a86363c39b825704a1020e0108005001e0a8c03481eb0106059c1ec8424805b0084002800f054600cc0168087014b0a1403440878042001441480a5282a099415182f508de55f4226839b0416089c13187e0805b00840028829001e00cc0f5802d0366008400282a305ea55f428994230fa614d48bf95351cc25054350808725e500b6139802c810f) (q (ReplayFast.packedGroup 6 0x1ce418b8029006e017403f874d010e4b7c814863d23b203bc1a796c280ff017400080090e7200dc3608737282a1a5c18b802901c214e42a180af01d20ea430f837903ba0f34a1b807f069e186c0d8405d8002002439c86c1062e136c02280e909ee55f2026c43d062a57aa000c00104a100fe03d8017007e2f72009c87d131a2c0456b8ac9077e01c4041400180ba013414a80371bf60174045804d002600dc97a8067028e3b44000408b806e017497a804d0d7a022c6c7809d0a820a8a04ec50502ea2212045c82904ca5054322869f0586016c15185430e6e14d4a9a92b525b25a94941826b08fa09bc14d865703660464205859504760ccc9649339176e0b24859405b8a0a0272026c0371bf60174026805b006e4bd40338ecb0001013602e804d01150296911945a811700dc97a805b014a022a000cd8f05861cdc06c80c50001029605282a28117017497a805b282a0bd441482a304ca191429a95352afa144c22683bf03820f4c8aa80810cad016e02e803701ca016c4b48d8f1bf6019c269405b806e039402e805b17962c646038bb7051e022c35d81eb2aa24ec42cb8abd21ee078caa2863d034649cc5e894af0c321154137866f25ce0962045c03701ca016c5f58c031796301cab48b19176e22c4276808b1bf63022045c6a5077e0394322823d2b320d4c402880104de1ef41b884b10a925444a9a405b806e039402e805b0d7607acaa893b10b2e2af487b81e32a8a18f40d181c5260649ccb3894af055602f413782cd10520b0c0d987730eda08ec3ae87ed24260cbc8b9862b069e0bec045405b80b637ec01b405b806e039417a957d282a20a4161826527f219142fd80cd0626566411e880510020d3c1a987e322fe09bc089945b03aa15242e5805b067a4fa2066c03701ca099402e957d1052505417a93f9019a033c68e853703be54d2067c1370bf603942448571083a0ea40c89585257e0714b38917d01964b241ba82b71ad24b0c02787e10aa615443f8840726a1033613288290bf64fe4a0a87370a721514a9a8d8f010235a4961804f0fc215243f895ab2559028e49580a30a8627c418989b28147349c1898bd88133144c062844d01b20262040c599014d00060388081000102662bd8657202d020e7c481111d7d00362cc800d081e5a32025c4a92ada012c3a3925280ff1b1441086f9065501a6508854d21ed012e14b956d046e0d6a01bc03725ea55f201bc03703b2012a009d5150b32004c03f4037a5ea0c5c0348b2b010601a401b804b2a2a033c35b92f50a7614cc07480f1015d01a6128806901060a540348083006e4bd4033804b003e06a4043d5151cc63baa03fd515254a3cb4b47928924e501a602584fd00524bd403f808700d21c04362882110321f948bf87b9150629e40d6921f077e153c1a7821106dd021e004807f009632dc18f8319175d01fe01b804b25ea020c033829d25ea00dc041804b00ce01fc0d4408380121ce40254037806e1d34025c04b010501a635d93c9019a01a2025c099009501a635d93c927622af402381cc809f1a84a75837d2585012e128806900124bd401b853b009e1adc29e853f014603ccaec9515019e0a4404380f100962f42079d2f500d2002429d80a317fe021c711404f9612013c5484069806e4bd4004806916122bf4033810a80d3002497a803701e614ec29f804f25ea002439a80670e6d013e74d804f00d238d450883a900fe153496b96a1081615e40a4923a81e72a44a9580671cf103c6a8a96c5293e01fc07840cf8d6e08340a183630489021e59586b725ea033cb62807f010e527ca8a80f185ba1b0c01181b90c85033e97a80092931021e23b86b70b32087c0438e9112de0f4c15f82bb2c6e05141c840c989e2145c06440cd83d62af2064c2a303061cdc06280d9283607a47f940c1999a459a04cd2f5013102ce02185c2813307e418b4037813200dc0ec4099806e020e97a82ce80770e4c1ff4037a5ea0c5c22c92f50a6614fc29d853d007613f401b8083013203a497a8d8f1dc20ea439b80cf2b0a285c057c557062a53ba04cc029013255e49ae95911042075c37c96ff2aa102666c783a90e6e06442dd40378a7a4bd46c780af00764bd403f80370073165c496954e806f0a7427e80290a761164330819903ae1b1440d88210fe21be43358671013218f401b834500722d8caaf847e815f00ec041c0090e71012e22e840b0ace002439a86bd26c21cdc15180f31422286a01dd2f5001214fc01d87350a7a363c05182911dc21cdc06580cf02aa15e450d403ba5ea012c35b805d159a14ec29e92f500ba00ec059807f010603c40578dd48167380c7188e2b015f17ec0c6407f8a2a011201dc53b25ea017401d85fb24e6020c1d48e2a807714f497a804b00ba0f4c22c8661007611940a0914e807714cc29f853d00fe166429d8459007645ec40188050eb61e9c0518085046a45cc0d1800d257e0e4c26e8e0307fe38aa051c5332a6900ee01d8b1504fe2d9a03fc9f922b2351c13f8d1c80bb4bd402e404b80ba505456e804a80bb002439a404d8d76165c9d881eb141217aa025c53d0a7614cc22c8711009a00847358083009638aa026c25d0a9e3754701804b88ee0ea4ab5404583de1ccc02596f6807b42e410a81fd1e2e433c92f93371f4a095487340398b323b2201bc28d051e) (ReplayFast.packedGroup 6 0x22f2045c6a306ae1b5c416877f2dd209e490d40838ede0004570808305fa1de2041c00115c2001418282ac80ff1ab435c851280f3137c9d6404b800a012a03bc8af05fa23da039c07300ee2d64825407787b60f8481f4073a08e410c1f6903a80e304cc488405d80ba01b6036800100d62d2c60d406d974601ae0008cba80bb0004002805d066e2a2202ec00500ba0c1c182886880bb000400283371549014602e8051177d018e95d85990cea49cc01a842d231a5444972405d800230dc17e8cfc80a300040028ac119fa0c1461b4047912e2184182889a807b51c4209803d0cf651c402e852900c601449e48597008e592c8ed84150c9e5a72028c03d00a219d49c092e480a30174098805080cf0004ab1405180c60174028803d0cea197c991944300ce04bc208406784d206dc1504063807a16f49c0867480bb018c02e93e925c9018ea388599082901762938525011e00f433a938104d20f7c2dd8381008e017402d815f00fa0a841a692c902ae032c972405d84d20014150405b85820cfa02ac03d0cf619d49c085bb0b7a1c2c023805b0abe015202dc527285d0156134852d054206dc4d7403d80a253442cc9273254a0154385838108ce1c7423b93e902b204c402d81c70b0e0174285943f00790176b6793230ced016e34991a1016e4a2202bcfb71e52188489c4055a4e61c2c2af846680a3534491392730ad61c2a026c3470541012e0008122808749d407b403f886e10d403b83b6807b000435f403980022e5a01bc345264100be630853b190d00361a2840f00f20032014d653000a2e5a012c95f11860d54477401f950a2a6200bc3fb07c23c7a009ca69060e29aa008c88d110e1014448400f9636084c1008743077e0e6c2fa913e80131d640b981711a01001e00e801703a5000600380110002076c0008009000a4bd401b400780020044007801f002600140218006803f0004008800f00261af42e1801f17ba040438340078376001c21f40138566001416b81bb0396001c51e401180020acc0098011015600940f685970d764c0c0588dcb00520d2405980d680530d24587401180261aec00086c900060094014801300020acc2cb86bb0d921a4c16b81cb037645f41a483470a2600442e7804d02ba05ac2c340298002009415982d70026165c35d869304f615bc0e581bb22fa1b2426e8511244208941a4834705b200442e780b501720154951803f22d6016c78440258012000400280371b8a004e00083490026000416a80130002003c01492f5004a02a41a396f9004a00140698b25056a018c2e0849b2c3600bc175803900960c74145890f128625ac1df82a10079012e02e88f909da34ea01cc039063a243c4a1896b10b60efc0388fc68073017447c8d6500a234ea017cac916022bac096872b034900a6000800f00264bd40358025068e001459285c100c20eb42898067024a02b46d88263030600bc073853b12b9004e02580010566003c16b81cb03764bd41a38013178600a46d88011800200140088001000a0acc16b881f089a535c15a8105005e0bac02b831d00aa01744fc8039072e01c493d8fbe80af151442d40398002001415982d7103e535c0b082ef02b6015a014c3470566001415482d70682113440f80670052037c9ae8039202a3d2c40c810d22fe21dc43d88652c86219a033c44d055201b414c910b012a0412009d2f50026144a02bc07300fe0412009c04b00020acc00782d7039606ec97a8347000a29ec1d4961b00ce0acc00282d700ae07c4a6b881f056a0a84009407f863a0682039cab9041227e2009c67b263a160c0098aea80cf207c1548067100e4c72033c17b00af08e42a2823e8097000400792f50096137428882b305ae06ec1a38005103e07c402b82a1152901766e48d0a80b708847a440578306048408580292145012e15980ff05ad00e6885821b1e95003e00080050012003c01bc03715fa259418e8d5c806f2ac4039400f8566001435881f3040a0acc002817c8003000412840078d1a166c35e96371df6008a000c001000e003c00082710071003e000834b006e00041a5800f00724bd4000804b1bf61cdc02b805b05a2026202dc0570b32029cb6587a4809b29dc349404b800206fc1d485c2807300041a58009001e1d1407280a2801f00041a5800f006f4bd4319400f8002003c01b8515030a011401c82ed03b100e606c8183059e03140648ff306762eda01bc6b128be1b341d4850e800300dc6fd80010d82002439c807f00ce00043a680010d820c5c004873900720a540d8804b1b1e50543228697006e55f461e84f7013a03a2025c0010d825054014805d26ba20648bf88210df21f9440d87f1006e002439c803900b603a4026831703f20b640c494650096077496c80ae807301fc00086c100121ce403380010d8200e46c794150052020c9ae88210df21d349de80090e721b0418b802903c23ddc36381b0807301fc00080090e721b0403380010d82002439c8083062e022c0748039019a02be29a80ae819b0004026874d00121ce4360941500524d7440c917f10421be43f2881b0fe201fc18b81f905b206c4322818928ca516caa3866d0a92113c14383452c82012ca1686eb255e0774964840f0b6a08aa045c00100121ce4333807f80021b0439b807f0369020e0d793bc80ff000436094150012)))) (q (q (ReplayFast.packedGroup 6 0x5c5c06380390d921ab4b8b93a10036003c0008017068e0d0c02a802d01b20da4029802b05fa030c47288f10bea4012015d7170036003c2914017803600e400b800f2e2e148c17e8c76802f00e436486ad2e2e4d1c9d0801b0002001400b8ed100ba0d041b4805300ca0f4c32b8115173d005e00286c90d0e1ab49a393a1003600041a0806507a60da4029805700ba029c247802b231a005a02bc00505424b7a02ac6c90d0e006c1a396fd0021011e36080388037003c01c971700360014023830706161e72023c01b000a00044bd831d1801006e00d8001008e0c4c13340478002300200dc301060e269c2a18ba680230004023400f80721b2434386890d9e01cc2be85830d5a5c5c9a393a1000201641a4834b068a01e402482a1054a40a4008852d00360154a2c921d2412498c00740558032007406d8bec803701f40ab87bb02d9004601c80730d921ab41a4807906960a9433082a103f20124814834500024e849a386cf2e2e01641e986870d12160c360816102960534130800f01f2014c00885ab215a01542de95152aca4f7c016801b173e015a00dc5c7003500b60008084803740dc5c9825f1469004601c93a1076200ac016400f80f201241e980392742000492c805f0e4e4e642e18019003600b412286370832003c076807f011633ec00891108117000419a83db17ca231203fd0c71f6a445c8938b93084e43ca03cc00100f2017c032801903ee585a03cc00100973b145e796468073012c01c4073a742000402c834500e61b24367971700fe4d1c1e9800111aa4e8403c8053002e0cdc43488e5000a32ea03cc0730d921b3cb8b807f268e0f4c9d0800100f2061c3fc8201163609b41df8a5327563b3a03cd3a1268e5c5c36784db0d9201fc1e9807302a201e200bccb5002e446c1f48f2080f300042c480f91892152405e82011636084c136846f00f21bcc0494073a41200049d0834506d21c9c03940859156231c17e88f280e748749a3800124c61b24367971700fe0f4c34393a1069216ec21d802d00e6022a016c001197600b413696291a0626fc8174073800201cc63d80fb16361d0c2fa808481170da40298c7a810b404480683d70e4e402203bc077119500be0008897113600e436486ab11660d54042846320524b7c31e828728fa20d43ca802f02de0dca042c0390002225c36486ab11661abc451889b114e54e429f882d107e1dfc1a2834b113222048bc93c5046a18640428730810707d498e4071a1ee143a037c541113d01661a28368808f558c023403f82c205a4ad1852c80775a442b7402f806a4e84a14400d81060d24041808f001a0d1401782d9014200ec1b682d322b24e843648b6d0d5a027404682230f0a19240ca403b8106023c0068345005e0c1417e803b116e18649e28785106a4e8436482e50d5a51f43248bf6807700bc16c800d01420a4c0028262801b023c12780c9010602541a2840f00761664b46800d247e0c9c122403b8106032402c808f049e02541a28243069200bc01d822705fa082a01dc08301920164047824f012a0d141a484c1081e04ac017803b05fa22dc0578bf707ee17c401f8783089e27b201dc08301920164047824f012a0d14121834908461304368802f06da088c51582b10d4e17c42c882c703560f241818301282247fc24691590fb6349469091990f5201c426d820f08b200ea02cc083068a0324017808f049e016404a840f00de022c2688599247e51bcb36406f812a020c06480ad00b202c4043806e80b3025401780c9011e103c02c96df0132022c5b680cb07ee1e043eb82fd28020b9400280be8117103c1ab808b0c7a2ecc31c8549046a470491596e8813300bc1b6806f000a02a202cc02f00b2001404f80a3013102a617e88b6814700bc0518b6d05fa0b92051c02f0192022c31e86450efa088c17e8bf6813f00bc064838904161dac1fb922b04b50166017806f00b2082c182819280df00bc1b6830501690166017805916da0c1405f4059805e0324045863d0c8a1df41118305039100be0418001019e000404f892f0156020c064808f049e381c1a280b3055e0c54017805908a24e8406280a319060d4c05b4059800202ac18a802f011e06ac02c91bb0199016604780ab0002027c497828f010603247038345016650442f8859100b21f5410b8c83100601bc20795c90ce1027e04f80010192023c12780831c0e0d1412180a1274200ba04fc0ab0002027c06680d30152001405c8315237600ba069c0010106034c055409f8002020c055809f0152034e18880cf869202e2055c0010155027e00080050172381c05180c901060d14059809f19060c5401786c90d12049a066c00118b614ec64040cb9d0614ec71640c5818a4a92042c0850d1a00d495c40c9810603241a48bcc8193264400082fd18950316207968e816f08ec05b40b9971a14ec5c340b78c820cbc14187850cfa20d497940b5953e14ec54e40b3981a14ec60840b187a2334a057cbf50a762f6204fc2af06a61a7c3248595264e0a0c416877f101e1cf4236809e815b04a424292c08133026445b40ab983e14ec61240a9951614ec54740a398c614ec644409d86ae0d541b6409985fa0db204ac28d012a000417e8e06812b09dc002822f00020c14703408f81060d2c047800113a5023e041834b167a020c1a5834905fa) (ReplayFast.packedGroup 6 0x1ac97a93a102c60da40b383bd2a2a00140fc80890d82003c2d58661002e5b14a4f917d068a4fa49c682c10046017c00480bb093600bc233809280d7003c367850f00ae1b2434385bd0452506497a91bb000a003c87b803d255a0204023802100d6014ca1582fd068a081a040c08100d64a8c79283e9226d015e02b800f2cf648245ca800c80af01448dd823100ae08ca004c3f90011022693c96fd00a300a40284079a966070a033c5c704bd01860148aa9000a011c4744051801e01e2027c2a10ced00260c1805100d6002477790a50c42013a014c01b061a00a4033806100360c2c18291bb11e201ac9d488f32856026c1a388828107000c0c5406180360c340fc800100520bfc8dd86c9068e1a1c2dd80610542020a033c047004207e4033408591da0004ade4011808e0042017c3a90b8649cc333892d005e1332040c005008d01d6951804780360c0401c80470d921aac35786950d0e46ec013830717622ea45dc80e30a9e005c5d183bf0a7a12d45d287bf0f8243dc3f28833175e1b642fa859100e901fe007818280074e84001407d85fa006a03dc5070019005600c861f002a0ea4266406f80420014039406b80d601bc039406b800a01ac472407380e601661a48b1700b221f441d853f2e2e21ca03cc073001a0d24364868721ee022203ac2e10ba501ce0008a7280df000419b40698002556202cc001023900a60008028808f136c022c6cf007100fe0028aaa8043008402393a1116100860228021062d00be23b852d25ae510ca484021807e474c01788af00420164ab988a680b30084227803f0a1622b2010c8b311461a8401f802f115e01644548075237622747fe8021115501660228861007e00bc45788b300d2186402c88ab03f603acb2c8ffd0726110a034c02f115e011443086091166228c350803f0c82164cb1c945d0a9235ecb2c405980b200bc457804510c2182445988a30d4201a44538ffd236618f43be873080d31ab403940598b5601e402c404580d201148dd88aa808b01a401f91d311661a7c44e802f115e011445384591ffa0082022c069113a00fc01788af1166142c02288a900de22ac03d86890d5e1274451839300f901ee0348073a80a00fa037c6ad2809011601f80690a16227401788af116601d40228455113d00fe450806f00d222cc03d88a3114200bc457889d007e22a41cd86070a6a148c452834511320d2c039888080fb181c5f3403f80f6228444e9631114611bc8dd88ab007e228c01788af11662294b2c80a52cc900fe44e88a3005e020445588b3005e22bc3508619007e244c2ca87e1101e000416d889680f701a44508523001a14d428496a7114901a602388b0805f00bc03d8069113d01ee017889f0a7a229c0239717116101e644f806f1142142c2a289d90c3a20fa03ac50b268e01d48cb88aa80eb228c350889d00ea5bdc23b9659004101d645186a1113a198401085490bbd01ce350889b06a608f40c0863d0c8a1864b738ec880d315044504059914e14f444f4057a5ea4f7a027cf8d009e3e2202ac7c7012e02447c6804f895e3dc2020d1d30019006600c804102620ff2020c0190082013c09890c51665013e0b581310a5d010600c83410672149c01983390d1605ac19f40338d9200e200cc033081e013c2b5855f068600cc207840b009e091c20180190cea54dc31e819f033a0d0c9f18235068a15240b581690ad20d048e2954501421a54356858b0daa20b403a87f10c5500661a183450066103c2168247003a0064020404f86820ce2020c34101aa4b5c0064033867a14c423b8033086e118c006403386860d1419e852f247614c424183cd090a11dc1a086f501ba01ec3d880190082118c0af824702d200d428683e527ee00ca013c00f00025564013403fa8620df44894027804e003c00d88a7060e2eb2013c01b001e00143e480050036003c18395948037003c000801b004e55646128b8d063a0014547402b8002307c18e8a8a804f006c00780010a7a14fc00685330056009c4de89b9125a2e5487b83130b3a31144d240278002009c3338313183900ae29e853f001e003400080392742474c01589c1137a09d412689d10a9e11dc4dd91bb139217d41bd804f139500ae1a4800f001a006c01c91d327420004015803f17022e645c481770a9e2e0c8dd83d3172217d41df909d02be455a01fc00f001a474c9d0801b00020c4c61891bb183630842a783d3185217d41df804f22ae06f46158035185900ae0008b8f0626309a013c00106922e2c0348b84803700e400b8001001e230c9d091d3119e22fc2a788b90036231401388cb08b25b8c8dd88c6804f000401388c90036231400b88b92742233c00788c323a622fc2a780350d921ab446383d30785009e000801b118a005c45c93a1119e474c45f800f1186153c36486ad118e17d4027401b8002005c00d88bb24f243da00dc001001e14f44614017801a003e000800f0036011c00b88cd2e2e329a00bc00f002e006c023885b0d921ab442a802710a6164442385f5268e21341df86952e2e212c0008927127e00fc1e982df208d009e015801b001e005c023885b108e1b243568855268e21341df868727422174b8b8055004e249c02b8859014e19142fd865722b5015e3e2840f1da100ae00d800f002e011c42d9717018d005e00d800f0072)) (q (ReplayFast.packedGroup 5 0x5c00a805500724e840078027000600bc00d88fb0d4623ec29e8533001a239c02d80370046153cb1c803b11e9005e0018005001e009c017853d001a14fc473866710890056000803c80274ea401c400b80060042003c01d000e5162002c04700070004014800500e6000c1a083690016016c01480570026001400a803509ea0d240ff81832112017c6248161097205a42998018802b005c015400b810600540148057000a01cc3dd800b003d0056002802900e6001403280570026041c3fc8c4903060344287401380ae0004001818b000200e40099347000a005416a800b8062010c0ad800a8063207c3fc401f81ee1eec15c82d6802700e4000834100060da402f9347000a004c2858ab70082041c00a401380020d040018005006200e402f80010682000c1b49347003e0d24009401f800a0b5c15c80f700521fe403940138072001402f80010682000c1b493470f7600a400f800500e60ca40018369068e01340a782451f32004a02fc00500c9015e1a080418002000c0028030807f016c006403b80b6010402b803b00ae00fa02ec059229d016e8e98038807f010401f4059877e017200cc52d0031015e2078018805f011c017405580020152012c2fd00490136002804c80ab011c03b405388b20172028d3a10071013e8dd8038809317d402e404188ee006201fc52b003100f646282fd11e100de4758029007e011a01ac02900e62a3c1838aae803f01cc00f8c48806300a400f402f80fa0082012c029060e01ba011c60700b9006600c8023010a0082011c047003300040028029155a2a341838058802f0c1c03040098112002400b8005000646ec01a8018802f4e84004816b02ca01448dd95150112003c01a8247002e24b4731805b0d9e01041a686670a1d006632f804e802f0024018800f08cd005601480728013014400786cf00f600140448009002a006404396410699005600a86c90d0e16ec00481c52a2a01e4364868900124e8497a8369007a14aa00ac057002a545497a91bb28b1005659d82888013015c97a93a100120da436780050112003c2878023068a012423380630029002600b93a125ea46ec1e980092a2a015c0fb86cf0112003c28796c500be008c024802f004a1eec5ca8466804b07e401b92a300a6009479d90452136437c9c6834516ba01542f64037806e12940bf40379e76411407e909a804746ec00786cf0a1e5b1402f93a107a6001403680750181005ea8a92f5237607dc3678089001e005c36486870b76008c03f803700e21612011c6cf23761b2434393a1004500be891911f00ce05fa011c00f0a1e54dc87b8466802f5af42e140098d9e) (q (ReplayFast.packedGroup 3 0x2400280030022004c93180f7000e0a7c5e7400b808a002c00f803e8017001407b803300320074005800d054a0a9c1349458801b000c025400b800a01140019263003e11ac00b4005809e002c002800d037e002463a9259001b00142de868700650016007800d00060014010805b0046013c0078069002a009c017801b009200dc2a7805907a6455c823816b05c5008e0288003008e008c01288ce8047001402888fa802f008c00b4027808e00b2011c04700aa008402980688013002401c401f8a1200e200cc6ad0071005e01c80050006008400b80092376004c00a802f006e23cc1e9804900b9005e00280030042) (ReplayFast.packedGroup 0 0x800b009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32990 : (runProg 6 (evenMask 217) (s32990,get4 s32990 0) p32990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h79 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s32990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,Z7141,(R u1 Z4 1)⟩,⟨Z974,(R Z4993 u100 100),Z974,Z974⟩,⟨Z1842,Z5409,Z1842,Z1842⟩,⟨Z2675,Z5758,Z2675,Z2675⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4768 u76 76),Z7440,(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z5086,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5489,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z5845,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R (R Z4840 u76 76) u100 100),(R Z7683 u116 116),Z553⟩,⟨(R u28 Z1397 28),Z5185,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2261,(R (R Z5591 u96 96) u100 100),Z2261,Z2261⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z788 79),Z4910,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1692 65),(R Z5314 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z5663 u100 100),Z2489,Z2489⟩,⟨Z3593,Z6928,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7194,(R u65 Z33 65)⟩,⟨(R u28 Z990 28),Z5010,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u46 Z1926 46),(R Z5434 u96 96),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2692,Z5776,Z2692,Z2692⟩⟩,⟨⟨(R u7 Z344 7),(R Z4789 u76 76),Z7483,(R u7 Z344 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5113,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5506,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3030 57),Z5863,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4857 u76 76),(R Z7780 u116 116),(R Z621 u15 15)⟩,⟨(R u28 Z1413 28),Z5212,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2306,(R Z5608 u96 96),Z2306,Z2306⟩,⟨Z3415,Z6851,Z3415,Z3415⟩⟩,⟨⟨Z859,Z4935,Z859,Z859⟩,⟨Z1735,Z5338,Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z5686 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z6980 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u76 76),(R Z7270 u116 116),(R u65 Z68 65)⟩,⟨Z1049,Z5031,Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z5451 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z5796,Z2827,Z2827⟩⟩,⟨⟨Z453,(R Z4805 u76 76),Z7532,Z453⟩,⟨(R u121 Z1279 121),(R Z5129 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5531 u100 100),Z2224,Z2224⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨(R u46 Z665 46),(R Z4873 u76 76),Z7808,(R u46 Z665 46)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5245 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5626 u96 96),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3489,Z6869,Z3489,Z3489⟩⟩,⟨⟨Z904,Z4957,Z904,Z904⟩,⟨Z1779,(R Z5355 u100 100),Z1779,Z1779⟩,⟨(R (R Z2611 u118 118) u122 122),Z5708,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3722,(R Z7014 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z4752 u76 76),Z7362,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1103,Z5052,Z1103,Z1103⟩,⟨Z2055,Z5471,Z2055,Z2055⟩,⟨Z2878,Z5820,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4824 u76 76),Z7627,Z493⟩,⟨(R u28 Z1346 28),Z5154,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z5559,Z2245,Z2245⟩,⟨Z3257,Z6764,Z3257,Z3257⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4889 u76 76),(R Z7842 u116 116),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1591 79),Z5272,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2433,(R Z5643 u96 96),Z2433,Z2433⟩,⟨Z3545,Z6893,Z3545,Z3545⟩⟩,⟨⟨Z941,Z4977,Z941,Z941⟩,⟨Z1824,Z5380,Z1824,Z1824⟩,⟨Z2658,Z5732,Z2658,Z2658⟩,⟨Z3786,Z7059,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7150 u116 116),(R u1 Z12 1)⟩,⟨(R u28 Z978 28),(R Z4997 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z5417,Z1897,Z1897⟩,⟨Z2679,Z5763,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z306 7),(R Z4774 u76 76),Z7457,(R u7 Z306 7)⟩,⟨Z1189,(R Z5090 u100 100),Z1189,Z1189⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z5849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z557,(R (R Z4844 u76 76) u100 100),Z7727,Z557⟩,⟨(R u28 Z1401 28),Z5190,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2274,(R (R Z5595 u96 96) u100 100),Z2274,Z2274⟩,⟨Z3375,(R Z6816 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4916,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5667 u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3609,Z6939,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7206,(R u1 Z37 1)⟩,⟨Z1008,Z5014,Z1008,Z1008⟩,⟨(R u46 Z1933 46),(R Z5438 u96 96),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5780,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u76 76),Z7497,(R u1 Z392 1)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5117 u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2194,(R Z5511 u96 96),Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z5869,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,(R Z4861 u76 76),Z7787,Z632⟩,⟨Z1447,Z5221,Z1447,Z1447⟩,⟨Z2339,(R Z5612 u96 96),Z2339,Z2339⟩,⟨Z3427,Z6855,Z3427,Z3427⟩⟩,⟨⟨Z881,(R Z4940 u100 100),Z881,Z881⟩,⟨Z1755,(R Z5343 u96 96),Z1755,Z1755⟩,⟨Z2556,(R Z5695 u100 100),Z2556,Z2556⟩,⟨Z3658,(R Z6990 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4740 u76 76),Z7278,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5036,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z5456,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z5805,Z2836,Z2836⟩⟩,⟨⟨Z462,(R Z4809 u76 76),Z7538,Z462⟩,⟨(R u28 Z1290 28),(R Z5136 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6732,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z683,(R Z4877 u76 76),(R Z7817 u116 116),Z683⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5251 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2401,(R Z5631 u96 96),Z2401,Z2401⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩,⟨⟨Z909,Z4961,Z909,Z909⟩,⟨Z1791,(R Z5360 u100 100),Z1791,Z1791⟩,⟨Z2620,Z5712,Z2620,Z2620⟩,⟨Z3753,(R Z7020 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4756 u76 76) u100 100),Z7372,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1113 94),Z5058,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5475,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2897,Z5827,Z2897,Z2897⟩⟩,⟨⟨Z517,(R (R Z4828 u76 76) u96 96),Z7639,Z517⟩,⟨Z1381,Z5160,Z1381,Z1381⟩,⟨Z2249,Z5576,Z2249,Z2249⟩,⟨(R (R Z3261 u125 125) u128 128),Z6786,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4895 u76 76),(R Z7848 u116 116),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5276,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u79 Z2440 79),(R Z5648 u96 96),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3550,Z6897,Z3550,Z3550⟩⟩,⟨⟨Z947,(R Z4981 u96 96),Z947,Z947⟩,⟨Z1828,Z5385,Z1828,Z1828⟩,⟨(R Z2662 u116 116),Z5737,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3795,Z7069,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R Z7165 u116 116),(R u1 Z16 1)⟩,⟨Z982,Z5002,Z982,Z982⟩,⟨Z1914,Z5424,Z1914,Z1914⟩,⟨Z2683,Z5768,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z335 7),(R Z4780 u76 76),Z7461,(R u7 Z335 7)⟩,⟨Z1198,Z5096,Z1198,Z1198⟩,⟨(R u46 Z2154 46),Z5497,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2963 121),Z5854,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4848 u76 76) u100 100),Z7770,(R u28 Z563 28)⟩,⟨(R u28 Z1405 28),(R Z5196 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2291 u76 76),(R Z5599 u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3384,Z6822,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4922,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5322,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z5672 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6955,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7258,(R u1 Z43 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5018,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1957,(R Z5442 u96 96),Z1957,Z1957⟩,⟨Z2761,Z5784,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R Z4797 u76 76),(R Z7510 u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5121 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5515 u96 96),Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z6715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4865 u76 76),Z7791,(R u79 Z641 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5233,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5616 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,Z6859,Z3443,Z3443⟩⟩,⟨⟨Z890,Z4945,Z890,Z890⟩,⟨(R Z1759 u100 100),(R Z5347 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5700 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,Z7005,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z161,(R Z4744 u76 76),Z7289,Z161⟩,⟨Z1077,Z5040,Z1077,Z1077⟩,⟨Z2036,Z5463,Z2036,Z2036⟩,⟨Z2853,Z5810,Z2853,Z2853⟩⟩,⟨⟨Z485,(R (R Z4813 u76 76) u96 96),Z7584,Z485⟩,⟨(R u94 Z1320 94),Z5141,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2237,Z5544,Z2237,Z2237⟩,⟨Z3211,Z6743,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z690 94),(R Z4881 u76 76),Z7827,(R u94 Z690 94)⟩,⟨Z1554,Z5263,Z1554,Z1554⟩,⟨Z2413,(R Z5635 u96 96),Z2413,Z2413⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩,⟨⟨Z914,Z4965,Z914,Z914⟩,⟨(R (R Z1815 u67 67) u100 100),Z5371,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2635,Z5716,Z2635,Z2635⟩,⟨Z3763,Z7033,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z267,(R Z4760 u76 76),(R Z7390 u116 116),Z267⟩,⟨(R Z1125 u118 118),Z5072,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z5480,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5836,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4832 u76 76) u96 96),Z7657,(R u79 Z532 79)⟩,⟨(R Z1388 u92 92),Z5173,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,Z5582,Z2253,Z2253⟩,⟨Z3323,(R Z6791 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z770,(R Z4899 u76 76),(R Z7852 u116 116),Z770⟩,⟨(R u28 Z1623 28),Z5290,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2454,(R Z5653 u100 100),Z2454,Z2454⟩,⟨Z3566,Z6902,Z3566,Z3566⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z4985 u96 96),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1832,Z5395,Z1832,Z1832⟩,⟨Z2667,Z5748,Z2667,Z2667⟩,⟨Z3803,Z7075,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7172 u116 116),(R u65 Z22 65)⟩,⟨Z986,Z5006,Z986,Z986⟩,⟨(R Z1922 u69 69),Z5430,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2688,Z5772,Z2688,Z2688⟩⟩,⟨⟨(R u7 Z340 7),(R Z4785 u76 76),Z7470,(R u7 Z340 7)⟩,⟨Z1205,Z5101,Z1205,Z1205⟩,⟨Z2171,Z5501,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z5859,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4852 u76 76),Z7775,Z599⟩,⟨(R u28 Z1409 28),Z5206,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,(R Z5603 u96 96),Z2295,Z2295⟩,⟨Z3390,Z6835,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5326,Z1724,Z1724⟩,⟨(R u121 Z2538 121),(R Z5678 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,Z6973,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3999 u76 76) u96 96),Z7264,(R u65 Z64 65)⟩,⟨Z1030,Z5024,Z1030,Z1030⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5446 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5790,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4801 u76 76) u100 100),Z7515,(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5125 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z5519 u96 96),Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z6719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,(R Z4869 u76 76),(R Z7796 u116 116),Z653⟩,⟨(R u94 Z1476 94),(R Z5237 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5622 u96 96),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3469,Z6865,Z3469,Z3469⟩⟩,⟨⟨Z897,(R Z4953 u96 96),Z897,Z897⟩,⟨Z1763,(R Z5351 u96 96),Z1763,Z1763⟩,⟨Z2596,(R Z5704 u100 100),Z2596,Z2596⟩,⟨Z3716,Z7009,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z165,(R Z4748 u76 76),Z7300,Z165⟩,⟨(R (R Z1098 u30 30) u54 54),Z5046,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,Z5467,Z2047,Z2047⟩,⟨(R (R Z2874 u87 87) u103 103),Z5816,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4818 u76 76),Z7602,(R Z489 u76 76)⟩,⟨Z1341,Z5149,Z1341,Z1341⟩,⟨Z2241,Z5549,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),Z6757,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4885 u76 76),Z7831,(R u79 (R u71 Z733 71) 79)⟩,⟨Z1568,Z5268,Z1568,Z1568⟩,⟨(R Z2426 u15 15),(R Z5639 u96 96),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3527,Z6888,Z3527,Z3527⟩⟩,⟨⟨Z926,Z4971,Z926,Z926⟩,⟨Z1820,Z5376,Z1820,Z1820⟩,⟨Z2652,Z5727,Z2652,Z2652⟩,⟨Z3780,Z7046,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z293,(R Z4764 u76 76),Z7407,Z293⟩,⟨(R u7 Z1139 7),Z5079,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z5484,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z5841,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z547,(R (R Z4836 u76 76) u96 96),Z7668,Z547⟩,⟨(R Z1392 u92 92),Z5178,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2257,(R (R Z5587 u96 96) u100 100),Z2257,Z2257⟩,⟨Z3335,Z6798,Z3335,Z3335⟩⟩,⟨⟨(R Z779 u15 15),Z4904,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u1 Z1666 1),Z5304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z5658 u100 100),Z2463,Z2463⟩,⟨Z3585,Z6919,Z3585,Z3585⟩⟩,⟨⟨Z970,(R Z4989 u96 96),Z970,Z970⟩,⟨Z1836,Z5400,Z1836,Z1836⟩,⟨Z2671,Z5754,Z2671,Z2671⟩,⟨Z3818,(R Z7126 u116 116),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z7142,(R u1 Z5 1)⟩,⟨(R u28 Z975 28),(R Z4994 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨Z2676,Z5759,Z2676,Z2676⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4771 u76 76) u96 96),Z7453,(R Z298 u69 69)⟩,⟨(R u7 Z1148 7),Z5087,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5490,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z5846,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4841 u76 76) u100 100),Z7684,(R u28 Z554 28)⟩,⟨(R u28 Z1398 28),Z5186,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2262,(R (R Z5592 u96 96) u100 100),Z2262,Z2262⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4911,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5315 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z5664 u100 100),Z2498,Z2498⟩,⟨Z3594,Z6933,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3866,Z7195,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z997,Z5011,Z997,Z997⟩,⟨Z1928,(R Z5435 u96 96),Z1928,Z1928⟩,⟨Z2719,Z5777,Z2719,Z2719⟩⟩,⟨⟨Z360,(R Z4790 u76 76),(R Z7484 u116 116),Z360⟩,⟨(R (R Z1231 u72 72) u87 87),Z5114,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5508,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3031 57),Z5864,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4858 u76 76),Z7781,(R Z625 u15 15)⟩,⟨(R u28 Z1414 28),Z5213,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2310,(R Z5609 u96 96),Z2310,Z2310⟩,⟨Z3422,Z6852,Z3422,Z3422⟩⟩,⟨⟨Z864,Z4936,Z864,Z864⟩,⟨Z1743,(R (R Z5340 u96 96) u100 100),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z5691 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z6983,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4737 u76 76),Z7273,(R u65 Z69 65)⟩,⟨Z1067,Z5032,Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5452 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z5797,Z2828,Z2828⟩⟩,⟨⟨Z456,(R Z4806 u76 76),Z7535,Z456⟩,⟨(R u121 Z1280 121),(R Z5132 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5534,Z2225,Z2225⟩,⟨(R u28 Z3091 28),Z6726,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4874 u76 76),(R Z7810 u116 116),(R u46 Z667 46)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5246 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5627 u96 96),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3498,Z6874,Z3498,Z3498⟩⟩,⟨⟨Z905,Z4958,Z905,Z905⟩,⟨Z1782,(R Z5356 u100 100),Z1782,Z1782⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5709,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3742,Z7015,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R Z4753 u76 76),Z7366,(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u94 Z1107 94),Z5053,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2070,Z5472,Z2070,Z2070⟩,⟨Z2884,Z5821,Z2884,Z2884⟩⟩,⟨⟨Z503,(R Z4825 u76 76),(R Z7628 u116 116),Z503⟩,⟨(R u28 Z1347 28),Z5155,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z5566,Z2246,Z2246⟩,⟨(R (R Z3258 u125 125) u128 128),Z6772,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4891 u76 76),Z7843,(R u79 (R u71 Z745 71) 79)⟩,⟨Z1592,Z5273,Z1592,Z1592⟩,⟨(R u79 Z2434 79),(R Z5644 u96 96),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3546,Z6894,Z3546,Z3546⟩⟩,⟨⟨Z942,Z4978,Z942,Z942⟩,⟨Z1825,Z5381,Z1825,Z1825⟩,⟨Z2659,Z5733,Z2659,Z2659⟩,⟨Z3787,Z7060,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,Z7153,(R u1 Z13 1)⟩,⟨(R u28 Z979 28),(R Z4998 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1902,(R Z5419 u100 100),Z1902,Z1902⟩,⟨Z2680,Z5764,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z309 7),(R Z4775 u76 76),Z7458,(R u7 Z309 7)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R u46 Z2141 46),Z5494,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2957 121),Z5850,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4845 u76 76) u100 100),(R Z7728 u116 116),(R u28 Z558 28)⟩,⟨(R u28 Z1402 28),Z5191,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2280,(R (R Z5596 u96 96) u100 100),Z2280,Z2280⟩,⟨Z3376,Z6817,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4918,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5319,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),(R Z5668 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3610,Z6942,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7224,(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),Z5015,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1937,(R Z5439 u96 96),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z5781,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4794 u76 76),(R Z7499 u116 116),(R u1 Z398 1)⟩,⟨Z1235,(R Z5118 u96 96),Z1235,Z1235⟩,⟨Z2196,(R Z5512 u96 96),Z2196,Z2196⟩,⟨(R u121 Z3045 121),Z5871,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z635,(R Z4862 u76 76),Z7788,Z635⟩,⟨Z1458,(R Z5222 u96 96),Z1458,Z1458⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5613 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,Z6856,Z3428,Z3428⟩⟩,⟨⟨Z882,Z4941,Z882,Z882⟩,⟨Z1756,(R Z5344 u96 96),Z1756,Z1756⟩,⟨Z2560,(R Z5696 u100 100),Z2560,Z2560⟩,⟨Z3661,Z7001,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4741 u76 76),(R Z7285 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u69 69),Z5037,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),Z5457,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z5806,Z2848,Z2848⟩⟩,⟨⟨Z473,(R Z4810 u76 76),(R Z7562 u116 116),Z473⟩,⟨(R u28 Z1302 28),(R Z5137 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z5541,Z2232,Z2232⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6733,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u94 Z684 94),(R Z4878 u76 76),Z7823,(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5256 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2402,(R Z5632 u96 96),Z2402,Z2402⟩,⟨Z3505,(R Z6879 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z910,Z4962,Z910,Z910⟩,⟨Z1805,(R Z5361 u100 100),Z1805,Z1805⟩,⟨Z2623,Z5713,Z2623,Z2623⟩,⟨Z3754,(R Z7029 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4757 u76 76),(R Z7375 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5060 u96 96),Z1114,Z1114⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5476,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5830,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4829 u76 76) u96 96),(R Z7641 u116 116),(R Z518 u15 15)⟩,⟨Z1384,Z5163,Z1384,Z1384⟩,⟨Z2250,Z5578,Z2250,Z2250⟩,⟨Z3318,Z6788,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4896 u76 76),(R Z7849 u116 116),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u28 Z1611 28),Z5283,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u79 Z2443 79),(R Z5649 u96 96),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3551,Z6898,Z3551,Z3551⟩⟩,⟨⟨Z952,(R Z4982 u96 96),Z952,Z952⟩,⟨Z1829,Z5388,Z1829,Z1829⟩,⟨(R Z2663 u116 116),Z5738,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3799,Z7070,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,Z7167,(R u1 Z17 1)⟩,⟨Z983,Z5003,Z983,Z983⟩,⟨(R (R Z1919 u69 69) u103 103),Z5425,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2684,Z5769,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z336 7),(R Z4782 u76 76),Z7463,(R u7 Z336 7)⟩,⟨Z1200,Z5097,Z1200,Z1200⟩,⟨(R Z2160 u58 58),Z5498,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5855,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z564,(R Z4849 u76 76),Z7771,Z564⟩,⟨(R u28 Z1406 28),Z5198,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5600 u96 96),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3385,Z6824,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4923,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5673 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z6957 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7261,(R u1 Z45 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5019,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1963,(R Z5443 u100 100),Z1963,Z1963⟩,⟨Z2764,Z5785,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),(R Z4798 u76 76),Z7511,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5122 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z5516 u96 96),Z2212,Z2212⟩,⟨(R u121 Z3055 121),Z6716,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z644,(R Z4866 u76 76),(R Z7792 u116 116),Z644⟩,⟨(R (R Z1471 u30 30) u61 61),Z5234,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5617 u96 96),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,(R Z6861 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z891,Z4946,Z891,Z891⟩,⟨(R Z1760 u100 100),(R Z5348 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5701 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,Z7006,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,(R Z4745 u76 76),Z7294,Z162⟩,⟨Z1079,Z5041,Z1079,Z1079⟩,⟨Z2041,Z5464,Z2041,Z2041⟩,⟨Z2856,Z5812,Z2856,Z2856⟩⟩,⟨⟨Z486,(R (R Z4814 u76 76) u100 100),(R Z7586 u116 116),Z486⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z2238,Z5545,Z2238,Z2238⟩,⟨Z3231,Z6744,Z3231,Z3231⟩⟩,⟨⟨(R u94 Z692 94),(R Z4882 u76 76),(R Z7828 u116 116),(R u94 Z692 94)⟩,⟨Z1557,Z5264,Z1557,Z1557⟩,⟨Z2418,(R Z5636 u96 96),Z2418,Z2418⟩,⟨Z3521,Z6885,Z3521,Z3521⟩⟩,⟨⟨Z915,(R Z4966 u96 96),Z915,Z915⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5373,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2637,Z5717,Z2637,Z2637⟩,⟨Z3775,(R Z7036 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z268,(R Z4761 u76 76),Z7392,Z268⟩,⟨(R u7 Z1132 7),Z5073,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5481,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z5837,Z2914,Z2914⟩⟩,⟨⟨Z535,(R (R Z4833 u76 76) u96 96),(R Z7658 u116 116),Z535⟩,⟨(R Z1389 u92 92),Z5175,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z5583,Z2254,Z2254⟩,⟨Z3326,Z6793,Z3326,Z3326⟩⟩,⟨⟨Z771,(R Z4900 u76 76),Z771,Z771⟩,⟨(R (R Z1630 u30 30) u64 64),Z5296,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2455 46),(R Z5654 u100 100),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3568,Z6909,Z3568,Z3568⟩⟩,⟨⟨(R Z967 u67 67),(R Z4986 u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1833,Z5396,Z1833,Z1833⟩,⟨Z2668,Z5750,Z2668,Z2668⟩,⟨Z3805,Z7078,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7184,(R u65 Z23 65)⟩,⟨(R u28 Z987 28),Z5007,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5431 u96 96) u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2689,Z5773,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4786 u76 76) u96 96),Z7471,(R u7 Z341 7)⟩,⟨Z1207,(R Z5102 u96 96),Z1207,Z1207⟩,⟨Z2177,Z5502,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z5860,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z605,(R Z4853 u76 76),Z7777,Z605⟩,⟨(R u28 Z1410 28),Z5208,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u46 Z2297 46),(R Z5604 u96 96),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3399,(R Z6837 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,(R Z5327 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z5679 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6974,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4733 u76 76),Z7265,(R u65 Z65 65)⟩,⟨Z1032,Z5027,Z1032,Z1032⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5447 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5791,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4802 u76 76),Z7518,Z436⟩,⟨(R u121 Z1274 121),(R Z5126 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z5522 u100 100),Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4870 u76 76),Z7798,Z654⟩,⟨(R u94 Z1479 94),(R Z5239 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5623 u96 96),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,Z6866,Z3471,Z3471⟩⟩,⟨⟨Z899,(R Z4954 u100 100),Z899,Z899⟩,⟨(R Z1764 u100 100),(R Z5352 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5705 u100 100),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3718,Z7010,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z166,(R Z4749 u76 76),Z7303,Z166⟩,⟨(R (R Z1100 u30 30) u54 54),Z5047,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2049,Z5468,Z2049,Z2049⟩,⟨(R (R Z2875 u87 87) u103 103),Z5817,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4819 u76 76),(R Z7603 u116 116),(R Z490 u76 76)⟩,⟨(R u28 Z1342 28),Z5150,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2242,Z5550,Z2242,Z2242⟩,⟨(R (R Z3235 u61 61) u64 64),Z6759,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4886 u76 76),(R Z7832 u116 116),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1574 u15 15),Z5269,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2428,(R Z5640 u96 96),Z2428,Z2428⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩,⟨⟨Z935,Z4972,Z935,Z935⟩,⟨Z1821,Z5377,Z1821,Z1821⟩,⟨Z2655,Z5728,Z2655,Z2655⟩,⟨Z3782,Z7048,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4765 u76 76),Z7414,(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5082,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z5485,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z5842,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4837 u76 76) u96 96),(R Z7680 u116 116),(R u28 Z549 28)⟩,⟨Z1393,Z5180,Z1393,Z1393⟩,⟨Z2258,(R (R Z5588 u96 96) u100 100),Z2258,Z2258⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u15 15),Z4906,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1672 1),Z5305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z5659 u100 100),Z2472,Z2472⟩,⟨Z3586,Z6923,Z3586,Z3586⟩⟩,⟨⟨Z971,(R Z4990 u96 96),Z971,Z971⟩,⟨Z1837,Z5401,Z1837,Z1837⟩,⟨Z2672,Z5755,Z2672,Z2672⟩,⟨Z3822,Z7137,Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R Z7143 u116 116),(R u1 Z6 1)⟩,⟨Z976,(R Z4995 u100 100),Z976,Z976⟩,⟨Z1879,Z5413,Z1879,Z1879⟩,⟨Z2677,Z5760,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4772 u76 76) u100 100),Z7454,(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z5088,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5491,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5847,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z555,(R (R Z4842 u76 76) u100 100),(R Z7687 u116 116),Z555⟩,⟨(R u28 Z1399 28),Z5188,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2269,(R (R Z5593 u96 96) u100 100),Z2269,Z2269⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨Z811,Z4913,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5665 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3596,Z6937,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7198,Z35⟩,⟨Z999,Z5012,Z999,Z999⟩,⟨(R u46 Z1929 46),(R Z5436 u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2735,Z5778,Z2735,Z2735⟩⟩,⟨⟨Z387,(R Z4791 u76 76),(R Z7486 u116 116),Z387⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5115 u96 96) u100 100),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2189,(R (R Z5509 u96 96) u100 100),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z5866,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z626 79),(R Z4859 u76 76),Z7783,(R u79 Z626 79)⟩,⟨(R u28 Z1415 28),Z5215,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2332,(R Z5610 u96 96),Z2332,Z2332⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩,⟨⟨Z869,Z4937,Z869,Z869⟩,⟨Z1744,(R Z5341 u96 96),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z5692 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z6985,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4738 u76 76) u96 96),Z7275,(R u65 Z70 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5034,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5453 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z5799,Z2830,Z2830⟩⟩,⟨⟨Z459,(R Z4807 u76 76),Z7536,Z459⟩,⟨Z1282,(R Z5133 u100 100),Z1282,Z1282⟩,⟨Z2226,Z5537,Z2226,Z2226⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6729 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4875 u76 76),Z7812,(R u46 Z670 46)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5248 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5628 u96 96),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3500,Z6875,Z3500,Z3500⟩⟩,⟨⟨Z906,Z4959,Z906,Z906⟩,⟨Z1787,(R Z5357 u100 100),Z1787,Z1787⟩,⟨Z2613,Z5710,Z2613,Z2613⟩,⟨Z3746,Z7017,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R Z4754 u76 76),Z7367,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨(R (R Z2077 u100 100) u103 103),Z5473,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2885,Z5822,Z2885,Z2885⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4826 u76 76) u96 96) u100 100),Z7634,(R Z514 u15 15)⟩,⟨(R u28 Z1349 28),Z5156,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2247,Z5569,Z2247,Z2247⟩,⟨(R (R Z3259 u125 125) u128 128),Z6774,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4892 u76 76),(R Z7844 u116 116),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1595 79),Z5274,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2437 79),(R Z5645 u96 96),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3547,Z6895,Z3547,Z3547⟩⟩,⟨⟨Z943,(R (R Z4979 u96 96) u100 100),Z943,Z943⟩,⟨Z1826,Z5382,Z1826,Z1826⟩,⟨(R Z2660 u116 116),Z5734,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7061,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7156 u116 116),(R u1 Z14 1)⟩,⟨Z980,(R Z5000 u100 100),Z980,Z980⟩,⟨Z1903,Z5421,Z1903,Z1903⟩,⟨Z2681,Z5766,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),(R Z4776 u76 76),(R Z7459 u116 116),(R u7 Z316 7)⟩,⟨Z1195,Z5094,Z1195,Z1195⟩,⟨(R u46 Z2143 46),Z5495,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2961 121),Z5851,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4846 u76 76) u100 100),(R Z7732 u116 116),(R u28 Z560 28)⟩,⟨(R u28 Z1403 28),Z5192,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2289 u100 100),(R (R Z5597 u96 96) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3378,Z6818,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z828 1),Z4919,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),Z5320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5670 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3611,Z6943,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,Z7234,(R u1 Z39 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5016,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1951,(R Z5440 u96 96),Z1951,Z1951⟩,⟨(R (R Z2744 u54 54) u61 61),Z5782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4795 u76 76),Z7503,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5119 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5513 u96 96),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z5872,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4863 u76 76),(R Z7789 u116 116),(R u79 Z637 79)⟩,⟨Z1461,Z5225,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5614 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3430,Z6857,Z3430,Z3430⟩⟩,⟨⟨Z887,Z4942,Z887,Z887⟩,⟨Z1757,(R Z5345 u96 96),Z1757,Z1757⟩,⟨Z2570,(R Z5698 u100 100),Z2570,Z2570⟩,⟨Z3663,Z7002,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4742 u76 76),Z7287,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5038,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1997 7),Z5458,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z5807,Z2850,Z2850⟩⟩,⟨⟨Z476,(R Z4811 u76 76),(R Z7566 u116 116),Z476⟩,⟨(R (R Z1313 u30 30) u58 58),Z5138,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2233,Z5542,Z2233,Z2233⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6739,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4879 u76 76),Z7824,(R u94 Z686 94)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5258,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2404,(R Z5633 u96 96),Z2404,Z2404⟩,⟨Z3506,(R Z6881 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z911,Z4963,Z911,Z911⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5363,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2632,Z5714,Z2632,Z2632⟩,⟨Z3756,Z7031,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4758 u76 76),Z7378,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1116 94),Z5064,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2083,Z5478,Z2083,Z2083⟩,⟨(R (R Z2900 u54 54) u64 64),Z5831,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4830 u76 76) u96 96),Z7652,(R Z519 u15 15)⟩,⟨Z1385,Z5165,Z1385,Z1385⟩,⟨Z2251,Z5579,Z2251,Z2251⟩,⟨Z3319,Z6789,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4897 u76 76),Z7850,(R u79 Z754 79)⟩,⟨(R u28 Z1612 28),Z5285,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u79 Z2446 79),(R Z5650 u96 96),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3563,(R Z6899 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z958,(R Z4983 u96 96),Z958,Z958⟩,⟨Z1830,Z5389,Z1830,Z1830⟩,⟨(R Z2664 u116 116),Z5741,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3800,Z7073,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7168 u116 116),(R u1 Z18 1)⟩,⟨(R u28 Z984 28),Z5004,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5426,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2685,Z5770,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u76 76),(R Z7466 u116 116),(R u7 Z337 7)⟩,⟨Z1203,Z5099,Z1203,Z1203⟩,⟨Z2164,Z5499,Z2164,Z2164⟩,⟨Z3018,Z5856,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z565 28),(R Z4850 u76 76),Z7772,(R u28 Z565 28)⟩,⟨(R u28 Z1407 28),Z5200,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5601 u96 96),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3386,Z6825,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),(R Z4924 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5324,Z1715,Z1715⟩,⟨(R u57 Z2518 57),(R Z5675 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z6960,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7262,(R u65 Z62 65)⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5444 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5786,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4799 u76 76),Z7513,(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5123 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,(R Z5517 u96 96),Z2214,Z2214⟩,⟨(R u121 Z3056 121),Z6717,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4867 u76 76),Z7793,(R Z650 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5235 u96 96) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5620 u96 96),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩,⟨⟨Z892,Z4950,Z892,Z892⟩,⟨(R Z1761 u100 100),(R Z5349 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5702 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R Z7007 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4746 u76 76),Z7298,Z163⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨Z2042,Z5465,Z2042,Z2042⟩,⟨Z2862,Z5814,Z2862,Z2862⟩⟩,⟨⟨(R Z487 u76 76),(R Z4816 u76 76),Z7597,(R Z487 u76 76)⟩,⟨(R u94 Z1331 94),Z5145,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2239,Z5546,Z2239,Z2239⟩,⟨(R (R Z3232 u61 61) u64 64),Z6749,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u94 Z695 94),(R Z4883 u76 76),Z7829,(R u94 Z695 94)⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨(R Z2423 u15 15),(R Z5637 u96 96),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3522,Z6886,Z3522,Z3522⟩⟩,⟨⟨Z917,Z4968,Z917,Z917⟩,⟨(R (R Z1817 u67 67) u103 103),Z5374,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2638,Z5723,Z2638,Z2638⟩,⟨Z3776,Z7038,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z269,(R Z4762 u76 76),(R Z7393 u116 116),Z269⟩,⟨(R u7 Z1135 7),(R Z5075 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5482,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z5838,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4834 u76 76) u96 96),Z7659,(R u79 Z538 79)⟩,⟨(R Z1390 u92 92),Z5176,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2255,Z5584,Z2255,Z2255⟩,⟨Z3328,Z6794,Z3328,Z3328⟩⟩,⟨⟨Z774,(R Z4901 u76 76),Z774,Z774⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u46 Z2458 46),(R Z5655 u100 100),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3581,Z6911,Z3581,Z3581⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z4987 u96 96),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1834,Z5397,Z1834,Z1834⟩,⟨Z2669,Z5752,Z2669,Z2669⟩,⟨Z3806,Z7103,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,Z7189,(R u65 Z31 65)⟩,⟨(R u28 Z988 28),Z5008,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1924,(R Z5432 u96 96),Z1924,Z1924⟩,⟨Z2690,Z5774,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4787 u76 76) u100 100),(R Z7472 u116 116),(R u7 Z342 7)⟩,⟨Z1208,Z5105,Z1208,Z1208⟩,⟨(R (R Z2183 u110 110) u122 122),Z5504,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z5861,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R Z4855 u76 76),Z7778,Z609⟩,⟨(R u28 Z1411 28),(R Z5209 u96 96),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u46 Z2299 46),(R Z5606 u96 96),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5330,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z5680 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6975,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4734 u76 76),Z7266,(R u65 Z66 65)⟩,⟨Z1044,Z5029,Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5448 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z5793,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4803 u76 76),(R Z7520 u116 116),Z440⟩,⟨(R u121 Z1276 121),(R Z5127 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5525 u100 100),Z2222,Z2222⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,(R Z4871 u76 76),Z7799,Z657⟩,⟨(R u94 Z1481 94),(R Z5240 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5624 u96 96),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,(R Z6867 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z902,Z4955,Z902,Z902⟩,⟨Z1765,(R Z5353 u100 100),Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5706 u100 100),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3719,Z7011,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z4750 u76 76),Z7332,(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5049,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,Z5469,Z2053,Z2053⟩,⟨(R (R Z2876 u87 87) u103 103),Z5818,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z491,(R Z4821 u76 76),Z7613,Z491⟩,⟨(R u28 Z1343 28),Z5152,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2243,Z5551,Z2243,Z2243⟩,⟨Z3254,Z6760,Z3254,Z3254⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4887 u76 76),Z7837,(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1578 u15 15),Z5270,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2430,(R Z5641 u96 96),Z2430,Z2430⟩,⟨Z3531,Z6890,Z3531,Z3531⟩⟩,⟨⟨Z938,Z4973,Z938,Z938⟩,⟨Z1822,Z5378,Z1822,Z1822⟩,⟨Z2656,Z5730,Z2656,Z2656⟩,⟨Z3783,Z7049,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4766 u76 76),Z7425,(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),Z5083,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5486,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z5843,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R Z4838 u76 76) u100 100),Z7681,Z551⟩,⟨(R u28 Z1395 28),Z5181,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2259,(R (R Z5589 u96 96) u100 100),Z2259,Z2259⟩,⟨Z3351,Z6802,Z3351,Z3351⟩⟩,⟨⟨(R Z781 u15 15),(R Z4908 u96 96),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R u1 Z1677 1),Z5310,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2485,(R Z5661 u100 100),Z2485,Z2485⟩,⟨Z3589,Z6924,Z3589,Z3589⟩⟩,⟨⟨(R u28 Z972 28),(R Z4991 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1838,Z5402,Z1838,Z1838⟩,⟨Z2673,Z5756,Z2673,Z2673⟩,⟨Z3823,Z7138,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7144,(R u1 Z7 1)⟩,⟨Z977,(R Z4996 u100 100),Z977,Z977⟩,⟨Z1893,Z5415,Z1893,Z1893⟩,⟨Z2678,Z5761,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z305 7),(R Z4773 u76 76),Z7456,(R u7 Z305 7)⟩,⟨Z1182,(R Z5089 u96 96),Z1182,Z1182⟩,⟨Z2131,Z5492,Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z5848,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4843 u76 76) u100 100),(R Z7703 u116 116),(R u28 Z556 28)⟩,⟨(R u28 Z1400 28),Z5189,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2271,(R (R Z5594 u96 96) u100 100),Z2271,Z2271⟩,⟨Z3359,Z6814,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z4914,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5317,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5666 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3606,Z6938,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7200 u116 116),(R u1 Z36 1)⟩,⟨Z1002,Z5013,Z1002,Z1002⟩,⟨Z1931,(R Z5437 u96 96),Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),Z5779,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4792 u76 76),Z7490,(R u1 Z389 1)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5116 u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2190,(R Z5510 u96 96),Z2190,Z2190⟩,⟨(R u57 Z3033 57),Z5868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4860 u76 76),(R Z7785 u116 116),(R u79 Z629 79)⟩,⟨(R u28 Z1419 28),Z5220,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2336,(R Z5611 u96 96),Z2336,Z2336⟩,⟨Z3425,(R Z6854 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z877,(R Z4939 u96 96),Z877,Z877⟩,⟨Z1746,(R Z5342 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z5693 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3654,Z6988,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4739 u76 76) u100 100),(R Z7276 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5035,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z5454,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,Z5800,Z2833,Z2833⟩⟩,⟨⟨Z461,(R Z4808 u76 76),(R Z7537 u116 116),Z461⟩,⟨Z1288,(R Z5135 u100 100),Z1288,Z1288⟩,⟨Z2228,Z5538,Z2228,Z2228⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6731,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4876 u76 76),(R Z7813 u116 116),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5249 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u46 Z2370 46),(R Z5630 u96 96),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3501,(R Z6876 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z908,Z4960,Z908,Z908⟩,⟨Z1788,(R Z5358 u100 100),Z1788,Z1788⟩,⟨Z2619,Z5711,Z2619,Z2619⟩,⟨Z3752,Z7018,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4755 u76 76) u96 96),Z7370,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1110 94),Z5056,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5474,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2888,Z5826,Z2888,Z2888⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4827 u76 76) u96 96),Z7636,(R Z515 u15 15)⟩,⟨Z1358,Z5157,Z1358,Z1358⟩,⟨Z2248,Z5575,Z2248,Z2248⟩,⟨(R (R Z3260 u125 125) u128 128),Z6784,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4894 u76 76),(R Z7846 u116 116),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1598 79),Z5275,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2439,(R Z5646 u96 96),Z2439,Z2439⟩,⟨Z3548,Z6896,Z3548,Z3548⟩⟩,⟨⟨Z945,(R Z4980 u96 96),Z945,Z945⟩,⟨Z1827,Z5383,Z1827,Z1827⟩,⟨(R Z2661 u116 116),Z5736,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3793,Z7064,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7159,(R u1 Z15 1)⟩,⟨(R u28 Z981 28),(R Z5001 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1905,Z5422,Z1905,Z1905⟩,⟨Z2682,Z5767,Z2682,Z2682⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4777 u76 76),Z7460,(R (R u7 Z317 7) u15 15)⟩,⟨Z1197,Z5095,Z1197,Z1197⟩,⟨(R u46 Z2147 46),Z5496,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2962 121),Z5852,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4847 u76 76) u100 100),Z7769,(R u28 Z562 28)⟩,⟨(R u28 Z1404 28),(R Z5195 u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5598 u96 96),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3382,Z6821,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4920,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5321,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5671 u100 100),Z2507,Z2507⟩,⟨Z3613,Z6950,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7257,(R u1 Z40 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5017,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1954,(R Z5441 u96 96),Z1954,Z1954⟩,⟨Z2757,Z5783,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z418 65),(R Z4796 u76 76),Z7508,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5120 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5514 u96 96),Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4864 u76 76),Z7790,(R u79 Z638 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5229,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5615 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3441,Z6858,Z3441,Z3441⟩⟩,⟨⟨Z888,Z4944,Z888,Z888⟩,⟨Z1758,(R Z5346 u96 96),Z1758,Z1758⟩,⟨Z2576,(R Z5699 u100 100),Z2576,Z2576⟩,⟨Z3666,Z7004,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4743 u76 76),(R Z7288 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5039,Z1076,Z1076⟩,⟨Z2030,Z5460,Z2030,Z2030⟩,⟨Z2852,Z5809,Z2852,Z2852⟩⟩,⟨⟨Z484,(R Z4812 u76 76),Z7581,Z484⟩,⟨(R u94 Z1319 94),Z5140,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2236,Z5543,Z2236,Z2236⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6741,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z689,(R Z4880 u76 76),(R Z7825 u116 116),Z689⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨Z2407,(R Z5634 u96 96),Z2407,Z2407⟩,⟨Z3517,(R Z6883 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z913,Z4964,Z913,Z913⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5366,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2634,Z5715,Z2634,Z2634⟩,⟨Z3757,(R Z7032 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z247,(R Z4759 u76 76),(R Z7381 u116 116),Z247⟩,⟨(R u94 Z1119 94),Z5071,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2086 57),Z5479,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5835,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4831 u76 76) u96 96),Z7656,(R u79 Z531 79)⟩,⟨Z1387,Z5170,Z1387,Z1387⟩,⟨Z2252,Z5580,Z2252,Z2252⟩,⟨Z3322,Z6790,Z3322,Z3322⟩⟩,⟨⟨Z758,(R Z4898 u76 76),(R Z7851 u116 116),Z758⟩,⟨Z1614,Z5286,Z1614,Z1614⟩,⟨(R Z2448 u103 103),(R Z5652 u96 96),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3564,Z6900,Z3564,Z3564⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z4984 u96 96),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1831,Z5390,Z1831,Z1831⟩,⟨Z2665,Z5745,Z2665,Z2665⟩,⟨Z3801,Z7074,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7169,(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z5005,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5429,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2686,Z5771,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z339 7),(R Z4784 u76 76),Z7469,(R u7 Z339 7)⟩,⟨Z1204,Z5100,Z1204,Z1204⟩,⟨Z2166,Z5500,Z2166,Z2166⟩,⟨(R u57 Z3019 57),Z5858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4851 u76 76),(R Z7774 u116 116),(R u28 Z566 28)⟩,⟨(R u28 Z1408 28),Z5201,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5602 u96 96),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3388,Z6832,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),(R Z4925 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5325,Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R Z5676 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z6969 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3997 u76 76) u96 96),(R Z7263 u116 116),(R u65 Z63 65)⟩,⟨Z1027,Z5021,Z1027,Z1027⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5445 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5787,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4800 u76 76) u96 96),Z7514,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5124 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z5518 u96 96),Z2217,Z2217⟩,⟨(R u121 Z3057 121),Z6718,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z652,(R Z4868 u76 76),(R Z7794 u116 116),Z652⟩,⟨(R u94 Z1475 94),(R Z5236 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5621 u96 96),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3447,Z6864,Z3447,Z3447⟩⟩,⟨⟨Z894,Z4952,Z894,Z894⟩,⟨(R Z1762 u100 100),(R Z5350 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5703 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3708,Z7008,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,(R Z4747 u76 76),Z7299,Z164⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨Z2044,Z5466,Z2044,Z2044⟩,⟨(R Z2872 u103 103),Z5815,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4817 u76 76),Z7598,(R Z488 u76 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5146,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2240,Z5548,Z2240,Z2240⟩,⟨(R (R Z3233 u61 61) u64 64),Z6755,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4884 u76 76),(R Z7830 u116 116),(R Z700 u110 110)⟩,⟨Z1566,Z5267,Z1566,Z1566⟩,⟨(R Z2424 u15 15),(R Z5638 u96 96),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3524,Z6887,Z3524,Z3524⟩⟩,⟨⟨Z924,Z4969,Z924,Z924⟩,⟨Z1819,Z5375,Z1819,Z1819⟩,⟨Z2651,Z5726,Z2651,Z2651⟩,⟨Z3778,Z7044,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z291,(R Z4763 u76 76),Z7394,Z291⟩,⟨(R u7 Z1137 7),(R Z5076 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z5483,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z5839,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4835 u76 76) u96 96),Z7667,(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1391 u92 92),Z5177,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2256,Z5586,Z2256,Z2256⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨Z777,(R Z4903 u76 76),Z777,Z777⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5656 u100 100),Z2459,Z2459⟩,⟨Z3582,Z6912,Z3582,Z3582⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4988 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1835,Z5398,Z1835,Z1835⟩,⟨Z2670,Z5753,Z2670,Z2670⟩,⟨Z3809,Z7114,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,Z7193,(R u65 Z32 65)⟩,⟨Z989,Z5009,Z989,Z989⟩,⟨Z1925,(R Z5433 u96 96),Z1925,Z1925⟩,⟨Z2691,Z5775,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z343 7),(R Z4788 u76 76),(R Z7481 u116 116),(R u7 Z343 7)⟩,⟨Z1221,Z5108,Z1221,Z1221⟩,⟨(R (R Z2185 u110 110) u122 122),Z5505,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z5862,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4856 u76 76),Z7779,(R Z620 u15 15)⟩,⟨(R u28 Z1412 28),(R Z5210 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u46 Z2304 46),(R Z5607 u96 96),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,Z6849,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z856 65),Z4930,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5333,Z1734,Z1734⟩,⟨(R u121 Z2544 121),(R Z5685 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z6978,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4735 u76 76),Z7267,(R u65 Z67 65)⟩,⟨Z1046,Z5030,Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5449 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z5794,Z2826,Z2826⟩⟩,⟨⟨Z452,(R Z4804 u76 76),Z7531,Z452⟩,⟨(R u121 Z1277 121),(R Z5128 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R Z5530 u100 100),Z2223,Z2223⟩,⟨Z3069,Z6724,Z3069,Z3069⟩⟩,⟨⟨Z663,(R Z4872 u76 76),(R Z7801 u116 116),Z663⟩,⟨(R Z1499 u125 125),(R Z5241 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5625 u96 96),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3475,Z6868,Z3475,Z3475⟩⟩,⟨⟨Z903,Z4956,Z903,Z903⟩,⟨Z1773,(R Z5354 u100 100),Z1773,Z1773⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5707 u100 100),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3721,Z7012,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z4751 u76 76),(R Z7351 u116 116),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5050,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2054,Z5470,Z2054,Z2054⟩,⟨(R (R Z2877 u87 87) u103 103),Z5819,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4823 u76 76),Z7615,(R Z492 u76 76)⟩,⟨(R u28 Z1344 28),Z5153,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2244,Z5558,Z2244,Z2244⟩,⟨Z3255,(R Z6762 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4888 u76 76),Z7839,(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1579 u15 15),Z5271,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2431 79),(R Z5642 u96 96),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3534,Z6892,Z3534,Z3534⟩⟩,⟨⟨Z940,Z4974,Z940,Z940⟩,⟨Z1823,Z5379,Z1823,Z1823⟩,⟨Z2657,Z5731,Z2657,Z2657⟩,⟨Z3784,Z7055,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4767 u76 76),Z7430,(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z5085,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z5488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z5844,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4839 u76 76) u100 100),Z7682,(R u28 Z552 28)⟩,⟨(R u28 Z1396 28),Z5184,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2260,(R (R Z5590 u96 96) u100 100),Z2260,Z2260⟩,⟨Z3352,(R Z6804 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z783 u15 15),(R Z4909 u100 100),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1689 65),Z5312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z5662 u100 100),Z2487,Z2487⟩,⟨Z3591,Z6925,Z3591,Z3591⟩⟩,⟨⟨Z973,(R Z4992 u100 100),Z973,Z973⟩,⟨Z1839,Z5406,Z1839,Z1839⟩,⟨Z2674,Z5757,Z2674,Z2674⟩,⟨Z3824,Z7140,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32990 ok32990)

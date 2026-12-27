import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960491827272) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 94565516541992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1053958868554301524) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 6272631660065350516762) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 14630469672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 7379517379178834346028) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 114359276273686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3375389) (lf 7969885249331675054128) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 9150593965840568942644) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 118760409858116) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3318163)) (node (node (lf 123708011454621) (lf 15704391786) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 6789095454835348815892) (lf 131407143526599) (lf 131407143526599)) (lf 14630469643))) (node (node (node (lf 1335443) (lf 119856096477274) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1116994970222805032) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8634103170363527299168) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 8781623041275036631066) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 119858310889516) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 7822320301741961707564) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 118757993938976) (lf 1761367) (lf 1761367)) (node (lf 3375405) (lf 8781623061066245931070) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 126457259802696) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 9150485880549023481910) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (lf 3457387)) (node (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545428901930) (lf 7969732111551181389844) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 17046757502))) (node (node (node (lf 13221798021) (lf 136348502524016) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1144024264971190312) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 81373255860236) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040505) (lf 7453277329477995986980) (lf 1040505) (lf 1040505))) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1008900882047959084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270018969750) (lf 108862791794726) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3473723)) (node (node (lf 86322065875085) (lf 126458065109076) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 7822284280641524072506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789603) (lf 6272613637970259607564) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 810742502000967812) (lf 8043645193033766928412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 981894677446475848) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485287) (lf 7674728321559367811092) (lf 140203773485287) (lf 140203773485287)) (lf 125353654517800))) (node (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 125351842578472) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 104463537258516) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178765) (lf 7969930279830390702118) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 126456051843126) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 104465953177656) (lf 119311441764553) (lf 119311441764553)) (lf 3440973)) (node (node (lf 6375596055) (lf 14630649946) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9371900854828492554298) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 7010555458514021908492) (lf 15369543845) (lf 15369543845)) (lf 12214919222)) (node (node (lf 1035927981061849222) (lf 963856089681149980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1144024264971518024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792661942320) (lf 7969822184643240591382) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 98965375549492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159515082828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 864790088797028392) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 9372062998708729348180) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798679) (lf 7969741122048971030554) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 15704342568) (lf 1433745) (lf 1433745)) (node (lf 1387139475112755220) (lf 9371765739143089799212) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 90170288537626) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3522845) (lf 8781505964177399201848) (lf 3522845) (lf 3522845))) (node (node (lf 963870385950048390) (lf 125357211287616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1532077) (lf 1144013269855240244) (lf 1532077) (lf 1532077)) (node (lf 14698561690) (lf 118760544075846) (lf 14698561690) (lf 14698561690)) (lf 3391845)) (node (node (lf 1008911880453079196) (lf 17046683760) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 9371900858127027437632) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023753) (lf 7969687075554907602964) (lf 15504023753) (lf 15504023753)) (lf 15033524320))) (node (node (node (lf 1089541) (lf 1035951068658057312) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 981890277923356712) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1035951067114553440) (lf 7449731147) (lf 7449731147)) (node (lf 16712130777) (lf 6272640672762163413028) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288604689) (lf 128654404042796) (lf 3288604689) (lf 3288604689)) (node (lf 93696104703966975552176150) (lf 900814490990870572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 101166076067876) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244337) (lf 972888576495386698) (lf 3244337) (lf 3244337))) (node (node (lf 8043618171440365453450) (lf 139651399532616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 954863184077553718) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101264080) (lf 7969660049559096819724) (lf 15101264080) (lf 15101264080)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 774704905331245084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1116998268758130752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 6789167512429386874900) (lf 129207851638955) (lf 129207851638955)) (lf 837755296490422283))) (node (node (node (lf 319495) (lf 1144050653250650123) (lf 319495) (lf 319495)) (node (lf 62125695688745) (lf 963886874261880872) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298487312) (lf 93467883945996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991345) (lf 8781478931584518651940) (lf 991345) (lf 991345))) (node (node (lf 14161191059) (lf 12080513076) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1053936878321745964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 130853024677926) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 10805813389) (lf 139652204838996) (lf 10805813389) (lf 10805813389)) (node (lf 12953575609) (lf 7527172404258653405242) (lf 12953575609) (lf 12953575609)) (node (lf 15772442819) (lf 7674566187574735667212) (lf 15772442819) (lf 15772442819)) (lf 112159246352395)) (node (node (lf 8412526040113556504708) (lf 7527172387765978988572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477229061658452036) (lf 1008916275210747976) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 140203773485231) (lf 972858889681436692) (lf 140203773485231) (lf 140203773485231)) (lf 954857688062918700))) (node (node (node (lf 80999653353768227677749252) (lf 10469900316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 136347495825448) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 114359142055956) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7010555475006696325162) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283269) (lf 105565599039546) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 7896107282434980642868) (lf 105565532897460) (lf 105565532897460)) (node (lf 136903762043081) (lf 114361557975096) (lf 136903762043081) (lf 136903762043081)) (lf 3375445)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1144016568390123578) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 7453313345080875483148) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 12483387450)) (node (node (lf 31338833174565) (lf 1008892085954936860) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243971) (lf 1008918474234003532) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 855766398881218582) (lf 811091) (lf 811091)) (lf 100064618741814)))) (node (node (node (node (lf 1335429) (lf 116555749425163) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1144013269854748712) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1008923971792142422) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7305703371390492999706) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 98967589650476) (lf 1695883) (lf 1695883)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 108861986488346) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227941) (lf 7674755362948341383224) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581213) (lf 837769593765707830) (lf 1581213) (lf 1581213)) (node (lf 69825498701915) (lf 13959413840) (lf 69825498701915) (lf 69825498701915)) (lf 3539301)) (node (node (lf 2617548835) (lf 864776894657396764) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 9371909865326282195008) (lf 125907840344261) (lf 125907840344261)) (node (lf 16644882660) (lf 6789122476433113088020) (lf 16644882660) (lf 16644882660)) (lf 15436144742))) (node (node (node (lf 2483200005) (lf 1117015861950873696) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1116998268757737512) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 1117015860944175200) (lf 16040730831) (lf 16040730831)) (node (lf 2089087) (lf 6494019616045590200356) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 100067638165556) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 111061680865316) (lf 135804250415303) (lf 135804250415303)) (lf 3473717)) (node (node (lf 18143888236557) (lf 125358016593996) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866551) (lf 8634085132875273601078) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709555343520) (lf 6272586616372495335436) (lf 123709555343520) (lf 123709555343520)) (lf 3252619)) (node (node (lf 55528357437477) (lf 8412526031313100505116) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 9150503904843137646664) (lf 127008023044291) (lf 127008023044291)) (node (lf 129207784521898) (lf 6789194534027151147028) (lf 129207784521898) (lf 129207784521898)) (lf 1116978477548142603))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (node (lf 62126769446953) (lf 981902372551442472) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 108861046964236) (lf 123709085556937) (lf 123709085556937)) (node (lf 925761) (lf 8781541981979301953572) (lf 925761) (lf 925761))) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 8264961099116549947444) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 104465416306736) (lf 66526426882121) (lf 66526426882121)) (lf 3227975)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 8412616119798322495546) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542276) (lf 7010501415318493364236) (lf 195719848542276) (lf 195719848542276)) (lf 10470121500)) (node (node (lf 88858040197222780681601030) (lf 900805694897848348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 8634112164368642523208) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712696983726) (lf 6789095455934860443670) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 94567329038380))) (node (node (node (lf 112711552868493) (lf 12080021544) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 6862999537914772619308) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 84672461881366) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7674737340853250474026) (lf 3326223) (lf 3326223))) (node (node (lf 954862087049461892) (lf 123157785346106) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136352328261814) (lf 918833287546896436) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 107764890763326) (lf 136904298930377) (lf 136904298930377)) (lf 3490133)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8265042170506912530496) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7969849200743446724620) (lf 16040911075) (lf 16040911075)) (lf 13422878792)) (node (node (lf 1333096279248805924) (lf 9372062967922403770396) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 8043708269824413548682) (lf 1144026463994773580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651)) (lf 102262098051083)))) (node (node (node (node (lf 1597575) (lf 1053959969877868630) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 864793387331960872) (lf 11611234469) (lf 11611234469)) (node (lf 114362968260748) (lf 1144031961552912470) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114783959) (lf 7969849208440028119066) (lf 17114783959) (lf 17114783959))) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 12148056213) (lf 8633941012189639344172) (lf 12148056213) (lf 12148056213)) (node (lf 118761551708308) (lf 101165807632416) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457321) (lf 7969885257028256448574) (lf 3457321) (lf 3457321))) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (node (lf 864793395117523100) (lf 864791191529979958) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 105785658228184424395685918) (lf 6124985642184786214924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457383)) (node (node (lf 11476967587) (lf 1053928081825529884) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8412724209487914467392) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227)) (lf 1138800))) (node (node (node (lf 11074117765) (lf 128652189499498) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 963880277192015912) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1144039658134306916) (lf 1712209) (lf 1712209)) (node (lf 17114775790) (lf 7969759141945038684196) (lf 17114775790) (lf 17114775790))) (node (node (lf 14027202705) (lf 112162266251316) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 963864885774172204) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068102) (lf 93469628776486) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3408183)) (node (node (lf 1279038238836817932) (lf 117661971955796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 1035927977370370102) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 7674539165976971395084) (lf 7181492323) (lf 7181492323)) (lf 3473785)) (node (node (lf 88255274378863047984037892) (lf 819740901605031964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 8486466154184659615816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574827) (lf 7969822183543728963604) (lf 69826572574827) (lf 69826572574827)) (lf 98965375057960))) (node (node (node (lf 352267) (lf 112160655638556) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1035951066443415592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 90169885884436) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227907) (lf 7969822193439333613606) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 8633913994989921583156) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769417) (lf 114361021104176) (lf 66526963769417) (lf 66526963769417)) (lf 3424585)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (node (lf 12953460897) (lf 9150485882748046737466) (lf 12953460897) (lf 12953460897)) (node (lf 195719848296484) (lf 6789167508031340363788) (lf 195719848296484) (lf 195719848296484)) (lf 11543085067)) (node (node (lf 127005875298467) (lf 8634031075386093895708) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 1053952271484534856) (lf 14564335817) (lf 14564335817)) (node (lf 7584211025) (lf 6272631657866327261206) (lf 7584211025) (lf 7584211025)) (lf 864790093830291508))) (node (node (node (lf 7526974222789667537028) (lf 13422362664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 96767089967126) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 7453313364872084783152) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 136351925076026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 8412697181293080428596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570696) (lf 12751454270) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3359067)) (node (node (lf 10625756967207516225552) (lf 139653278580836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 900825486107148352) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 6789077440436839301140) (lf 16040911047) (lf 16040911047)) (lf 14227767307)) (node (node (lf 129204361732267) (lf 981879282806915112) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 9371954912317672259668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763)) (lf 105562176880704))))) (node (node (node (node (node (lf 155659) (lf 1117002668079775816) (lf 155659) (lf 155659)) (node (lf 8633913991695816810634) (lf 1116987273641295912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 9371999948313946046548) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 6493992588950267789338) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 15033172008) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 8264961094718503436332) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 118757322850326) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 8781541988576371720240) (lf 3440925) (lf 3440925))) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911211163) (lf 9371954894725486215220) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 13154107460) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342687)) (node (node (lf 123708011454609) (lf 136355146301546) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926090784102505085681668) (lf 8043735284817523802176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 7010456383720266088468) (lf 131407143297191) (lf 131407143297191)) (lf 14630871130))) (node (node (node (lf 1597587) (lf 1117012563684425818) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 900825483422728232) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 1026943867859796064) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 7969741125347505913888) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 7896107278036934131756) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 91270471270436) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440941) (lf 7969930297422576746566) (lf 3440941) (lf 3440941))) (node (node (lf 6862900449933387776138) (lf 128656283091016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 9371846809433940754486) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 7305577262904345001996) (lf 6510338081) (lf 6510338081)) (lf 3539307)) (node (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1026926275673751616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630361895557480490) (lf 738671709057744916) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 17046683659))) (node (node (node (lf 882795696851353733) (lf 136347495825419) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040452263) (lf 954875276826345512) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 84671790792716) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040497) (lf 7969786163542802956324) (lf 1040497) (lf 1040497))) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9371954890327439704108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 111061815083046) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3506491)) (node (node (lf 10537361557) (lf 128657088397396) (lf 10537361557) (lf 10537361557)) (node (lf 9371810785588483047582) (lf 8043645209526441345082) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772475619) (lf 6789122472035066576908) (lf 15772475619) (lf 15772475619)) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 864776897878818844) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 8412724213885960978504) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994831) (lf 7969876226739257507860) (lf 131407411994831) (lf 131407411994831)) (lf 9329049640))) (node (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 1144039658134208552) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 107762072190996) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 936839988267057190) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 12214730806) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 864790092018352180) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 107764488110136) (lf 136903762043093) (lf 136903762043093)) (lf 3457357)) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1008908578629353530) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 7969786150348663422988) (lf 125909249589412) (lf 125909249589412)) (lf 12214255627)) (node (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 954875278705459276) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 828744801116946454) (lf 974947) (lf 974947)) (lf 1116991671687872523)))) (node (node (node (node (lf 1106053) (lf 1117004865827602443) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 981883680853491752) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 981902374027870294) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798647) (lf 747682206847385626) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 917544) (lf 1695889) (lf 1695889)) (node (lf 12416622771) (lf 7084387488397454164012) (lf 12416622771) (lf 12416622771)) (node (lf 1531270608053633044) (lf 91269800181786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7453367412465659838520) (lf 3178785) (lf 3178785))) (node (node (lf 963870386419851398) (lf 126456722931776) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1532061) (lf 9372062981116543303732) (lf 1532061) (lf 1532061)) (node (lf 14698496154) (lf 13288325190) (lf 14698496154) (lf 14698496154)) (lf 3424613)) (node (node (lf 1008911880453079184) (lf 139654620758136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 8043744292016778559552) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711999689) (lf 6051252713483388846100) (lf 16711999689) (lf 16711999689)) (lf 15301927012))) (node (node (node (lf 1409392645) (lf 123154362925152) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9371981940512506298464) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 6494001601647080685604) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436088337) (lf 11543642156) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 9150485875051465343020) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 104464611000356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 8781623067663315697738) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539877081226) (lf 116561923440716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 8634040096878999814198) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101264032) (lf 5682272791614206427148) (lf 15101264032) (lf 15101264032)) (lf 3359091)) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1144019866925006912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139978) (lf 7453250299084138692628) (lf 130857656139978) (lf 130857656139978)) (lf 963856091493089308))) (node (node (node (lf 581639) (lf 10469310492) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 1026937269984591912) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858317001) (lf 96766418878476) (lf 114912858317001) (lf 114912858317001)) (node (lf 991329) (lf 7969849213937586257956) (lf 991329) (lf 991329))) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1116987273641852972) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 96768432144426) (lf 66526426882133) (lf 66526426882133)) (lf 3178821)) (node (node (lf 10537312397) (lf 119861129461846) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 7822320309438543102010) (lf 12953575601) (lf 12953575601)) (node (lf 15772442787) (lf 7969714092754625363980) (lf 15772442787) (lf 15772442787)) (lf 117656804573195)) (node (node (lf 1026919682631049348) (lf 7822320292945868685340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 9150593976835685220424) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452495) (lf 8781623037976501747732) (lf 140203773452495) (lf 140203773452495)) (lf 963864887317676076))) (node (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 139646433361960) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 118757188632596) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535))) (node (node (lf 810733704834072708) (lf 109963645616186) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 8265042163909842763828) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622493385) (lf 118759604551736) (lf 123709622493385) (lf 123709622493385)) (lf 3391829)) (node (node (lf 10671579287) (lf 128657893703776) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 7527172407557188288576) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 7674674273965792755724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12886007872)) (node (node (lf 31339370061863) (lf 1026906484464451612) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314784459) (lf 1026932872743518284) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059)) (lf 100063074762763)))) (node (node (node (node (lf 1597573) (lf 116557561593940) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 1026920777309929512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 8634112172065223917654) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130775) (lf 7231952423892539605018) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (node (lf 12416622757) (lf 7822284272944942678060) (lf 12416622757) (lf 12416622757)) (node (lf 117112149942421) (lf 90170691190816) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 972878680890736696) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 139650862661696) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482925) (lf 7379562420672666271798) (lf 1482925) (lf 1482925)) (node (lf 69825498701911) (lf 130855843250256) (lf 69825498701911) (lf 69825498701911)) (lf 3359079)) (node (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 981890279399964736) (lf 112713432342661) (lf 112713432342661)) (node (lf 15436906696) (lf 7010483405318030360596) (lf 15436906696) (lf 15436906696)) (lf 15704612970))) (node (node (node (lf 4630683653) (lf 125351842578443) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 1144019866924613672) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1144037459111051360) (lf 13893198023) (lf 13893198023)) (node (lf 8523604031) (lf 6789167521225479897124) (lf 8523604031) (lf 8523604031))) (node (node (lf 14026940557) (lf 102266661453876) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8634031084182186917932) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 114360215797796) (lf 119311441649815) (lf 119311441649815)) (lf 3506485)) (node (node (lf 15944730714125) (lf 126457528238156) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 1008906379606097974) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 6789095450437302304780) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 55528894308389) (lf 810733702350274588) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 8265096218100487585864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071985919098699946) (lf 7453277320681902964756) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116978478823964700))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 1008923970718318632) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724066449) (lf 82473304375316) (lf 114912724066449) (lf 114912724066449)) (node (lf 794689) (lf 936838888755429412) (lf 794689) (lf 794689))) (node (node (lf 14161240211) (lf 109963377180726) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 8412535051706494795828) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 107763951239216) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 8486403096093294919738) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542244) (lf 7453223273088327909388) (lf 195719848542244) (lf 195719848542244)) (lf 1105960)) (node (node (lf 88859811084653856798556166) (lf 9371846795140289593372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1035937872975020104) (lf 14564270279) (lf 14564270279)) (node (lf 1076488969238724782) (lf 7010456384819777716246) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116987273641295883))) (node (node (node (lf 112711552835717) (lf 12214255656) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 87970996813846) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 972870984309342250) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 125356808634426) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136352328261812) (lf 9150503893848021368884) (lf 136352328261812) (lf 136352328261812)) (node (lf 1008925627905638600) (lf 108864402407486) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3539285)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 8412616123096857378880) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 972854491634925580) (lf 15504007367) (lf 15504007367)) (lf 13422911560)) (node (node (lf 1400875) (lf 837764092583575592) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 963886876006727764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635)) (lf 1116994970222805003)))) (node (node (node (node (lf 1204363) (lf 117656804786262) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 954865381221548072) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 1008926170815397978) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783927) (lf 855768597904474138) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695903) (lf 112161729380396) (lf 1695903) (lf 1695903)) (node (lf 828761849185206420) (lf 864785693971841068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972894631594852500) (lf 107762877497376) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3522857) (lf 891817186132803646) (lf 3522857) (lf 3522857))) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 12013838499) (lf 85769423487004) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8634085138372831739968) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 6272631656766815633428) (lf 61030076604459) (lf 61030076604459)) (lf 16644104312))) (node (node (node (lf 13221601413) (lf 1117021358502264843) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 1008916274136809512) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 1144040757645934694) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204243271870) (lf 6789194542823244169252) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 96768163708966) (lf 972895731106496662) (lf 972895731106496662)) (lf 3359035)) (node (node (lf 88521223397525) (lf 119860995244116) (lf 88521223397525) (lf 88521223397525)) (node (lf 7084410014100092207262) (lf 1053942375879884854) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 7969687071156861091852) (lf 15504023779) (lf 15504023779)) (lf 3539321)) (node (node (lf 125905692565667) (lf 837755300114546716) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 963880278936961096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 828743701605318676) (lf 69826572574823) (lf 69826572574823)) (lf 100064618266664))) (node (node (node (lf 614411) (lf 116558702215196) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 1053965465221333032) (lf 105564995961004) (lf 105564995961004)) (node (lf 8265082710607389065360) (lf 91269397528596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260675) (lf 7969849215037097885734) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 119858981978166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 837768494254080052) (lf 66524816023605) (lf 66524816023605)) (node (lf 103972048137830297584173128) (lf 118759067680816) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3457353)) (node (node (lf 4228112411) (lf 123159932829786) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 9371846811632964010042) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 7010528436916257636364) (lf 15369789637) (lf 15369789637)) (lf 11543863340)) (node (node (lf 127005875364007) (lf 954848890426392604) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 9150639012831959007304) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584210993) (lf 6493992586751244533782) (lf 7584210993) (lf 7584210993)) (lf 1026919680415924276))) (node (node (node (lf 7527046280383705464964) (lf 13690830888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6863008549520194945170) (lf 9371756731943835041836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 101165136543766) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 7674674293757002055728) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 139650460008506) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 981883682330198068) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454554312) (lf 130854635290686) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3440987)) (node (node (lf 123705863954589) (lf 15435956326) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 6051225691885624573972) (lf 16040911015) (lf 16040911015)) (lf 14228217940)) (node (node (lf 129204227498147) (lf 1008900880973791272) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 1026937270790029396) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7674566195271317061658) (lf 1728691) (lf 1728691)) (lf 105560632983563))))) (node (node (node (node (node (lf 548875) (lf 1144024265575612488) (lf 548875) (lf 548875)) (node (lf 8633913990596238000266) (lf 1144008871808172072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 1117009263874408532) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147479) (lf 6789140494130157486106) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 15301640232) (lf 1187975) (lf 1187975)) (node (lf 11363446580124630417428) (lf 8412535047308448284716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 10067099670) (lf 48933972254741) (lf 48933972254741)) (node (lf 3473693) (lf 8781623053369664536624) (lf 3473693) (lf 3473693))) (node (node (lf 819742003734659206) (lf 119859653066816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581243) (lf 1026919678603984948) (lf 1581243) (lf 1581243)) (node (lf 120410684874907) (lf 130855037943876) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 864779649745649808) (lf 139653681234026) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713432342723) (lf 954868681635692608) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 7305604288900155785236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 15033491552))) (node (node (node (lf 1597603) (lf 1144034161448697946) (lf 1597603) (lf 1597603)) (node (lf 11611185293) (lf 954868679756480552) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 9371972933313251541088) (lf 5302214727) (lf 5302214727)) (node (lf 8120901689) (lf 7969786161343779700768) (lf 8120901689) (lf 8120901689))) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 93469494558756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 8781587036667273412678) (lf 3457325) (lf 3457325))) (node (node (lf 8043492070650799079562) (lf 13422690376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117051) (lf 8265060179407863906358) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 12013887651) (lf 8412490002516081475612) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1035933474928508992) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962059) (lf 7969741118750436147220) (lf 131407411962059) (lf 131407411962059)) (lf 85764591550475))) (node (node (node (lf 1105927) (lf 139647037456496) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 1008918473160097832) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 87970325725196) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040481) (lf 792723700679311396) (lf 1040481) (lf 1040481))) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8634103141776224976940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 114360350015526) (lf 1777753) (lf 1777753)) (lf 3522875)) (node (node (lf 88521223348365) (lf 14227996756) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371806279240076607646) (lf 864793390553235514) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 7010483400919983849484) (lf 15504007363) (lf 15504007363)) (lf 1105931)) (node (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 8486511190180933402696) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 7969885233938512265236) (lf 131407411994799) (lf 131407411994799)) (lf 136347495235595))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 126451354222632) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 108861583835156) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 8781623047872106397734) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 136351656640566) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 108863999754296) (lf 123709622509769) (lf 123709622509769)) (lf 3490125)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 9371954898024021098554) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7010591487311040937996) (lf 1892455) (lf 1892455)) (lf 12214951990)) (node (node (lf 8486322024707295297670) (lf 8486511165991677591580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8412724216084984234060) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 7305766419586253045782) (lf 974931) (lf 974931)) (lf 1144013270727770164)))) (node (node (node (node (lf 1138821) (lf 1117004867103031372) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1008905279020367912) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9371927891819419615318) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 6789167515727921758234) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 16643981352) (lf 1302667) (lf 1302667)) (node (lf 101716973740197) (lf 7822257251347178405932) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522401300) (lf 101165404979226) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211553) (lf 7674728341350577111096) (lf 3211553) (lf 3211553))) (node (node (lf 7896026205551422750854) (lf 128655746220096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581237) (lf 7379535399074901999670) (lf 1581237) (lf 1581237)) (node (lf 120410617757850) (lf 130855172161606) (lf 120410617757850) (lf 120410617757850)) (lf 3457381)) (node (node (lf 1008911880453062800) (lf 774704900767809564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 8634040102376557953088) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983305) (lf 6125039689778361270292) (lf 16711983305) (lf 16711983305)) (lf 15301640203))) (node (node (node (lf 2483134469) (lf 123152819290123) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 1053947873035026472) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1053965465624068192) (lf 14027448523) (lf 14027448523)) (node (lf 16711884985) (lf 6789149506826970382372) (lf 16711884985) (lf 16711884985))) (node (node (lf 5436219409) (lf 136350985551916) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 107763145932836) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391797) (lf 972891875030270032) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 117661435084876) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 963870383332311094) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101198496) (lf 6051225687487578062860) (lf 15101198496) (lf 15101198496)) (lf 3391859)) (node (node (lf 55528357404707) (lf 7084360458003596869660) (lf 55528357404707) (lf 55528357404707)) (node (lf 118210990497987) (lf 9372062987713613070400) (lf 118210990497987) (lf 118210990497987)) (node (lf 130857656139946) (lf 7674611227969055965204) (lf 130857656139946) (lf 130857656139946)) (lf 85769423388683))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 116555749425192) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 101164465455116) (lf 123709085573325) (lf 123709085573325)) (node (lf 991297) (lf 7674728330355460833316) (lf 991297) (lf 991297))) (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1144008871808729132) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 101166478721066) (lf 53332287348809) (lf 53332287348809)) (lf 3227973)) (node (node (lf 720662262378037388) (lf 123159664394326) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575585) (lf 7896107285733515526202) (lf 12953575585) (lf 12953575585)) (node (lf 8634112179769926238370) (lf 6125057699778824273932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 10470088732)) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1026930673720262728) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 5903651740395191353366) (lf 140203773452463) (lf 140203773452463)) (lf 1026915282100977708))) (node (node (node (lf 81000834017446539126980612) (lf 139648446742556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1144050653250650152) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 9932881940) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 8781478934883053535274) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 116560715481146) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780468) (lf 900818889037381684) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930389) (lf 12348801080) (lf 136904298930389) (lf 136904298930389)) (lf 3424597)) (node (node (lf 12819095707) (lf 15033303136) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 7969822179145682452492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 12885426187)) (node (node (lf 31339370061861) (lf 1035913683719208988) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314800843) (lf 9150621000632472748108) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 8781623039076013375510) (lf 679987) (lf 679987)) (lf 100064887177270)))) (node (node (node (node (lf 1204359) (lf 1117009263874179083) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 1053942375476805672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362968260804) (lf 1035945569556414550) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712130743) (lf 7969822186842263846938) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (node (lf 12416622741) (lf 8043645201829859950636) (lf 12416622741) (lf 12416622741)) (node (lf 119311307415701) (lf 91270202834976) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 8781623057767711047736) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 112163608428616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482909) (lf 8043645207327418089526) (lf 1482909) (lf 1482909)) (node (lf 69825364451415) (lf 14496284760) (lf 69825364451415) (lf 69825364451415)) (lf 3408231)) (node (node (lf 2886000675) (lf 1008892084880736284) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 9150566950839874437184) (lf 125908377215173) (lf 125908377215173)) (node (lf 16644882632) (lf 7305631310497920057364) (lf 16644882632) (lf 16644882632)) (lf 1106032))) (node (node (node (lf 4630814725) (lf 1117018059967332363) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 918844280247222312) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7010528450110397169700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879587985) (lf 105565196386356) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 954857686519414828) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 118758262374436) (lf 135804250415255) (lf 135804250415255)) (lf 3522869)) (node (node (lf 18143888187405) (lf 13691125836) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 9150593966940080570422) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 55528894341157) (lf 9150395794262824747036) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 954873079682203720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8781442893991406600212) (lf 1957999) (lf 1957999)) (lf 94567328481320))) (node (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 1144031961552699432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 84672327663636) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 972867685774458916) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 819754095744565300) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 108863462883376) (lf 66526963769429) (lf 66526963769429)) (lf 3342663)) (node (node (lf 4228128799) (lf 14362214486) (lf 4228128799) (lf 4228128799)) (node (lf 12953526449) (lf 8633977048683239768122) (lf 12953526449) (lf 12953526449)) (node (lf 1603336999258325028) (lf 7969732107153134878732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 327691)) (node (node (lf 88859811120685952352403462) (lf 8265060165114212745244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 9150620998433449492552) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712696787118) (lf 693636812295585814) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1116987274916986924))) (node (node (node (lf 112711552966797) (lf 12482723880) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 8043591158634331406380) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 90170020102166) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 8781623050071129653290) (lf 3211543) (lf 3211543))) (node (node (lf 954862087519248516) (lf 126456320278586) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 954862084565925940) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 114361960628286) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178841)) (node (node (lf 53330676293661) (lf 15301738596) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 8486403099391829803072) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 8781623033578455236620) (lf 15504007335) (lf 15504007335)) (lf 13691347020)) (node (node (lf 58827831877675) (lf 864785690750451752) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1008922872280514644) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 6789122479731647971354) (lf 2023603) (lf 2023603)) (lf 963875882433953856)))) (node (node (node (node (lf 1335435) (lf 1117010364392734806) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 1026922976333217832) (lf 11611234445) (lf 11611234445)) (node (lf 114362968211596) (lf 1144034160576168026) (lf 114362968211596) (lf 114362968211596)) (node (lf 16577781975) (lf 8781541976481743814682) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 108862389141536) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195179) (lf 7969903271426765963326) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 6789068428839538032652) (lf 53332690018385) (lf 53332690018385)) (lf 3391851)) (node (node (lf 15235063971) (lf 6641602571436743295004) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 1008911877164236864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098570) (lf 6493992585651732906004) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 16643981323))) (node (node (node (lf 11074183301) (lf 1117021359777448042) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 1026930672914726952) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 1144042956669190250) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114775742) (lf 7010555471708161441828) (lf 17114775742) (lf 17114775742))) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 8486511174787770613804) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 101166210285606) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391803)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751548590) (lf 1144014369366868022) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15772459235) (lf 6051252709085342334988) (lf 15772459235) (lf 15772459235)) (lf 3187075)) (node (node (lf 125906229436579) (lf 9150422815860589019164) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 9150548940839411433544) (lf 1646665) (lf 1646665)) (node (lf 62129856897103) (lf 7969849205141493235732) (lf 62129856897103) (lf 62129856897103)) (lf 117656804573224))) (node (node (node (lf 1155211) (lf 117658213859356) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 123152819290152) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 96766955749396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 10182981059645083369476) (lf 123157516910646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 9371783757939645825076) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 11811930160) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3244363)) (node (node (lf 6375596059) (lf 125358956118106) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 9150503897146556252218) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789605) (lf 7453250294686092181516) (lf 15369789605) (lf 15369789605)) (lf 12080701492)) (node (node (lf 819750800901554310) (lf 9150539909450900865052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 9371999941716876279880) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7969732112650693017622) (lf 62129856716849) (lf 62129856716849)) (lf 98963563118599))) (node (node (node (lf 7527046286980976582794) (lf 14227767336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 6863008545114027376684) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 107762206408726) (lf 14698569923) (lf 14698569923)) (node (lf 3195163) (lf 8781478938181588418608) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 109964048269376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 8412724202890844700724) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 108864805060676) (lf 1794139) (lf 1794139)) (lf 3539291)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 9371846814931498893376) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 6125012668180596998164) (lf 16577781959) (lf 16577781959)) (lf 14362402902)) (node (node (lf 129205167022243) (lf 1026915279751708712) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8634112170965712289876) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 7969714100451206758426) (lf 135255098540210) (lf 135255098540210)) (lf 105562445316160))))) (node (node (node (node (node (lf 548883) (lf 963882479503720524) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 819754091852234792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 1144030862041284692) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 819749697698054188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 87971265249306) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3490077) (lf 7969849224932702535736) (lf 3490077) (lf 3490077))) (node (node (lf 963857191810515078) (lf 123158187999296) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1532085) (lf 1116991671688364084) (lf 1532085) (lf 1532085)) (node (lf 14698561738) (lf 114362497499206) (lf 14698561738) (lf 14698561738)) (lf 3375461)) (node (node (lf 1008894837821505680) (lf 16643981424) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711999717) (lf 7674539170375017906196) (lf 16711999717) (lf 16711999717)) (lf 15033171979))) (node (node (node (lf 7158066364012550996100) (lf 1026943869671735392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 963875879145439272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 8634112177562782056544) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264353848) (lf 7969849211738563002400) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 8486403088396713525292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 96768029491236) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 972886377472131142) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539944263818) (lf 136352864600136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 918834387058524214) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 7674512144379207122956) (lf 123709622460577) (lf 123709622460577)) (lf 3441009)) (node (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1053947873438023744) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 6494019607249497178132) (lf 131407411765419) (lf 131407411765419)) (lf 819740897712504843))) (node (node (node (lf 188423) (lf 139646433361931) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1026932871938015272) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 90169349013516) (lf 62127843385361) (lf 62127843385361)) (node (lf 1040449) (lf 7010591500505180471332) (lf 1040449) (lf 1040449))) (node (node (lf 12013707411) (lf 128654940913716) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1026915280557473836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 118758396592166) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 10805813397) (lf 136353669906516) (lf 10805813397) (lf 10805813397)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (lf 100064618266635)) (node (node (lf 1026919682161262724) (lf 9371810766343270563868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460473106039095364) (lf 8634085142770878251080) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485263) (lf 7674755343157132083220) (lf 140203773485263) (lf 140203773485263)) (lf 810742500255236140))) (node (node (node (lf 42334217805837) (lf 128653330300956) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 128650377510952) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 111060607123476) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 6789194546121779052586) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184565) (lf 9371810779537410097204) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930391) (lf 111063023042616) (lf 136904298930391) (lf 136904298930391)) (lf 3342673)) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1026922977138868282) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7231952416195958210572) (lf 61029808136231) (lf 61029808136231)) (lf 12482723851)) (node (node (lf 26940786663461) (lf 8634085118581622439964) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 8486511192379956658252) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 7969849206241004863510) (lf 974899) (lf 974899)) (lf 837769590141796363)))) (node (node (node (node (lf 1204357) (lf 1144026464867303500) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 98963563118632) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 8412724221582542372950) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114800375) (lf 7010528444612839030810) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 17046683688) (lf 1433739) (lf 1433739)) (node (lf 101716973740181) (lf 8412553061706957799468) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 104463939911706) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 7969885253729721565240) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 12885819456) (lf 1269787) (lf 1269787)) (node (lf 1581229) (lf 8264979114614571089974) (lf 1581229) (lf 1581229)) (node (lf 53332690034775) (lf 118761215164496) (lf 53332690034775) (lf 53332690034775)) (lf 3506533)) (node (node (lf 1335331) (lf 810733698323644444) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 963875880890449984) (lf 117111747322053) (lf 117111747322053)) (node (lf 136354878750920) (lf 6272613642368306118676) (lf 136354878750920) (lf 136354878750920)) (lf 15301959780))) (node (node (node (lf 4630618117) (lf 123154631360608) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 105560632983592) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 9371999954911015813216) (lf 14027448519) (lf 14027448519)) (node (lf 136905708208312) (lf 7969741127546529169444) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 108862657576996) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424565) (lf 1071975465952723032) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 123158993305676) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 981884781841825846) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709555343520) (lf 6125012663782550487052) (lf 123709555343520) (lf 123709555343520)) (lf 3424627)) (node (node (lf 29140078370853) (lf 7822230220953321111580) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 918844282663174216) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857655943338) (lf 8781415872393642328084) (lf 130857655943338) (lf 130857655943338)) (lf 85771236016156))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 1144030862041055272) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 107761535320076) (lf 123709085573321) (lf 123709085573321)) (node (lf 925793) (lf 7969885242734605287460) (lf 925793) (lf 925793))) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 7896026217641687826484) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 101166881374256) (lf 66526963769431) (lf 66526963769431)) (lf 3162439)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8265042167208377647162) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069)) (lf 10469212171)) (node (node (lf 56628540153895) (lf 8412616103305648078876) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 9150611991234194735176) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144045712696983758) (lf 6272586621870053474326) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1053936880133685292))) (node (node (node (lf 112710479126669) (lf 11543085096) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 6715425585324827770924) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 130851816718356) (lf 14430150867) (lf 14430150867)) (node (lf 3293455) (lf 7969849217236121141290) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136351858475188) (lf 9371846808334429126708) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762026697) (lf 130854232637496) (lf 136903762026697) (lf 136903762026697)) (lf 3473749)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 7896107289032050409536) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 8781478918390379118604) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 12886040640)) (node (node (lf 10920724719606218145828) (lf 1144000075715706908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 6051252716781923729434) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900822189384204346)))) (node (node (node (node (lf 1335431) (lf 1008923973335646294) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 100063074762792) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 1053959968065929302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783975) (lf 828747000140202010) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 105564659515436) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 8412580083304722071596) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761551708356) (lf 96767761055776) (lf 118761551708356) (lf 118761551708356)) (node (lf 3408169) (lf 7969876249829001691198) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 116561655005256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 8265006136212335362102) (lf 1417373) (lf 1417373)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424615)) (node (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 9371927879724791709760) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644866248) (lf 7674566191972782178324) (lf 16644866248) (lf 16644866248)) (lf 917515))) (node (node (node (lf 10000375941) (lf 1144039659006836836) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 954873077803057192) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1053967664647323748) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388927) (lf 7453250307880231714852) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14027071633) (lf 109963242962996) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 9371900847131911159852) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 11006623780) (lf 118211661586583) (lf 118211661586583)) (lf 3359031)) (node (node (lf 1279039888305635348) (lf 136353133035596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551833775) (lf 1026920778115612726) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 55528357404677) (lf 8264961085922410414108) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486466154191170060422) (lf 9150539933640156676168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929895) (lf 7674674278363839266836) (lf 62129856929895) (lf 62129856929895)) (lf 98965106622504))) (node (node (node (lf 221195) (lf 109961632350236) (lf 221195) (lf 221195)) (node (lf 91882494582086001678942224) (lf 1026943867054456872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085524113) (lf 87970862596116) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 8781623046772594769956) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 7084387492795500675124) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 111062486171696) (lf 66526426865737) (lf 66526426865737)) (lf 3408201)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (node (lf 12953526433) (lf 900822187572265018) (lf 12953526433) (lf 12953526433)) (node (lf 1603336999258325028) (lf 7969741114352389636108) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1138728)) (node (node (lf 100617059360931) (lf 8412634117704157593628) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270277) (lf 9371981927318366765128) (lf 14564270277) (lf 14564270277)) (node (lf 1144045712428351662) (lf 7010483406417541988374) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 837768496066019380))) (node (node (node (lf 6346382602072256233604) (lf 12885426216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 91269531746326) (lf 14698602707) (lf 14698602707)) (node (lf 3227927) (lf 7010591507102250238000) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 12483166266) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 963869283820683316) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530504) (lf 118760007204926) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342681)) (node (node (lf 10625756950164884652048) (lf 136354743648356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8633977051981774651456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 5682272796012252938260) (lf 16577847527) (lf 16577847527)) (lf 14228185172)) (node (node (lf 90068884478223274941366282) (lf 900814488306286632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 9150593983432754987092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859795) (lf 7010483408616565243930) (lf 1859795) (lf 1859795)) (lf 1026926277485690944)))) (node (node (node (node (lf 1597579) (lf 119854284357643) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 102262098051112) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 9372063002007264231514) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 972862188216320026) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 117659287601196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638441930791) (lf 9371810775139363586092) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761551593620) (lf 114359947362336) (lf 118761551593620) (lf 118761551593620)) (node (lf 3309867) (lf 972881979425620030) (lf 3309867) (lf 3309867))) (node (node (lf 120409073901723) (lf 125357748158536) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 900819988549009462) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (lf 3441003)) (node (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 9150593972437638709312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098538) (lf 7453223277486374420500) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 16644137080))) (node (node (node (lf 13221666949) (lf 1144042957541720170) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 109958679560232) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1144050653250650224) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114710206) (lf 7305703376888051138596) (lf 17114710206) (lf 17114710206))) (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8634085127377715462188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 107763280150566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440955)) (node (node (lf 10805813403) (lf 125358553464916) (lf 10805813403) (lf 10805813403)) (node (lf 9371810785588751548574) (lf 7379562422871689527354) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789635) (lf 6125039685380314759180) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 125906229436549) (lf 9371783744745506291740) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 9371909869724328706120) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 7453367392674450538516) (lf 69826438324327) (lf 69826438324327)) (lf 125353386082344))) (node (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 1144037459110920232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 101165002326036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645553156100) (lf 125356540198966) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023593) (lf 8043645206227906461748) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509781) (lf 130853695766576) (lf 123709622509781) (lf 123709622509781)) (lf 3375437)) (node (node (lf 4228112407) (lf 126458467762266) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 954865383100809274) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 7969759128750899150860) (lf 125909316706469) (lf 125909316706469)) (lf 12080734260)) (node (node (lf 1035923583015338118) (lf 8634040082585348653084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1117002666804641864) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 7969741119849947774998) (lf 7583965233) (lf 7583965233)) (lf 98963563118603))) (node (node (node (lf 7527046286980775231620) (lf 14362001448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579237) (lf 7084369473998944649260) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 108861718052886) (lf 14698569875) (lf 14698569875)) (node (lf 3244315) (lf 7674737344151785357360) (lf 3244315) (lf 3244315))) (node (node (lf 100615985488019) (lf 112163071557696) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325083) (lf 1008905280094470196) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 114362363281476) (lf 52232909840411) (lf 52232909840411)) (lf 3162463)) (node (node (lf 123705863938193) (lf 139653412798566) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 918839884616663104) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 6272586620770541846548) (lf 15503777959) (lf 15503777959)) (lf 14362001419)) (node (node (lf 6862972516324592599178) (lf 1053936877918584872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1035944470044786772) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 8781370839695903424538) (lf 2023543) (lf 2023543)) (lf 109960223391816))))))
set_option maxRecDepth 524288 in
private def p25716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3de6270846f1e0d3dde0bb806b1eeb198c3464f7386d60e8a15ec2bd057617f27b8c53d0b6107de10781f69edf09a417c4f6d885e0eca7b5c3cd07653da62bc83ba9ecf00941d04f459db20712771c62d09ed3b863a1833a9dbf17bc3554743848a18e20cec1c1033a16c239fc365079a0e8a39bc039015e08940a4c14900ed1a7e2b083a284af02cc209807a83ef00b40c980690d3e07da12ac2570ca209521b5c36b06d217f2398c33b067a0914396c6190c711cae35b86aa858f041c31082c0857f0afc2fa82c68ccf0154333472980921cb2390c0511dbd1c6e1b68ee08e2f08bc7a2470b807a3b8a07bc15301ed074602481d080db015403641f780b207da08bc057022d01a602a80688753012c1d443ab80960eaa0eac04903a9074e02481d281f3011c07c40fb808e03ea1f0c05b07c101ae02a806a8df31cdc37c47058e6e1c5a36cc7370db11b2639b870a8cb31cc432c46918e621a42362c6c90d891ad636486b48d4f1b24353469b8d921a6a344c6c90d111bc638286f08dcb1c1437246878e0a1a1a38cc7290e411c4e39487188dc71ca437146db8e521b6a386c7290e1917be3a185ee8e071d0c38d46f78e861c4a363c6c70e05196e36386f68caf1cfc32b45ef8e5617ba004c65b0011196632c80088caf195c0044f65807a03aa08ac15102293c163098f048d9701843654291807a0a42774c0611dd10fc603183f080ff017403f407b80ba01ea0eec04f03b90fce03183f287ef018c1fb41e5809e07920f0c04f03c1077e02781de83c7013c0f1420780c2081a0ffc06103fd08060308200840701841014ec180c23b02102c06104090ed602883b4820b0134082410b809a042a086c04d021901e602e807880ef017403b407d80ba01f2084c04d0211041e02681069d77017c75d412580be0492091c05f024504a602f8128876f01441db43b980a20ee21d9c05107653b5e1b68ed69d6b013c75a4f6382ce3c7e0268f1e822b015c05f812f02293d862a480269ebf085c7aec6b10d4b1ca43524ad992862b627adc04d02ce04127acc52703110eee02883ba9eaf18b427c4f1583d6335a333c22b014a3c54106866681ef02f407b4f53809e3d4a7aac19703893b0e0308ec28cff012433f4f538af6077a7a8c12d03093d3e34a871487eb018c1fa4f21816a061a040c0811e4203e27a6c0b11e910fe603183f89e97299453385bf14d53d260278235013d3d160ad80571e893d1e045809d04b93d1606082a501f919c633880809e2f021c3a0c09904b91cb678b81d28d2b1d0439685ee8ccf01a433386949e7f082412c467f8182056402c82f7054a045479f86770cfd3d0e04e845e8d9b1cc436646d58d8e1b527a0c34f04c13c067808f34843700e410d819903813cfe06080f69e5711a428785008d5b1d0435649858c82261235ec7410d791c0604382608d3f1a7c333c7010ccd1b9e02e80b104423caa32fc65f0dcd3cf646389439286035c43346998d621ca434c4f3b89ce14aa337c66f01011bae3a086ea9e7309a41414f3784d20bea79ac2690501051605781449e6710c404f4f13810e023478945d58116175278cc04d02de3c6234ec2691e6519ae0fb80810cd61a72349c7310d2503f602380811e4203f2799c2811dee0bea35dc7430d753cc605b852703153cbe04d83448d5b1ab414046638e7e198a796c5531e3717bc78d87069e5700e403b4f298daa197e040865f0ce119b633680808da31cc43684f27808e03da792c0631e4710b404f46778e6219da790c6770e6219b20a2c05d028a3c4a39ec241058919f639f867c8d9f1cf4367466b8e7e19aa093c05f024d3c7e06181049e3b1a34339c73f0ce53c6e3a1872a839701840e5465d8cba1a5238ec7410e393c6615981049e2f1a54040865d0cdd072e11e82028387070c00881ca9e2b06540e84f13806e01da788c0871e1f02241a24f0d9402190c5024f0b809e09040cb81de9e13004c01281c08257017c095433f8c821924566433d867e026419e4f07871e125a77bcef70d753c16271862e834706840d185fc80df01bc20e4f03822204da780c7351dff1d043564efd8c2a0b943174efb84a22b1a77cc46f09c6039c24c46b78e861ada77bc7430d553bd623384889d4b16ec1d38ea48e5f099c0e782a68df31cbc2f746ed8e6e1bb2340c6f90e861a02779c60f0c753bc63a186f89ddf1a0c357c7370d5d153601080230a991b2e11e81fe8cab0e5c20a446187060024365873d0ca9116622c808b08c13bb62648eeb88ca121a774c199043207fa148c291018e03aa773c06308660db41fc4ee5818603aa771c0eb0042071a392c08b0136061a33cc7250cf13b8602884331dbf0ed476ec5730afa17f276dc091012e009a76cc19b033a17f276bc05108660eca76ac62d09f53b4e06484808dff17c42fb84bc831b1cf437f4189831a021c0c44b47953a0c245a34ed18c1e18ba767c5970b263b36308862e9d9702d41ad8260898308e42eb44bb898217cc25d4ec9897a12ec30e83ca9d8f018c1b38ec6879710bc02883cb06ca0ed2763c40d085a0fc2762c1bf037a009a761c23f04053b060cf81fe8e131d043844ebf87be140a75ec44f08ae027a75dc0d302493ae675c8bf50996304275cc4cf09aa2fca75bc47308ea009a75ac19f04760792759c2d505be285a758c24f0425) (q (ReplayFast.packedGroup 6 0x3b441c85270eea2036031805d08311f56048808f00c601842f886110c1e34723d9c60f0c791e0e81d8782833b1e241888765033a1e647c487d50f6620346bb87d506221ecc0478061003a017c0888823107a07d47068dcf05460774703482380c601740308f71083216c422885430b1d20367c4808f011a018c02e8061003a017c40680671a6207d441e903b104604446c08d331a56079415085431a6a16cc2e083449a630174030805f1a6204446bbd03b104535460d885589073017c02e8d81205a40a41518d511aed20be0e78f4e904b164c410c4e91c29203e18680ea9013385c6ea82a31c151f46047801d03b91f0e2738e14833b067432487ec833b1e643e8819d0f851f8623787af8c3212f20cec3110f5e40cc186880f0c922024031805d001a018402f88210fc220e408882d1033a34cc1078e0490131924030805f1011203e324806100be07d4404c7e105a2383408888208f871f4418887af105e1e647c4903b0c821f0c4048825101e044482247c38c92018402f8d41104220e408881f51c1a0b5c3e148098c92023c031805d00c2007402f88091042019c0888d311b0207d40f288390b8216ba822c08f00ba007402f80672089204e3248812a08b07746c0504188a214c26a0c06300c23dc402e801f001a35026c8c5b50c7d36066998d2b054634ba6b0c6f1090d34762eb85b298e336446c081311a391e6663887990f3d1f4632487d09a83106c20c84510745347e6a08d1f05ee35823ccc6490f3140f62758496a063154c714c70d0d61376613382829b1f137c7eb4d179b1604c468b4d6180ba017c8188d1e9aa304d46e647db841e082c6b047c19aa2083471e47b98f7206bc0da87c08f731ee40d887da9aff06c46c14d4180c235fc6a081310266363a6a0cd7f00ba018468d812f1a811ebe32487ae995706c46554c71862231c2655c0611c02376417b8caa9bb338d46ec82a51c51323e29b81f50b3d1e263c4864f0f3131c6047801d03ba3e24820903d0ea21d9481987690f060444647805f18e1323e02e805f1916310c1528135191e0d44643504389c63f5a819c06300be40ca820c2e7207e40f681e8764a07f1d443af80d70ef540f63a887690036003417380eb011e00740ee82cb1f1240ec135805f0ebe1e0c14181110d5635dc6be86bb054a0bea81dc06300be142a81cc3df0b4540de24490358506380e35a86f29c030174030805f1a5a38041068e02a06711c42865031a05a0a946bb8dcd026a34aa7c4c08d1f1140be2b885fca05b017402f8df11afa04d46974df383ea0bf42cf8dbd8e321b026c9c1b11fe935fe02e806100be34c46f981351afd360e29b85529ae3023c041825c9a3f017402f8d1f1b0520be3258649105d35166de81331ae1347e68f8d9302663512815c6bd0d71360e6c18df6a053017402f8df51a6604d46c0502780c6017c23b850c9c2b184c3174d39826a04bc69c4d839b0604d469a4d1f825e04c468f4d4b8266352a6b6cdb91c2a04cc6b64a4b8476067c0ef4a43846a40920d3ca4b14860df451b41a5834a069c2fe5025832e077a811c07b062e01e27c5c3651f1540860608080a03f02940548c44a03b05b41818122a03702d480cc169013d405e21b83b8a02b06640ff501382d208dc1a9833aa023008c7fd8eb701d9403e324864117c14036805900d0c86191c5d4500d987e19445d6500b8c9219043268baaa00b0134802500988ee3f22803c0411ee534861ff83fd1a411d0e17886130e8605a41858184a00b014425d5003807a03c23a1c1690e85400611b833a847b018411e809e9fff03440954081808e02027fec041004d1d0e19d874306793fee2a28ff98c3e17f2086c16b01960432364c4330d913fde0b68303047a0cea72cc3030d95098e30a82e30c5d096e131808904b5377e72c82a11bbd3fd629a85529fe7119426384889fe31bdc3834f2d8a6a3cb27f7c4770a1103d6062812281df03d400780ee9fdb0e3c24f4feb88e23c1a7f4c471092d1c7e11f8ee88d930db41da43a58aa21b2438f439d873a004c1d2407b816601ea7f3c6b505013f9623884989fc71bac38485510bd2121a7f0c47109393f7e31084c29fbb18841614fdb88de126a7ecc395093d3f5e23784989fab09b414d4fd3872e158a7e8cef71e713f3e37686be9f9b14f42d54fcb87d6141a7e4c11d0a113f1e02b805b1f62119c37d86ed09113f162a0853f004d3f0e23885069f8317cc283417b82fe05ec04f4fbf848a174a7dec0d702713eee13482fc9f73016c02c8fb49f6f0c9431e4fb58a6e168a7d9c4350ba53ec623385029f5f0174057809e9f5b09ec7d5c00f03813d3e7a7856a9f5300ec03c4fa787ea0fe41b3841c9c370a5c01e81c682c7058c0ac8fa682c7058c6e981611c35058e0af815b02c637527d3c15d02b637a27d2c5430b553e8e21885d29f4305ac06581229eeb186431d406980d23dd40bb4f9f82d60412793c15f054a3c9a7cec4770a0d3e6e06281650276048a069c123024e034c2834f9984ba027422e4f618172097212fc54b1ec1088e111825e9f2f186c31c437186e20dbc2fe4f95862a03b27c9c42f07693e4611b82589f1f08e431d4f8d817209827c5c3cd07693e2600d81049f0f00840754f858c3218f27c1c5c70c713e0618583409eff08e412c4f7d847209727bdc0990309) (ReplayFast.packedGroup 6 0x112600583bd003207540e886d30c5a0e7c2478051009a130c31082ef00a201340e883bd0032002c0ea839f091e130c31086d3088f18b418682f083ab074483d81d4879301340ab816118e50756828884503a21b4c223844918c212ac28d842b06f213141de862d18d21ca41e484130a4e1b6c6208c570e72028c3688841103a07546c7869f18b131860268c528893111c1de844884470d5411144499fce31a2223d051108a10ac36981d1077a013462984ab211a0e5c223851b1da9111e394856118b23d040268c5302c20fec04a8093010a01142238449015602b462b8c5d06b6096432fc3170309112632f8448888f111c0ea472980aa016c620841118cd07560278c5b03223d040268c5302c2011433686710d261b1c28c90970e5207540f382a518ba386c63050978c62025c04a85650b76175c637508d8da6074483fc62d077a165a837c13f0309386e1a7907e9943014402685f70be2130a422c1d120f62112643c31505e521160288c64902f1bcc35a82888feb149c7f346d383a21b4c24a8c5e8da7412c62f46d18c4e190432487e9108919be2fd85f509851976672851d8782338a0e8d051200a013c0268017212e1b4c84686d10a3a10ac3fa8cdb1a1e320c66380ad04560efc2558d010e96386c3378cb50cba06440f381d1054a33dc2948093010a321c65047f5a00a0ef429487848a3b0144802804d1a0e342463f851d094a14a440b46d3a00a014402686d320f241bc84b9051200a0ef4028804d18ba319462f8c5318d612ac84f87f50f79427e8028785213b0d5c295509b812a02147c6830f04b91b4602886d118c9425e84b908d21330d5483f5097877a025c04a808508be14ac1ac8f8c8da7339463d86d319d54256255877c994340140268ca11a1e320c29084ab102d420e00a800b0626420a849c1b5051242467148558a0df423c2955051a0de4142847c01500160a540a380eaa11b01446728ceb078633a2845cc910612048a844c3c119a9421e042800b1a8d421600a800b01d5420604a8017041207fc8408c4704163122841c31701d542061068211194941c62e0863aa0a34144827506f98da33b400a800b20e218b4837507f812a0214130507d812a02148398258a0f7125482550478c42411a418c8310c9220aa816c56120593d060278c5b012a0214117822b18c23d0462e46d3894e1df2368cc6b078631a2001c6d30da219e4336800301f141e61de8fe6a0ef146c81b50759fce341a839c015001641c6186831101d541be14a82f2a0db165c2ca853b0ac5386e2b08e1aa0d73bfc1444df9812602140c5469f8032002c34f4d47829601da110c5610442071269bcd371bf204cc6a34d37826a04bc69b506987d616aa03ac0750839321e1a8818a988b310c62b8c4102623152621cc43188a04cc6434c43826a04bc6215067836a15623a4c05500b61d24626841119cd41963a28080a0c714d42a8506180a2417e63283bf18c51fd63fa82511035414e3099052a0bb3b7c140505b8366415a82cc1e719b5415e3ba8ff4a0ab099c0d985351fea182c78d47858f0a1dc4266877ca0a70144026846f097d4146028804d1a2a32142538d0aa09f0134028904d89761df2825c015001603b418a80f0a093380c79c504784ea0b22822c7610ea60b3c3ae50378f2a193c3c2502d8016005c0e39029862607127f3c097010a117a7b1c04f009a0cac15f4f4f86be0f041d44edb8026006400f80251d6e126a707cedb0769383621b83b49c17150c2d94e0790d6215416d884e9c0b026c045818a9bab0d9c1f84ba58c3618ea5c9c1a303b9045e27f81168cdf011c0b0866e971f0dd42fe4b7f873600f42b14b3b828603d23fec1830ff91f8621a85a506ea0fca1e5c72d1f0a137c6c7852b0fc214a47b182bb08de12e424b83cb0b0217f23fcc17b0a591fb638186aa8fd3180c30286070bce178c32586490c9a1fa439186c50fda3e1418d87f91676208c1928b2f16223fbc08782fa96773e1418d8b9316323fbc198810f05f62d123fccf850e5a0c6c3fc8ba5163217041988ba7168a0be417d81f502222a6c18b89c28ff33e14396831b10460c9459c8b110b820be417d8b3b03ea0444543831713711fa63f48b3310462e723f4c7e90fdb2cb44118b8e8fd33e1439685b5048a37543fc8823065e2ce43f687e90b96170404f8b3b030616741ef8b270ffb115429647f99baa3e1439682450b6a1fe45d287fd1632172c2e083390662027c5d38b450b3a167c1ef83dd03ea2dfc54d845500e210626eac72d0b6a3e14702832b174a2e4c2e08f9d1baa2e9a702c72d0b6a2ce459785c11f3a2cec6eac3dd0b39373e35a873b0c4d3606461886301ae24fa6bbc04d020e006c04f4d35809e077c00e809e9a63185c31c4d2b88de347631085fc907f13bc783483d86fe20e629b85508bcb17942f390369047186c195863c903311dc28386c90985202623885270a123e6c7f2423d82d208f238fc53d1ee21c7c2d547d587d6106a372c6e50e1d0e9629b83a50b391f462db85390b391e4e01d807e8f1316dc3c947838a6e154c3bacfe70e2106763b487650f1206743ad83110ea21e643e887c306223e24047808d00be1e0c08887750c5e183c3ea83451012208c0fa88190a2a20fa411c06100be3834703829f1c1d1dd602f805d1b02019c00d800d09da))) (q (q (ReplayFast.packedGroup 6 0x186423b84b8887700f4079441f9a8a3862018c0311a9637f21d5c975126a0e044a2422f8c42187c1db422384462f5c2db8bdc844716ec2dc8bd084430e041bf8a3483ab11c428441d18bfa0dac0dcc547004d04561b28f6c81fb15e470640f786823e5c19d40db8a920fa42d540ad815a036c4ce81b31349036e0d781b1136102b64c68997036a263a055c19703c902a62e7809d0ba1029e2f885f70346025e11a81de812b00ec03b404d80ae012c251815d1e523d3a00cc30f030900060008019015201340278c8318ee0f0c1e08c8118fa426c63c9005190a128c8168c7503ce1ef2049c6650d2206e200cc01900031b44000408588ce121a035c02b0cd1011624085fc806304d40978d3a8033006405484a7209d00660549005212a345200bc5f30bf60b22000c0a903a20134005801718f602f40358ce9077e107c6718ced02c212ac0568ccf000200ac0188c4d044232a2000c01907f600041de81d1009a31ec05e806b19d202a420f83bf19c633b40b084ab015a333c05586750ce6198c04b804f197a0254042804501261a7c65481910cae0d8c673841106b231340538f3f00d9024e0268c7b017a035404980850906036c09681871b1e1df200cc3bd03a2013463d80bd00d633a4054841f077e338c6768161095602b466780ab0cea19cc04b8093010a0064005839f0742120c2b08359195200c47a880da800302ac33a8673015201ac67483bf19c607440268c7b017a0ef402a80010e9231341fd80f6815b013463d804f197a08ac0569064815702a40e8804d18f602f408a8cec812f01ac67480a9083e07440268c7b017a32643a28153015641dc04b867703aa03e204bc04d18f6054c0278cbd008a0054347866d02ee08bc116812d025e338436a8ccc80d7013463d804f197a02a40358ce306be025c33d80fd1932054c83c851b075633b207ec0a90a3a33ac1de87f4812f02a403583bd0a3a33ac3fa81d1009a31ec05e8c9902a603e4250822280d70ef404b808508be10f41fd81d101fa3134015804d18f602f421d8c990446054c03584a10cca19dc07c443b8152149c6759005087510f60e880d5077a025c04280190016116c1cf8d8f044510ee67684a30ef9088e0268c7b01521df40eac4ab19d904560b084ab01f103de0428019001601e41cf812d01ed03f6042800b0826408a07bc48301b502a602881d1012a0214672811501fa327481b80f7014602a4628822319a903de28d80f680d704d4051806a81fb01440ea8d09009a31fc05e83bd0ce241d46fc8051009a31fc1a88cf302be013c660835b19aa08ac1528567015a10ec07e871700aa324409e8c50887710ec21e882a8ce301440268c7f017a07546848567012a146c0c085271a0e342c3a1874b0d1a01440268c7f02c210840278cc1012a024c022822b015a03f4338829d054a1b1c67985190c620d0a3a1c05103aa3424293804d18fe342c0b08d07084202f42b38181009e330404a8085027e324402b87471d963354056871701fa33cc14e87428e8f01440278cc1012a08ac346cecb19a9159e02780511982013463f8093010a00540c281871a160d6c1a8852702c233546798d07045602b415284210e2e03f464887470e96411c09141d580a20134262904c822b01440268c7f0ace01440ea84a119ca04542768448822b0ef477140f780a2013463f8153017a013c6608095012601143c281770d1e1a3433b867d01ee3c9c14e8cf306920cec17a82ff022a32423c2c051026a3144049808500a20054005812d025e422c03b4669826a3dda2b3cd0b094a34220eac05103aa33921e4c5f7093907562508051077a1e147ab8d0883a3025c1e48085077a117c0ea805103a214866728ce3077e33a20e8c1d50792074482880510c5a19a43cd85671a0e1484418456783aa206c0e8862d077a4144028804d079213e427d84910986187430c87c90cd21e6c02787cb077e148465f8d050ace20a23e5c04f198a344c2b387908f93025c04a85d68f370144394cc9b193e0efc64e4669809a075440d81d101260f240428187077a01443168ed509f2124407384c30c420bba1e4c1d503a24144028879b0cd21f2c1e48c9d211e31921e4c3c918c6423c64d43c99082149c1e49099192d0f2602688410a4e31cc2558c57079210ac1158729103a201c80f87c890830efc40d908f193d1f2e33481d503a201446728ce319320efc2938ce88cd31e6c28d81d520a20ef402881570f96317c6728ce308560efc1af8ce9075619a440e8c4c8cd319a404b8085008a005402a80a3005e19c4117822d08ba338466683fb00d604b409886d5a03a32321d5c05119ca013463d84ab0856025c04a86d50d8e0eac28c85650ace18c42eb8cee903b420c84347cb83a207543e5481ba0c231a23e5c7cb0526002c00b862d03821f3618782f28f970ef4316906c8f93024c00a87c9062e0c2418990850246310462a805520411f263e58ca109be158c3e4837f0f99201e84083070616421462c821118811e6e0e8905100a2013c02680150016330465e8c7718b612ac14a904b21061ca407584df210e41f418587cb210232ea394c62d052e41cc17946db842201b2369c1710a591b4631684498f3619243ca41d583a20ef4224800b003207541cf8495108a41440268c530956201c1de8097010a117440d844118d1) (ReplayFast.packedGroup 6 0x41462789050a1b7194449245698b6e15a286cc1810a55435e4c590d58c86261a869c45109ed41062789040a1a30dfc5d850cf86fe3542866c651130d432e22a844d013d284e50988c28eeb1dd42a950c98c3a17f40dcc5450371431e7f38026a18b0e2424e4bad804a0712372c6e51759430e23c8ffaa17f3c6c7fa4eb1a17e3ac283acc61010941867789094a0bb099c168905c9873193c4ba4829905219143278c389d97380c24549f9836a3b2a37cc38106fe2eba36ec37f1249196683290608c1b06cc4fc442984ce183437c43e18cb210a436e83e09d973b2c53d45138a22144c4a54873a0ea0b3416c8872a18314dc2cf50bf9b061a9c38850bd836221c285dc1b50f0542e629c860b0b6e42de0e7856aa16b0f8c28550b3886a2e3c1fc4c7d889631f2858c025090142be3079050a15b0dc41dd50ab98c21562854c6171f6d30f601b80f0983b194460d4bf18ca225b2269cbf1183a30f42698be0a137426c48b509fa13e2472853c5b50aad429623c8ec4a147033c08450a188f217f284fc4c91299426e26689389e53099c0d78f28a0fb192c83e5099a0e625ba84bc6191f6d134e23383df09a60dec21f8487080a1b8c377509588ce14027fcc011004a0e7a570c53b1ff12b4626a84d712390b5657082d515a1423e16d82dd10ed42364b7892709a6251a59ac2d911191dc60008770962f2c5c59a508b925219044935087820e0afa842c60f1f6d420e1fa9081886a155a83ec64915fd41ee3038605159d2b9e57382df142141e626784d9123141de48e84d1129941d646882cf10ed41ce3278986a0cb194c327890e9813302420d4b9f883602cc22f4b35966a0b345cf506192da414e3288906a0a30ba43174f1d8c9225b20bbcf1d02ed413e1cb904d86ce0fca825c2d111b9411e32190358c8a25b2816c1af0501408e2a0853b1c1d408623784e3092d2c5e16882db162d3a962208ea4a03f3b640e04c6788de319a3bac5e70ee9407601b80769a9706d46a54c6789c6319a80dc023002603aa7f3c61f0a8e17f27f1c037016201da7ddc5f70be63eea509c2d105ba284a4fcc1b513f13eee0ec85849f3f00fc1d04f778c3a17f27abc4711ea3010401e849c9e9f09d430a85fc9e831c346c9483d86fe20f46b0cd610e1d3cfe0da81b313e93ca616782809e4f01041d14ef787023f8a41cc38110721bbc2434ee3815e01da76ad03509193b2e0d98a04866b0e042a8411f823e0cd4760c5091c3717cc31e4e0d8d621c347fa45ef84ce182c2f74dfd84ce0a02536c61f05891b9616c8a6c8aaf183c31c440988121b942ab48398e1a20e26fcc03900fd2e3e1b98b8e9a9706cc4fd4d4580ce102269dc0b904b1345621a809e938f17cc284472b854e1cac6ec49c5938a19344e345ed8e1e1c4435a86f10bda0a1a4f8c42d0a5117b62f6848a938b27c432389c49a173bfc418412188fe04842844d0583663fd2670c42d07e5335e1988cb18c3618f2650c3811dd5327e1b6843307e51a063408fb0992318642fe4c3f885a117a61ac17512cd307e30e858498130fe4216841c8e8b018c01380eb0e890d0e04d8342980b03140754bf79f3614aa5cbc38f01d612725cacb970c8e19045ca4b97972e193460f4bf597ea193c3248bf697eb2fd43258c0497f32fe4321864118092fe6603864918112e265c486430c8a2fd25c4cc070c9e2fe23facb890c8e1fd25c4cb890c9a3022618cc3f186a190c3208c30986b30fc6198649186930fe322864f0c9630fa617c643185d30f6322864f18792c0e6488aff0c862c0a648c6450c9e2c225cecb9d0ca219343298c30973b32443258649173932465d4864f173d199e648864d0ccd3246585864715c93216011801301e1320e00981c6990300840954c7d88a6027a63dc479004d31ce1ba83f898cf184c25c4c618de21c3a628c435047e314262bc23f0c7d3146103802507f130960d5856297fb1cd477f86eb050617b42444bdd816e117a5ebc5370d3d2eae5d58c0097a3184c27484b8975716ec5fe4ba78b7216fc5ff4ba181ae21b25cdc47b0bf9271e32089c6970f035c42a46818d023ef2583cfbb1dee3cd24d8c9b11712190c5c249b18c8e194460349a58ca22bd22b4c3a70ad120764d286510ca620724d2c9a50c8a190c5ce49a59756193c5d0499d86fe3bb24cbc9970ca2194c57f499795c2193c571498f8b0a162c1d9498d88a213c42944845908a194c3288c2c908b2e6c3278ba690830e442b1483185a23762415c165013d1f6e3ed86430c922c2a414cc250c86308a40ecc330c8e2e7240dc0d710c1205e16882dd10e5201e40b848c8feb19045c347db9612190458347cb89a6131c48c47c98c9e30023e0c6411199199e3208ae680d3028c03440498092199a026c42b009901ae051806a8f371f6c3e046db805a1b6a08bc15d022d195e11b901a8343068432b478582ce041a1e5c61907951d2e0658f9e814f15d4053474989c6414a3a3c23b1d811d161b3849c8e870474285471780ae01647dd46d59962079c66b46d1836a085a363c1810a591a7e0d985528d23183c346c4ed0c5d168602d80590bb61682338c64f0fbd19a61958ba48ccb08d40f146638186003c0118fd70745052605781488caf0ab40f045d1832e07822e7c3711f25159e2fd82c48a3b02cc03e445b886a08fc2d385d2887b)) (q (ReplayFast.packedGroup 6 0x31fa538ca8f14e206cc4f94d3388de3f5c24b803f1dc91aa66c784df0d2700fc24b468f807e03aa12acd330d1e04cc6fa40a58422029434986a904a9350e06280c90a1134ce09a868e9a5f04d40978d2e95cf17cc5734d2984820772691c63d0151346611f820698a7182c0e7915e95a710bc1dc4a858a5202dc29546db8db6348a369c6d31a3126de6948d890262366236dcd9502623612369cd7d02623632347cd43025e34ca345c64914c1024e0498ad3035e2a12049c1b3036229ba016c02d0422024c36d4677852e1c2a28bcfab01d503e606080f888570f54298417182e221b20bcd11301d505c63218868822b05b418180d2817702ec0b883110a5613b44db40bb8da6460c1de918b1b1e04540518dd3025a04c409a83470a36319462a80cb02da314c0a98c6d085612ac0bc868f0d1619dc0c680f90a2e02ec8c8c4fd0249462e0b8918aa31b06943654dd382e2462c09a813118aa05c429581710da6460c1de8dd3060a0c3c1ae812d091e46348c881230252141c2069186a32302e41de800f00460e84206874101a5463609686d323060ef40b88dd306ba0c141cb918d230e034a8c6c0b920ff10b422e4dd382e214ac3699183092a374c096830f060a123c276918d20fd463e2ba85fca31b0e5c2ad83bd230e034c091842d209a0084068845d0bfa02240ff916b0aee16526e9c131026a31520aac1551ba5460e0b89183231712542955185a312249a8c1d185093213ac8c191898c9224928c3c087013611728c2c171091e14aa8c1c171124e13b4295504d885a41328c0c0671159279600789e4a2ff09ac17d516d8082009c1c6916c93cb008c1d049b790d61924434423b936e26540e789e482d7067c11d81dc8197032c0b5443388660db41dd517d920605d442e517b922625c40ba886ca2f3029c5218562a2ef0fac2865175818604228b9c24303c545c60b7810a93e327c4283516f81ae37623bac5e30ee945b602081c8a27717ec89d4f6f8b5a07cc7b74f2386520d723dac47b097d19ce0b2805f016e3c8a1b0c165024500261b08035001110960d181e0856b018402e82270f6906860d083bb215a009415a81e081bb19d433980dc86c710941b183a880f302cc216840f00f2004c1f8516b8a7a16b236bc6eb0dad3a1e1528e86a2d33fcc79c51679bb23fce7018ff2a2cb0c6c31e516382223caa8b0c5f90be20b128afc26b063a0a9a8aec3c90ac531462d38c508db7029436d5011804a4042001c0470005456e3078639048a1eca8acc6170b9a18ea8abc1110a01455606b8f38873f00fc1cf5153816e3cca8a8c1832299453e31e914d865e0cb404f45d5811217528a5c5ad0e8e16128a4c05d00c6106a8a3c1010979450e08082c4973744945cd513b8bea12f216acb1705a9446e233848aa2130c7c46750a1807e03c2847c16902990dde23c83769cd718848504b35966a44ec847911a9cd3223c32288829c8309b47fd42b7856e17f2109c1f504252b3656684cb09ae2dba71cc03d03811fb63f6859e9c6f0bcc71d4e35872e10726b1c38d08e612726adcd531c82083471b4d599cce38cc1088d58990332040ff479b8f3639a46ad82111c69357e03191429aab35547358d63041e390a6aacd55041608446af4d559aaa083471c4a7d86420c7c53e4e778106023c12c411b8236442268ec4771a3908ce11982390b59391e11981fe82d705ac0834d659cee35941088e46a28b44ac7c8513f8c8244fa095c16d02553eae0108faaa2870d9c013513fa27e2332825d04b1181450605e80f8a27f0b74447437386e60fc2852c2c5058205bc0834e959d2a2e6c852513d8482077a89dd08f11693a561368d1c87cf0f9c20a42c7858e0afa749ce871d2618d474a51398232142289bc61f224a17f2586c31f161944d6381859ea1370d941395079a13632a283bd07920ed44ce0d781eea26306bc79a512f858a44b606785fca25702240438340973718845cd427384e209cc013512584ee449212bc03b04ad44a615785fca24f12d425785fca137426c667512584f2009a891ccd5095631e2890c24303bd447e48b84d51239426e0f38cbc9617188423d82790bf92b9e2fd82c08dcb244c57386e516152b9e16d8ae6929b0c7447d45138a26256c28a894c8f971f2c84d450f92ca143c4ac511d84f617f259ac8cb166a244288dc2df10e1446648888e505a6223288bc1031fbd44564398870a22318548885113818e03242fe511184f20b02887c2d912252c3e1348267161d44360c5814ca2170b64441510988fe1422883c4690a0544163118b9ca207192475c5101929224a42648958a1ff240447e84c9120543f623e83f2a1f7252432189449833190c4c54aed95ee13445764be1983213445f050f7a1ee19443238988a1ef243c3218912a1e743cc4a34aaf89ae24e2550caa109ae132c5514aa1955e13445504acd96da13445c04a9b959a191c3218a9a959b2b343288a9e936326c487b84c921f325643238902a1ef24943218928a1eb2eec3218bbea1e7249c2648956a1e3433448850efa1220a02876c2cf111918163f486268c0318043028c18a1d718043038b3ca1d3114429450e78c46165a872c365076d438e32486411311302e2338465181529462328a50a1c3099c85d50df8e6a189a86ec6490c9a243a5c5c46708ca2e2a868c38121a1) (ReplayFast.packedGroup 6 0xa64077520d81ae1232905c0d7026d48260da8ff4a40f154c71491fa9cdb39b46b7820d1cf94816218845e81a309d40688360814b079c0525203835e06c45825201819a09ea68cc2270612346284fc5b10b5608fc2eb4aafa13e1344557509f922e132c48c47cb8f96427c49e466b80b219aa652c03f194947fe7d5843a9eef14ec7bb51fda3520dc28fdc269050d38367068288a3f30b0c1628241225947de12081e4a2af17cc24882950c5d145628a9156874311bc7eb8497007e0e841b284b89d2b09b474a51d78636475a8fac4771f951ae60da87091dfe1ae42a951f3898e32828f8c2d311691be637c8bb506fa2f8a7e7cfcf1e6d47be3118c30a06b40d44c451ed87b211628f5d0db11f9426e13490ee948f15ec8b945cb8c2e08862e5863880a3014484d41298a0e04a20d3c221034e291a8f4c065041a35628f3c8d305a623f28f2c37107653dee008802101d928f60448f7a834f069c110837b1479478e01f8f72844308840d351e190ca250406b88c4a3bf02bc03e50c78c2e18f2770cee10c79390618e832316f931ee0648c7a9b7b167c6de82f8962f09b472090c6824b03140924b0186e20eda16ac2d5162e2c028eec02503fe081411f80daa3ab06cc8ea8288a3b7324c64b81e719294766010800f0389475e0f982f8a3ab38a42aa51d383661e0a628c2270612314420c51d1883a10641b383f89a2b0cac7c2404f80c6013c1218d14a39f114420e5103a20625bc4a384c712ad47362f985fb058515be1d3856ea39702640ef51c9952234228e3c311060a048a680c04f1a01471613481b5216e07d43688133050d470e2378d7ca383035c824848ca37f0fac2d851bd816601da884c5f90be20b02350c5b70a721a8280cc245203109661888258864344244898321064623a2847c16d211d46ee05485d7086a16c27b5c3651ed534060cb8d009eab15e480b41c79eaa0c4c0e351b98a9e164a8dbc051013e007c1da512d8346077a894c53d0ac512d60838105095e12d48944a9f86ca2a7a1d4c0b90751447e2d2850907f13cce31c85f10b5519b613b8fbb1fcd108e21182310cd90ade13c80cf056d0ea611c8f328007000c1d4508d834a081a826c437077540be11c8f7d1ffb0c3c1304fd1819a44b2680c36b1ff931c6206904c95a33f4479b45778aee40ba54fc3cd01f92a4668083bf1a1d2a2e8468a89a23e2b4426c893c94ff09546384a7d896212b42fe494d929a29fc5458323153d253653e8a89063a2a42489d109129a244a884d10911cd15b629a856c9a372e844a44c47988e369c68d82111b35371e8928fdc9b83040c31084bc9a4f227442680d7112134866908dc09a4b34946e384011a4d349620183fd1a4903ce01f80f29e63059c798408190e221f406b884a800f020400180070751442688488d097432e8446651b5910621dc0ba884aa36703440914b0d86422c328d8ca091e7e28aa8d7c30d062203ba8d6c2cf10f144d643b8647111d44c62378f76a0bb181c82e479b863e1e6a4dbc46509961222018c031136d3f661cb91488edf13ac7ec42db8ebe0b6c3b74f5d801a00740e34e0b8ba618e2107c20f041a36726f7c06300c2382a350c21303ea44d4350440b80ce102a6c5c30f060a06726bdc53908d217ba68bcd171af534f669e8def0266362a69fd1311eba084a69bc1331a7d1b6e69b86da98933124623d1ad188e082c62551ad841a083c653479b80ba01843cd4cc9811e02340ce833a997332e42cd8cc8994b12541d14c49989232941088ccaa35713bc7f651a9804a008c13d43c9872e0f247e951a79ef22f228d2c06100c63dc28d1c54103763f4a053ca4b014e16b28d0c64b0c922cca571c64915c5467e458919d91ae035c4284afd85ba221253bc64b110503ee05e80fa941b283457e81b114ed352e6a58abb035e295a35cc5eb05011ab635686b8a0ff103c059907ea337232432188cc9e373c6c2a851999f0a1cb4294852b065a0cbc8a951978c9223220e9c22b03a546565da8649176d104e2098fa89797193c5e55193919606d44bb518389aa25b2289c8bd10ba035c49c450f8a26143c4b851338c3e0b2285bc26903ea0bf260fcc1f075e165a829c5430b593dbe30590b69ecf1a648994eb18dee1aaa6c6c5430b8216b26c4cf6f0b8225ac6c4905311ba36344b388831d623d9c8c588c09edf362430b863b0636414c46e896d1b1a259c4418eb10596194448382e7064a230447881b323163cd44b586ab0a861aec7b750539b1a259c4418eb120a606cc8c150539d62414c8c1c8c105c60b845ce505392da460c4b585c10cd2414a8c1cd8d12ce3ac41658d830e221ad479a88f112da0c148294eb19b1a259c4418eb1118206cc8c1896b1b061c4435a918b11ba464c16c8823120d464e4b38883118206cc4b68f3511e20c2418288a30386096c483824f1c75462e0d982cf04ce1e0a5c9cb930b09460e78e8c7f12dd2e4e5c982b90bf93ac6441896d1b1a259c8c185c112d60c344838307062623c445181b103ea3ac28c1cf1d0aae25ba5c9c2411725457e16082c502de44bc69581069ecf25b417390529dcb17043964df58c2e170431c4dd380223d9a6c4cd8912d9366601b807e9b2b17043344d8d92da161c6c4c64912dd35f61cb849697372e6c0134c7f8b82155a547c1cf04d60a9a025c0470096)))) (q (q (ReplayFast.packedGroup 6 0x29a4501824f14612e967c6809d0a4510ee064843a972b124c76940f3887603cc2b14a7b89a2255236dc3a70db5056e24a80ee82ab152c0fd85ac82a705540ac815302be37da0aac15502a2056c6eb415582aa3732508c4cb12890c060b68301236527e605c902e93c7021c04d845e8aab14d40d98554938b3c0431349c393f22844429c1b1036629ea36bc4770979198632189b88bbb21a406b88c88b03369c6d785dd1b59083e1078c4087cf0dfc42d4385870a0f9a291c0b908bd146683b89268a0306d482b44a38d3207c2213c4a3094a379204ac419012a105220fc4c91dda1b5c1e3431f887214b210ec08b013606120c6c33722b105ce23a80ea80db35f42fb8fd2805f0e442ca40098012214c017896f0ca6148a017c5230ca61604004831706120c4c29189e30412307420f88f1138a24f408884a108ce035c885821d22aa05cc35586b31de21aec34386f11f62140418f8fbd0916109c200802f00da14640c686608a47002418789070a461604344c30f1209148e18788530a46193c5d445238c9e0c3c18983170a46107c5c2452393c60c5c184830f1386215406b8ef50dd21bcc778868911d2044478185232129270e32789e3062e0c2418784c5172a385416589c3168a044410e91550a3e41843554b9590a62d861878910968f380c77a4ae595be26b40888ad6883f184c23784e3083d2b8e8bf902b18a52b7627191c2947b193c91849e3861e0c4c0048996846708cc7c649c58ca227a24dfc1f31b19244e1748f0490a7002418791048e9b2c345ad473f8b823e9239ed125004e152c69546e58b822e948eb90528cfb0e448944679886a0fc233ac6190c7a14ac333c1691dc118ce02e82268c63077c5258235044d160e00d80ea883f34cc25e42f78a56059c4de400980121314802852b150a14a418b8313061e26f4046809b02ce05a490a84bb2276403430987c306e20f447c9857f22660ba210ec11122aa3bbc90541938366426a060c08f224a030208bcadd137e035c5b040fb8082158439f40f987a203f2060c6210e7a371a004c0091b1e0c5c18986a901d6030c319874d0a5101e649d80d7117d011e42988b280130c4c18b80ef0cce1b94319858109420c2418792450a5214ac4de8a3d0136059c0b4891300ae03ec6f3841f008e030407c8079043a089420986791d3a39bc7258e970326002207dc30f061218cc33392450a520c5c2958a3d137a026c0b381690626160437289130dfe44ec25d80ef0c620c8414e86210592160c07d8eaf1b9204cc6b98079043a3aa42d58e730b363cf207dc58109420c5c31a8dcb1bda04cc05e80fb1aea19d403c821d0cfa3aac73a82f7022d244e89d84bb0c62387c70c86350642388431082c90b07160c2eb46678dca18cc2c0831706260c2418789c5248a14ac4de816702d23e1489d86ff12ca23ec0888e1912263f7469582cb0cce25224eec46f092d2716319831706260c3c29589bd02d23e1446649bd950a061429546e58c660c5c18786e48e9b11bc76484968ccf2e8433346e58ea21d34372886d0c3226d631c87f58c7a14a48e4852a8dcb191c42a46338c66191c31984df09ce160418983090dca1fd44da80d70c9a262c30c863d0636258c47c8ef502223f3a4dac64d128d1fd632688ca8dcb18cc273831706261b9432689b48dcb0c4c2738317061e381c31984df0b020c24372864d13b91b96372864d13c51b96372864d13791b96333864d2479199e8248ef48c67137c2738581062e0c4c184830f0c662154273866715c62b92333c4df1202241406b84e71dea1ba437986bb0d6a23a413481111e720bec372831b1f0918ce18b8313061e082431889c50fea199c5ca864101ae119c5a38ef502221ba477886bb0a0218cc79b49c58c6227122c0c31706120c3c91d85812019491618b8a850a56059400c523d928e21ac06b88ca80db028c036517f863a45fa2c0cfef0c32160291dc31706120c3c309923d248a3fbc2c0c63d0b0248ea91ec61308ee3fbc273923ca48b0c3c40e52438bf247e2920c2690f0512fe15784bea42f485c4845231921e222c16c88c88b03188423b872d1fde18f491883370a0e10d47d085a51fbe16042e9485390a6035c47649bb96be26ec06b8adaa47f11dc7f78619247b3e8425e523b82da3b8291cc96d121e05d443447e18fc2141a91bc6b523f548d62468e0323f548ce7018286a46311dc7f786190c7a32440b691b2a45f481440c522d9fde0d842965217910a0b6446152059f423fba18fc31f1e6d30463258649182104a6094850ca39302dc90b4c5385a6314a874c4eb21d144be05c9204a1e702e47bf4f4d80ba3d32354c46f0d51104e0598412a023007c80850ed84f244ba4c7c611131d27e613e89f898af0cb462b42db85b61e7a557caaf21e5408e16890ec9fcf14fc8114d0784ee3f9a67fc36506de127267ec0eb01de00fc7f440f982b203e2640c303010e022418b8c808acf17cc2b34a9199fa2a441e183c119fd33f68e48cfd078a341a915c4ed0a5148a607280e10371489e22891f387221052630c24103c50cd629a91f318c20cd2912c4e307412a3e3058a8ea44713bc7f541a983b206a2910c4ed0931487e29d8fd2a43b11bc25c521b9fd231c47e152198a6a3dba90bc431203148567c290190e59484e19b8ba4a4232a1422e8528a41f) (q (ReplayFast.packedGroup 6 0x174c31f412b825618f2110c61904412ece13082269763183c3fa855697373b0c0e5863a96f33b84847863c96ef1ef442b4005800a47ac19287b30b2d00060008b9a905700044154b7580023072534c00114d11fd600087f489570004255473d80021cf2060c00101812db6000921496d700049144b55800247225a9c00118f51fe600087f8837300040dc4b518002432258bc001162d2d3e0008f24875300041d44b4d800240625a5c001226d2d260008fc4964300048a74b1d800245b2575c00122992aae0009150955300048a94673800219ca552c0011abd28ee0008e9484e7000413949cd8002432a4e4c001224926d60008c7c8e8b00043a241d18002074211ec0010479246600090108caf000432b483980023eba0bdc00102f520660008ec4813f000404f480f80023af2013c001004d200e0008eb6900316d418d8f748f7b035c45b47a18002183c27389b48ed7142487e850a8e7f0e044e447318c3248ba18fcfc10c710be623b8f8522721cc2002c76b000a0c7c17c8bb50e7e1b1c407473f8f7a0be6492876b000a0c7c8f586c710021e84401864f061e2a944e682f907d61cfc1868bc515d614d440c4803800a1dac18f91eb0d8e2f0a400c31123d50be63078aa5178e14dc0fa863d06360cac58e826b05f236f436085db0d4a084c0d88a3a8d8f40ec36347bb8a6a182485f47b787d6142a3bec2b322e10c7e18f891d0c9e249218fc77d000a1dac18f89168f2b034c285431f8fde131448f89152076372448c83810c1e18f41978ca10dde1b8c18f84058a160c44069431f8002183c31e903b07ba42042029151063d1df6002876b0f6e1df45da86f916f22ecc5d787ef098a139c5dd846519421bbc386883920c62eda3bec7b7000a1dac5b687ef098a139c3dd865116d62dbc1c0846519421bbc386906316ea31fc41c8b76800b1e843b587950efa20040028bdf179600044118b2104d6200c3fe87bf17aa2d2429a844d229a453c187863f0be62aac2da85091f96043c6f98bda90030014324877d0f2a1e843b58d970002208c58f826b10021ff43df8bd3169214d4226914f229a0c3c2f9863f155214247e585b5021e37cc5ec4b4990461d24294477da32a1df45a48bcb17bd2d263be86491b2d1df600287950ed61fbc262877d175e2f7c3f48b491dee437a5a4c823163e0b5c51f477d8ed600143f787950c922ec43be84c5169234c46fa85b517b60e9441c83dd08c6141a5a4c8230e911fbe3ae92110be627c23dfc0010c2e172c8a747a18f7e2d2c5a887ef0ed62d5c3d08b4d16922d3c363c0010c1e456c3d987fd065e453c86590810a161b1c0694b4d969e0e0430787ef1b921d745a684c508ca3bac377870d20c62d4c63f883916a9375e13691e495c704445714bcf91fa194c48e49238a86452a3b5c76b122d23ae18d87fe8ed7246c2cb91eb179a23ac5e789231da213141888899116e215c3b580d7168e47ea491c59723d62f344758bcf123e0c4449183491de617042c94923913222dc42b892310f2372c5eb4dc98002139c8cc4bcf861a47aa5e1c64f17852f3618791ea9793193c48e4b4f8c9e2d3a5b9cb731b052ede5ec8c7f17a52ece3298bc896db193c5b6403b807605225b9cdc90e212dc61c083df214e0e9217dc31b05f52db63288b7096b3008485847bf8f7e2d5a1b9c5f31f060dca40cc1b501ae481a407c64f176520162e385568fff185c83847bf8c922d623decbb50f7719445b647b7979a19445b947a196ae194459f4795979e19245e6479187362dfc24e478b80fe1e4c01c9128822b0fac8df81150a151df65db90d1179d1dde2fb85f10a0e169431c47718ab617f23b5c8b7036a247a3b0c60f09da1d7212fc00104bd1d76000903b13691d4e2e4863a8e9313dc30c8fef0e96206236ac389092d0c0e18181268bdf030c08345699fa2041a224c5390ad10e0e1af8382802b1b54661400b89e23bf2000c7a100020b2c005876b1ec61d82005c00b061a1daa005c29d208a000622487710002379476887a080031dc400580010ed60b9c172858b0efa1ddc3b084650b1a1e4400a8752801740dc2739004800340dc3b884ef000218bc2f992210016125a000c7710b161e443b582e70ee216342778efd00021d243ae87bf0f7a1eec3db85350c12099c2f78f1b0d560de46eb82828ebb1dac17387710b1a13bc77e80010ec200563ae90550f150006000876b002a1ffc3219037100a13b484e8ed0802b118c81b87952079002e3b5801500160f542988181101d1e561ea922a8ed71dac3ca47a18f2a190c3d044a5894a37a23b5c6510ed5380e669908919b537b60f58ca69bcb13c481b4dd781aa127a6e6c4a51bcd372e38387110d761a9c35a91c49b2f192c5e44d49886a18e2696d1710f65345e698833c941b352c50641319a5a345a097c12f026604c46cb412f988204bc6a44d3d8b3639e2415c05f105534b669e8135025e34b26e4c6a704252dee0338c40868b18e41a24007a41a035c9194005800a2de43248b7a800b19343288bde8007001c00280029b8f192c6114dad811a0c1c1a04d738a1e3ab2565c24b04a22b2a39ccd830e1a1ce43024d3389d6127a5cdceb7093912ae7358b9a894b34cc25584a51d3134ce74d84a71d3d314e2348b82983b17f4534c47f08fa009a518c02b00d1071e0cb81c69407) (ReplayFast.packedGroup 6 0xdfc6714cb9999632e28a7cf470a453c7e78f84bca29b32cc0f48cc49e2b3c54290493391aa073c4994e879d0e331a8a5ccdb19b20f14669505f8e9612ea6dfc97506fe2512436c32310d929f62b98a7c975b01045d64d2591c6192447240dd839e219205ec0bd01ba4502634d05f18d134866928d211b7d451e62c81e718b53c7e04d8f1ea26f008c1d15077a17e25d273ac88b0c9e220a48ec53b1ce9110e4928915088624721ffd18707fd35ce6b9892fa0ee25b4220892ea0b305ac523916a8a33416428c5125892e3f644014f159e2a07ac88fccd519b20efc6695117830e0d72868c6491f4941de21f84451269416683b90d0997f33041e08cbe87ff11742188b4f01220ffa743ccc5078a32fa733d1bb0b5908fe11f81fe8b5f16b42d7806304bd1b4e0e786d29cb7331c82c8cb49bcf00fc7574de1807e0e8a69ec64b13f533be2b08bac9997332c0f58cee9997332c7338d3d1cf9377e66283c319810a7e6ef829f1d0e378214fc2a3053e379a6efcddf1cb5442e4c1896b8c9625aa787cf0f06b92eb65d683a2a1fb008c00980eca1d714ac20090e295733bac55c4f2f8c92222a0c3c089030d3c3e79789e31e1e117a0c3c099030d1d0605a8741030d437e6578cb3077e32b278accc5197e0efc6604ccb9e2a337c2cd8cca9987334c1df8cd4997332e46614f9981723e62629c1bd037e314a868c96f099a255a865c39708b1432622c8a90a18b088c4924c158af2155a5d3d0170aad16e62dc8ba70b7e132460a50c1a2e218f285fc64312f142ae32188e69e6f190c4a44f2f813a3cba5ecc6170b963cdc31e8aab0a6126761bf90ab13392f1e5e3864f17b142c689e82c4a12b1c945ee4c2f8c9e30ba844c44120e30dec20f506189e211bc3099021079a12e2826c37b074e107a695c61b0eb92d265a489c91a55358e1e48fd9072e358c60480390002468c03b808b01660fe432a50499c42186c66b86390f2a10d41f9876b208b008c0914ffb9ff606e45a54aef800a2bba612c533184940de0d58216a05f051403b84550a6118ee121863a956710cc20a49a7934e035c55947af88ee1eba7b7c5e909152fce29c85bf1edd2ed65f984d1176933be6738cef0b363332815c5f50bf92e2e21983da97032e2c5c05019872e3f82808c1b31bf9179e14085e70c4d403e29d9130a0132424328897484e70e341394b87970e240279fc1e120f1039607280e1169129ce79f91b1036229ca2eec5dd12893f4677b80911be13a467e98fd91d220f2261ac863186a24227d7d03b1f5d3ace30c8eb29def18643fa4bc3864a2f0a363c3050d8d3a5e2fb8fd08beb17d477b4b9589263a5a181c16d06050da61b48b94845711cc86240a584560292802c61324493f7612391e89fa30dd488f44498c1211227e7c01300e600fc6044e199c320fcc04d8fc581ea07527e0c64914213bde2fd8ef70a113c6e1bf837d125528be3248a2e873f17f41b58493073d36b64e6852c98a70a5c0004b51811e36b2028c05116a10ec61d88f1a9703314c5c04fbf8a5a199e333863c9f5f172c69885cd0ff13e9647182d711153ace27287f4963304248ba8475093128be7598a2f05ae2c62297cf8506a214ba7c6c6511449284650889549ec7185c3ae44d5966613545944d698c9235a24dbc0d7136d3cde22b87be9e4b192c57f4df388620d126f8cf851f7e1cb269bc267162134be29c8df28da71b4c6978d371be1205e40b88709e3711e425c4ed581ae3b523f0c5f10fc13c0e70c8fe49e031fa48754ef7860218f226cc4d912d93bbe1c68271167d3bb609581191dc13b260778c409d8b3e143fe8aea9d8709a44ee42f9a0120be2735c55f1cd51f862fb87e10c713af68268638968b19345a24eb7a2d63dc42e383f09d5f444c0764a29819e0b0a4c8c991143204445144ead8c3631f2739c47b1ce537061c68dc09d57460c4a24ea9911e3a7e321888a9d3711342964e978192428274acc2909aa2ffa748c53f0a822cfa73ac5f10bf217dc8fc80c3020e02640b78e749d1b12cc7ee4dc18a760e6c6e444df88de137c6e04e8b949644842d64e7981ae21c273ac54103be4422739c621228d39ae24785fc9c83041c1614e218c360ce431e41c5804a004c0e24e1fa39a44b270cc471025203142864e0788ee445a6f4c60d141503fe30f82c10586076c07f8d7695fb2bf44614de588e217f26e5c693004d37264018b4a9b8f0cdc04f4919802624622a2c5f70a8a126459fc0e9167d1a4e34984989ad710bc8f246018fd218026b4c64b13d1133e4b684cf12a92cfe0718026964719246e34b1381860b12586d0ed2149277623280d7246612223a6c9c90bf904de26f89dc817704dc05d81388b8b001480745c38b86171404f431d863a2c4c18e8e41167d0c763a6831d161a2c8a6b3c3710e41357e16c88b69a4714dc6e585529943099c82b4bc99b9e0a22002c9251792328414e800523d6165c2768ed1060a1e645d84ca1924a2f2400291eb0b2e13b477e88d298fb348c31d4c7b8e0e1c0c8604c1d88de2d423fac7f50c712fde2388fe517ee14225efcd4319f92f6e8c38ee097ab17f4859848f08292f2e2bd857122bd2f160b3810a880708742e9440186a618f21ffc25f0b650ff6200840307fe0ff46b344039d16100c6b444019ad63a442008e8c97870cac6648aea976f))) (q (q (ReplayFast.packedGroup 6 0x41f252ec305033a297457890e30c2e019c32488ab0d721cd430284c50fe92bc631191e9232d2b1e177835c8d1706d46504067a1c6208c21e8af115fe188c8f483050d162d9c3248ac7186e2fac4f58b3724063ca40fa80671ebd2bfe8718df514b92bc631191e90c922c12566c1b314f12a1e8d48b8e94bb10f4524c6230b2128de32485dc942f19445664a11820247e242fc6391f4614b2418c19f106110f621e90dc891b18849174079891a021403c885e93e32b2c65740e58bee039424e49ef8bee490a1b3cf031fca3fa41b38e1893db11c49248de493c3444c07949db8ac645e4884499b82ce0afa21ec43d1046438a0d4c277035126062e08c309063075c733442b87ae10aa40bd18702451fbe86c90dc8fb70f541eb85288c0f19246cb443d887a0c4486e443d887a489440b8607087a48949254607887a0b4491282d710e1179651b84d11491122e06b85e517fa189a21ec64911c620c4324843d21ba48942458a4d15ea2f8c18789db18022ad47948067035e1ac4352821703ea0c145af448ba44a1924464843d0c92260486e8831087a192424588690c82181c8b786b50e76189c3558ef10fb616243f748078a7241723f7c4c513123f4450847db89ae13143118baf21162ed43f78bc1212e119c75f811116ad122e324843d21ba48946b48f2522de192c3588a5d17d230b4352830f1582019c0d7821703ea0c145b1443da44a494486e830f0c9210f48948831244a2b5459487db0c822cf44dc864b1666035c5938a1707ae0f541bc90dd0f162a1c0d78067100e353c265852f165910f689487db079a0f5c1bc8831244a188c325864909162fd46188d6915fe49344cd8eb908ce10f460d448ba1ba0c3c245499b81ae3b2c8b7448b8fb62bc4324864122520f5c2c483d506f241648d2883121ba1e2c5fc848b133626a44f689ef14ca06bc0e784cb1c5a14bc4f0448b84ce035c8b78ed50d66132c378848b08c62ffc4f8853112aa26240c18b6c97ff119c4b04bf997fe29345f18ab513b6073c0d780671a992bc6324883121ba48941878af113661e2c53c8067249d1f6e31185950fb619043248df516791f6e3118595106248943038df50c92188c5fc908b0fb6135c685483190623c7253dc64b1505299e3258649158129963038dcf1e5120c686e92250c9229ec1ca876f09d644a481e8f0101aa118c2f984750b1220c487586231f4a0bbc07580111e7d20c650b8a0f14ca299c13388310a723b7a53dd0dd061e434453d5251902e0b5c925c2dd116129ee3249225221a14ec780888b24961ad439d862714f61aa46c7861d02f1492e45588c91e52238a588c2691621365e26c8d969a17190492589ef167a1cd406b8d0aa49f03bc2ee8c40a49b468416886050e6a35a477f82d10c4645bc5fa524b8c82189c59e82d1161149268d98508a48f06948c68e4706b948363248a7b94f62492825c64b209500c60188d68941702149068a0aa0d30fac834909f175610c404a402d832200b2806c30d2019443631185949f9b156c1cf4dd5a2d63f340ff809d1ba90b7e44282df12112a7602e80832219280e54e8a02808b14f40225245a24248ee5ac81a2983f150c2e08c1ea31f3b4c8c747538ea608125d9c06100ba020c0478bb29033469440c91289b8f46949154d8389d6165219cc3391b8d33064e683370c7927d632889f487bf258c1ef8936975319244464acb9982079c66a4a9d95962ea45658a9c98f731ec6c15233871641b2915c5c90b8e027a547c6491d5520065478801243120be135882e953b093454e41f385fa3ec40f983dd1ee148a60c187bea44b0c3486e4a5188ce294290ac64918514846324864b16c54066324897496cf19245b34d63a032358a905c02f0ac5481e0179128a3d70fac38f50159e3a42625dbc09901360cbc5db46a1849a1a8262bcc57202947a618690f1a1ba43c260ec0e91839477623b8c90808b01142b14f919f2218fa8ebd15b0ba524c61bd893097332e64328865318452756222844113a92e665cc864f174516ae2d885ab0b92405268fceb706ce3dc23a8c6510c9e241a31dc7650ea2347c3b441e583ca47dc31d51c982d218f23a9c1ff0d961d4a8e2cf190c79470e3be863c96a7049c0b6863c925f009c5a980c30979110e4978442a377302401b91bd00ee10540458c729f97083c6cd404586d601127d9d211013626f2281c4690a05275e1bd837f13ad2ed65da84cb09ae2eea70dccb11c423e5c19b8fb30f292e2e5c58414968b19245a245038222140a59cd23f09c21cc208ac7771f96045470d46038c06181c3248b38a3630e3c20e5183807e00dc8e74e6f8c92133a4e7c09d03c9272e737886a8e7f272c39f89ce99e343f46f04c3f99e230fc67b4273873609ca61fc3c119e5304e61f841a91ab143c67c433591b2235c47088d511be0cd446e4343813a0d0a2a4c54923ba460a5d5c0890116175a2dcc5b91756132460985bb182d343668983c31a193a7632188ae9cdf25bc0ba89108b373a74737859b1d413bbe2fd8eef092d04a601183ef025145ee8bd86432471468e2bd85aca3330eec1ed4f838c323e0a8cac1ff1ccd460e1f485b0a2ff19144bf4f1d8c963c728b8c64311c545b64518645115d130e25e83d3098545662228b26a2a7237432788e2922b245c48a8381123d45463e185949997) (ReplayFast.packedGroup 6 0x212c00388709337153c3228a0c930b07b462e48318c2a1be40ef873f93362b3a37cc02104ee29e22e1c59f0b8502b618880ac8b8737b4651459f83da07a465d425f930a305a056c25f1b2a3bf412f8543059618542cf8bb718fa0b2c12f8efd0a86162c418859f176e3c141828f1702463c848a78e4717fa414c2bc85c3016230dc077854f0386131416582bf240a02b4098870f06f210740d386f90e7e27548a6470f8ab21c3c5c486f100f102b662280ac976f3c5c79083050c2a0b2c5db874714de491a5dbcf1705960d2c2a191a3159d167e12f85431dfa1854165859f176e31f613b81d91893449c1624bb78596167c7828efd04be150c1828bb70d962ff48298579186f0af42b38fde857b12bc15e4bb781de150c2a781c305960d740c3872503fe16b42bc8bb7107230dc623c78318b130de077854f03862fac6238c1790de06cc4484beb9892349a2cfcefd04be150c165858b106218545f582770b3d2fae77e82cb04be162c279854310620c1430a8beb065227b460b4bff8a9e070c2878bff0886394a60fd01b19fd305e2a781c317fe30062878cb697ff2c0c4c281b310dd2ff62a191a297d7150c1ae81870f0a07fc8d182be90630084007802316163724279425f84be1dce19587b284bf3bf42a7859309de03bc1eb82cb10420c140e1825f0022003c02187731e8e3c5c2608e471e9a041c8b085ac8ee718543b990a50bf220c212fc54f0b260b2c410825f1e8e3c5c260834b014e2b3a1ffc34b0b5a029c884425f8596153c2c9882107fe097c418c61517d609dc41890a497d70c143b9919501322faa5fcc54f038645b44c28fca87ff0b2c2a7859300421dcc77e84ef0f060b2c18282791042185458691611f423bf427780ef07fd1dce0ef913d222d0ffe2a781c314de14248b6850f130a368a0e4c54f001a007c1d1801b01e2020c0478061003a35041ff8bf90ee640fc18b875b0ebe07240da90de97f3020c006808f003601846a083ff18d21dca5f5c327159d2f8e2218e4c97c309e48a14bb7820647347ef4b698ad215340834b63a2fe25a259bc6451329032e06589ec95eb406c1154aed865631f2567d111210d2b261f18794819717dc8b080cb0a110f9604583e5089a025253dc4ed1df929e63c282c294e7193c4bd4a6f8c2a299e2fb85fb161929561bf83a4948306d46914a3f88ca132441e4a07807246f24e9cf951fa926160da90bc92d726745ad8ec313a51f7601e81c88bcb2904527899d14a9135e53680c32149132e2f284cb09ae28e23e0c08b08a646623dfc54f14e51e0e68d86430bb91dd651f837f14991ce6710861b19811c76136801b011a2d44720469582fa3c8a1c9c0730726473a319cb510aea4422312c6230c3b47a459e459f83b242922cec00d003e0e8c8a444d1813a09141d9858488db018431941739e0e05cc7f6446b835a43721f0c61d08ee2e4a037c45300dd05761e9858482b305646e881611c2d05660ac815d1bc5036e06d85ad03fa009a08cc3eb0232142a0d6c31103590cfe0128c82835b489492881ad21b906de13588b0835b489418781ad067e06dc324864b2342438456041b7a0fa06b618783050c920cfc0d68be90f0642ec50041ad860a2f8c320833f0b3a1f041e5854f21d22bbc32484d120f614dc1fd87df14f22bdc57687dd15b6181439c81f504d61cd40db81ad0d2a1c74235846d08d2167c1f08fb489a341ec5378acf09a21dd22cec305061e0cfc2ce86250f7e29ec8c58d3c8f7f42ec3258b0e8c4b41f42cec19d0c4a16745f58bfe8b3b18945f1819d067e14dc2cc8bf90c0a2bd439a871d0ffa1efc5db879507ba0f8c2ce8aeb1b211dd63138735140e1c246bf4625867e19043e088e704ce462c85d8a04867f0c3c19f45c59f063b1219fc33f0b8a25ac8f7830514ce06d43258b631bea18922e2d07d067f2f8c5fe854f232e0cfc4c283cb21d217143ba864915911dd635c86490e6a305c2688604867f1904182833f0eea19244554775836a19245f482810d6237d43868b36867f2f8c19f86b9036a1dd4324873516d2189c84d84c506f204dc24f8be1230640bc8e74775836a1dd25fecbfd1802188c2a7896b0c92192c6b48c3117ea122c3128eb91b1a05ac60f4c01a0fa2ff6182819d17fa2fac19f8bff97f2192455a848b13512fae35c86490e6a3c0431384c517d6438a5fec19d17c6231c3e0811515ea2fe62628beb9dee3f0257ac6490c0a2bd457d873508ce1bac2ee848897c7153c31191e917c52fa61348d3697c743743458bdf861e070a5eace210c3648ac31c4bcb8362085a5d7c4710fc240aa5b3c54316951a2e5b390dc8c4b189432491a115821a2c6144b638c922d8c3f4904b13892d9e1868067167b465c16e8f2e966f25ec90488aa922b3c6c48a412988e204a2599c3972249151e16790108353151c0d44b2d886a3a5a36ac4730da92c466f28bd481ff09e407f4b058c3e2f2a2a2c5470a89011e096804695ff32041814af197be3f9253bc16503a929968228ce080cf0c4403349c7938e18e23c1c1b323162c443c14067861e019a52ec4d70915019e871882300ce438c52e8af114ee188c0d98aff06360c94324864b1ad246845f48b631582299484d869d098a0de41c0811117ea3fa460d4aff8366192432591a12316099c4b590570ffe30a2578c62323d2)) (q (ReplayFast.packedGroup 6 0x170c2bd8f9721ed0e9618783a486ef43ec1bb88bd116e28fc463437783660dda1d2c2cb0086185431784f10a9e164c0d3830505f613b43e1831121f6131412f8377117a267445b437786ee190c4b5895885f70b2c30a80430c5e13c43e1854f0b260bec13682fd1f2e0c3489a42fd8c2a15c42bd8b0c85f7010c16586150c5e13c42a7859300f213b43e182fb246221f443c837f0c86289c7cb85b50b8215ec53785070ca20f741d28a2c85f70c3c2f280428407357c47e41b186262c2a03cc043040606c4189804304060b2c30a862f09da13143e182fb00f248c4411830506221b742ee84890dd23bc41bb82fd15f50dde0d98acc85fb2bdc5848adb0a2a26ca03cc04305961f0c10181b105f6185431784f10a9e164c27684c506ee0c5c36e854f0c86289c002830906fe20f403c86ef0dd2194438686bb0aa215642f581b315ca231c56b89bf05f90dde021820305f6208c1bb46dd88ce11944a543778596185431784f1098a190c494864305961f0c1bb81b311990bee02182cb0c2a18bc276860d128a208c79b41b18596185431784f10a9e164c27684c50f860bec36e81b1124a302c1bf84870dde1c346a888aa8363153c183830d0de600142e58dd70eea19445c0883d153206c45c647758b82248a379c30d0a9e190c3288a9b17222c4c0d8c1b113391b7618689450ca2240217dc2cb0c2a18bc27684f1098a1f0c2a782fb0622266c9188bb7036218342338643144e00144ce837f117a3584833460d91760b6448042fb8a9e070c16586150c5e13b427887c301de0bec4cd923104b61d040d8824d1b3a183445d88bd133a1ef2306c2d9170d0bee16586150c5e13c42a7859309da13143e18305034e0bec30685dd128a302c24486ef0e1a1b742ac42fb8a9e3cdc32189651742270c77a83770de62d6c91b8aee8407010c16582030c2a18bc278854f0b26222c30a862f09da09b42a787c3062a13c418684c51f1a294413f800506fe121c377870d0ab215440d585331faa17f48898919090109fe32186511465080e02185e5062e010c2f282cb0c2a18bc278854f0b2613b4262820324622df45db887d10f2119c1bf883d14161bbc374870d0d7619442ac8a09145a09fc3218a2706121ffc50c899105f5179616586150c5e13b427887c30bca0c4491888790ca21efc50045e58596185431784ed09e21f0c2a785e5246221f4321865116261efc4ff45e58c2a18bc278854f0b2613b426287c3060a069c2f2860d141e293450f87750bba48d20d3c7c31c42069a2f2c643138617925dbc881117e0b6448248ff85b223fa5bec74110952c4e0028b7c8087010c1898a74959b255447b8ec310d129ae3278a6a94eb28944118914944f223c88788cc944b40d4321864f12e1280651289ff933a289a065c8c70366032a306c60d159a2802306c1b1036a283a291cde90c1a06c453a40438086148c4ff858b0596185448a854f10422c2e13683150e1e0a6c53bd1d9147b429478590250586283604c810693ff185416584ef0c5d27b618392048a47010c2a785230b2641946c4499b912e0b644484915947a214e441890705b223023a0c85505b2213a39fc65310ed1c6e13686150c5e13cc160c2c101c6455c0d190a48e1f3dec160c2c1227a2c4c85242c185860b048e585ee8a47010c40e4511982611621f3c61505860b042ba912686ef0dfc4ce855920ea3032021c30d0622010a0f6c54f141a214c0d881ed036629d42888cdc8407208c75441318c2a00840ef90ec8197231c0da89fe815b185470f82be808702b42a781c30c2a032c077825f0086162c5768c468087208c77e80cb09e6010c3a08f17015a0c1430a8131240a11dc7f787951fbe46cc38d41a98a9e0e7448a8be2826313cc7a385230a9e164c12f80ef1e2e070c26282cb024e1c3c1bc8915040606a4193825d016204c41f3885683530afc2bf81a884070de47a38523096606a678b8f4723a210540588f4d18e63df42c240cb8406010c78b854f1dfa0c140e1861505963c142778593034e032c0d44203815a0c14425887110ea21bc5208888834f19a4195857b159d010e02181a70a9e097c07782cb06ba0cac0e18c46834f153c18282cb00860d741958f2303863bf430a8f0509de164c06581a70353305c60041a78596010c5ff835c8197032c2ba89ec81a303bc5f58c41041e08446d34043815a0c140c382030e4a3bf430a82cb0086162c41084ef15da20c4194883901a203bc2a781c3182e311a068c0ef10fa2fe473c884a80871cfc02188231dfa0b2c279854f03860c1426285c30b26266c9028a6d01a23fba021cefd0e7e13cc2a781c3015a0c140c382030b2606a43928bdd0af615fc2ba8669034e2edc0218e0710720ddc1bc841d12290dde2ac8b03171217b440d864f0bb9010e3928efd098a1c3c1bc8b0b01de2ff453b804307ea0ddc0134bb781de06c40f68d2718b9069e2a785930af619a42ba857f1dfa13cc3928bdd030e13144cd8e071a3a20e413281a7176d266e447899b0e1e190c3ba4a7797fa107239fc54f03860b2c7828a770e7e170c5ffc32b1d5129de30a80ad060a0b2c782854f0b2615d42bd866914ee1c945ee8bfd23a22ffa60bc54f141a19144294bfd9dc6477c057801307f2025253bca7713d92ede12f89d494f3481415f41a786f210740d349d590fa) (ReplayFast.packedGroup 6 0xc3c01d4195832a08b433542d989de3bf2148d1d70aad04be0978dfb025e34e46c34243a27a448477941bb8bee14fc31089c91422009a0d3c5410376158a0b8d01b1db503463108be0814f28a42fe403b8076188c59a8823227e00ee05380d10c3600ec0d382cb166a1f0c3178691039613c42c384af2462080c04b83a702e207b6844822282e30344053803b166a05c439c81ed0a5a456c09f90b502f507b616580d10c36029c01d8b350c5e069c39c84f104061f0c0e58587012e0e9c0f69231174e096c3488171061619443508bd51736090c73f911f0bb20e2c2ad8e83248a2c32121c24d0bbe28b450c81f51ce1088e43d88ff1171072e43f88bd05b2240a0b8c0d10076335c18c40d1807602b62f28a26812f221c48582d9118900ee41190d710460c440538a7b01de0c140d3858705961f0c01d80ad01a2025c17d8fab1bf20ca40918170812f29ec00582cb0f86072c78b834b012d083e6228868839729ec12140d18076029c53d8efd098a002c0d3858705961f0c30a80d103561b9c13289d510f221ec1bd887c81a300ec053800b034e161c16587c301a23d1c2608f990772221c43f8879111e21ec752888a812f161c4ed8acf1ff2025a068c03b034e02b40538a7b01de002c2c3830505960d74193852d0a3a3c3410781cb01a21e0c7e5420f8a7a106489440ad8076029c1828efd0016069c2c38a7b05961f0c30a817d23be149c1ac820f04863c247d5855d0ac21b9c1db878506c20d342fd8277015a2b3c2848e8b224202747d382230bba349c68d91e1049a16ec66f422381de348444d8935049a36d488f8222848703bc3c183fe841f3bf429391df02fa29ec07783050016161c16587c30c2a083c7848fab0aba158437383b70f0a0d841a685fb04ee3c340568acf0a123a2c04e824314963e9c3c1858118823484106911f1469083e8ef85870c2a0b2c1a68acf10621be45259121013a0ee4786820f01a2177468d91e10b7621fc43c83a71ca100ee05381a7059600ec148869506ba0c9c6d646e79f5628f2148c7c31e2e3d1c3fe8f49052116062c08f4b1b5d00ee77e87c30c2a149c1a6803b0df207040208737083900ee77e852702fa161c3e18615069a00ec56788310df210745259121013a0e641c5855b22d62dd48e8420f81de161c30a82cb069a2b3c525803b041e03446cd403b80763b8c2b1800f0f0a27ba0d3c6e70dba010c4bb80a700860b2c0d390768dcf029c2c986dd0086002c4bb46dd8086485a350c089011611543fc468d8c2a1a3226bcaf316ba2fb45568bef04d234ba03ec07d1159029e26b86a1014d135e32580a680fb24dc077923d00fa2dec43540a7814e25bc32784d68d43230416e88828c1b14f473345ed8dce0d7228ac1d914d1135e053898689a700e477140a7814e2452257c60d10f9011629e83770c2a429451e8a4b1d16011489491bf1ff10e960cb8e8a86ef18540108e8b21d90af66248b0c8407080c43c41ed933621ba094c4710a7a379409487911391029e3b980a70b0e07b2148c34b1e2e2b3a0d2c5430e8e468a053c1a506ee070c2c685610aba3eac7848efd0c2a0b2c18887730522483c27980a71e160ca415e91c7058a272401c8171988a05c2053c1c30b1a3bf4165855d0ac20a4427983110ee60c141ae80a70dce290c8a782bf083a48141d2429186223bf430a84e305f63c2c8af8a6f0522127217dc35d1e2e290c56741a586ee070c2c685610aba3c2418282cb06221dcc1a6873705f60d640c38725034a3ba48128bdd0bae0ed453c841d07ea39a478a8cb9178d07a664981e9192910667fc9194874b411c1d241df83be2d6489643ff930a31621bbc77306ed0e961d28b0317120ffc2698c3287ff30bc3278ac316ca30ac0d786a0874b29ac52f4377859607b41bb8efd09c646bc1888e69208e346c46688af035e31621d1d0471a350e2e1c5839913910dde2c68efd09e60ddc8ae891d0ac50dde77e855b06ed029e182861506ba3d1c26080a707fe2b9c92343778c2a0e6c247838d0e99069618283111dfa18540c3834d05f602b47339195095e069217dc311030e0d3441841ed808620a203ccaa50831010e02191e900f107260718c1c8353187c26b418b8bda156203cc043166a208c31290d70087010c2a782cb00f2062c00d800d003a40a44e9418b9e0a0074186826d011e006c30a871d214a3d4c2ab40798086003400f86150a9e0b2c03c818b0c5e13c427683a30ef606a4101837f1eba2ecc4cd87b9195906a6021818b0596185431784ed06220c143e18091003e13c41d984c500f2153c0e48593034e0dda0c5c0790086020c006808d00ba006c02f82fb01e206a40c58a9d188a1d020d4c3a50086409c187804300c6153c17d800d003e0b2c1d2882107460174041809108be105c2c980791eba35c42e1857b0cd207b40d443a59dfa010c17d808f011a007416584f30b16077c567832b14490bee021903305f62edc03c854f1eba023c041806300ba01845d9923104c2266c3dc8e01049a356c27f8e4485f7208c51240798eae010e30a854f0596010c3e1862f09da01e413681b105fa3e5c18690f680f30bec02182cb0c2a18bc278854f0b260e9428a831700f11796321923080f3010c16586150c5e01e4278854f0b260e9491887c30c86289c7cb85f505f914562a781c304b6))))) (q (q (q (ReplayFast.packedGroup 6 0x934125890e867b0dc475e422d845a129c63c43378ca22932194c64312a90c9e21384a4849f093c4554237a00208dc380431d92aa0bf63288902805b0c5418682f10c5a00b2147c3610a1109ce3288876805b0a4c01642298c9e48e2046ccf3078633d2016c28b061a00b40468a471a6243da046c30d05e200b414a831d0b0e1844186808d0212042c067800f13c63b7424c8bcf1ee62a42046c30d06260c1c308808d04e600141938fe5093e1514147861106d60c34189825b060e431c268833b010e345c2e090b3012a0bf4114432784b61f2c72d873f1b110c76189830d05e200b4183861105ee0c748638cc90fe90c761898307061a0cf42948d6b0642096c0fb8e5b19f2109c87c426184960944455408d803a023c0ee808d0676020c5d982610b0e1d943b487570f1e32ac3ad42fd83ee06248ed8d89099a45f217dc22d0782334a016c315005a0234183830d011e0cec00d8109003a07840418185052a18ea16fcb8f19c1037606e8850805b00b42c942db82d6199411342c7801e44da13fcb8f07e109ce186881c825f38145ee402d862a0c34178862d06260b1c2b0830d04b600b482c853d058e04bc178862b04e60c1c19e827f03121f2c72d91b50642389a13fc53d061a3ecc1f29069213e3b1c294427384e60e5c1cf82da805b0c4c1638561058e0c3409790e5052a0bec183825b05be0bf463884130152153c18e832707f60ca472d827f1cae3994742802d1ae90ca61868307067a05ac6aa894d0b3622a213fc27f1e950c9e12d8ff903c2081472d8d551e190c7618689b085fb0cf417e832119ed0bf60548d0d0b72440217dc39705b73f941868307067a3ecc19088d4858f0c34178862d05260a54097830d22520c1c24f833d05b62b4c16382df81520cf4862831d19f50b6e18682f1060e18ac894828b16022a44054833d218a0c744d88ea0858f0c8461f412f852a04ba160c2371de5093e3288896825f04bc18682f1088e0a4c127428f93c63b82127c313061a096c101849f03ee396c87f90db0ca225142648954825f0c34178860f0ab61584097828f007e0e7c8898e911f2904be18682f1088e0c4c097422d959638fa097c30d0ac20c1c116812f062a096c307875d04062e9c0fb8e5b0582093c47e42c19bbe0b0432888d1039e242a160c8e3039e25ea127c65113a22f4c58f8b5715c62f02097c313025d08a62218d0e825f080c18a830d04b615842ad8ba70c1e08a4186818904b60c1c139839b072e379403f8b53088609040978e5b10c2215c266885c845b080c5d8822c848321e443f88870db6212a116c561061a11641898e9104b608a63e58e5b03ed080e63091731de507de43b81ed8ca2222a0f4c65d19d5073660f83b6839724a44bf83a712b107268978556838f405c31c41bb8862155a0dcc22903ed06961e4843c8263464c45640f78be6299a053c49106d20f6a04bc5dd1a3616ec8f040438fee194c413403b814e025c8f4803b0b0e010a01dc26d0076010c8d28091011e0234041801b059634d41638b51052247a204bc0a70076010c16d8587014e00ec16d8043234a024404780830596174c04b923101ee1f0c2c6885308be080c22287891a2503de053803b05b6020c048808d011e34d402191a50ba60b2c6bb8acf14de02b47a785570681029e01d8043014e161c18680f6814f0c3405340f78eae1e7c16e875e814f00ec041800d012202340478d35003a1d5c187825d0382170a021c03b00861e3a01dc1bb014e188401d826d059603dc29d900f14763f542c48587039a41b207bc0f7007606ec021813103960b2c05387c304da430c3108315062630d40c491d90b163c14317891f1e4e29f41f3872908b2069453689ed224e150c0f681b8834b0c1c0e385750af6069401c83e1181103de01d81bb008604c40e582cb014e1f0c310826d060e3f5418a81c9186a06242c5862f123e478c53e83e703d21ca4120857b13c603da0ddc2cb007608b405382c1049e00f40dd42c1807647a401d82cb062a0c1c053822d061a0c4c12d824f0c4209b43e1858d1e0a18bc0c490fd0582034416285c301da449c2599205236a00fc29e91bb23da1ca443c42c180760b2c053822d049e0c547828f7b0f860c34121881c837706f40dd8a3a849f09b414d81bd037e06ec25541e98596029c01d804303961f0c18a8c35031207a4442422d8262029c02182cb104a072a0e6c3151bcd029e0e680a70076161c8f442238446092c77d422393fa093c53041cd839a010c01d813103960b2c053826d05fa34c20e6c13121ed029e01d8315007647a40e6803b014e0b2c30a822304da1c3a053c615039a00ec13682cb0536157451e8b0d1e16029a111c68d0b1a1c6c30a826d053606f40df80011cd618ba0f6c0391811073601d813100860b2c0d381cb85be25da0d3c26d0c2a06c4160826d05360c4c53b4131861a00ea056c5f113dd00ee01d822d0086485c2c68b34807702b401d8131061e2cd2098c0430b0e1b744ba8823217d02b653a82cb22a216541658a750b261a3401d822d0396025c9188203095e0e9c0568e210262069c1218acf066e07b47108739083a10540389081013d04c604b81cb074e18241658a750d1a12bc91886150c5e13141bc855b1dd6107c37784410e26155c8ad82230b6a04c41c5856f039a4292056c0ad045b) (q (ReplayFast.packedGroup 6 0x17cc7eb8fe50f260e547688efd0b0e080c2b091c306aa07341828b5306ae0904622822d10b904861ca839b01d6031c18281210c1e3f32090c39b01d6031c0108493072a13146cc82050a7a324428c81211a3e08fc6ea4205872a0e34262836707ee0814200843d0abe324490644a9898a127c24b80c90bee2dfa200c98310420f7c1f38d5c868b01b418883970aba127c5bf80c880170d14335800b11860c4412e839708021314036889b093d100633583450016230c8cd825d061e224446491971196183c438824d0b0e231456e88bd0b1a22dc1d381c70ef613b434883551d010976335919b04ba16243ba878884bb097433588c90b8221c212ec8c50cd60d148cd831101de213c464875f0f12183c254864f11821e84363830f060a22f445f8b53116604442c688b7174e0e9c7088e1d080208e412e80b1188912a6853919a868b0d14461800ba336465c00588ca868b232432488cb068a466c3078fb70f7d0e06174820319790d161c088b90c92232c2c688b70882161c8cd84a90ade1efc441919b0656080c197832d118a22dc438860f117a2e9c1d383451cba27e44f8456f9172192446584a90b1a22dc2208587118a21c48cd8ef30b6a1c2445e86090ade1c1439386510bc222d42e0c24d0b811c267c2919a8953161c46288712336073c45888230f7d0e063df86491196466c84286491196161c8cd858d116e158441185d110e2231445881cf1172110430783810ef613b427388bb209a22f21c0c8b3116e466c743845906221d7442788bf16a6044464542e588e214247f08f571809002e005866a82831f542388fe1028245da005c8710952231400585b507020b9445892190e2a1c246c985c1861e22421c0c00b0b6a153c1c088b710e212a44628535210a3b4441288b309de22f445d860908ca20bc41188b08017153c1c088b7001622e446485c11da213c43bd45c19de60d44820877a89531d6c1c0c75f077a0e0446287650ee90e062b283bd2371002e182800b04d70c3c39f41b78aca164a005c789116621c446184a904d60c3c45d8891070206dc2ac85b50e0e1c0c64788c70b822324462864f119a230400588b089531e2446a87750b2509ae3c4860f116621c4461882309de162c458862f118a09ac165860b039e3fd479687070d6e1bdc40082a90ada12a445e48d58f121d7c3b2c765118223462768bb0919b48647f8906291070ef4324864f11962304297c4e70f861cb4441852e914b0e543b784eb113700f406448839da2183c2e7cf850b9e3c64067802301fa12e22e7c4bb227615e42e7487380223462069ca6501a510ee14c843a90d317cc2fd847514790abe15781088a271b6c8f083a70a250f7e1ef898290af208c1774853807a145a41ec53f0ac520c66268c8d0266317a413c5bf0bbd208649b918110d51cfe12f873e8fff1b546e542eb966a4374175813119511fe68818db88fdb190c594443f887e45623dfc65111691ef691e8ec88f7300ec92888cb204623920f9c6fb0d7e07ca3c7c623240e10f233ec67d0879050601b80c5028203aa3c4d19711951dee32788c08eeb22ec2c388c30ef61dd445e477b916e0c3c12f899c8eeb1d7c3d088c10ecb193c46441b78eca22ec462872d117a1dd4459860908ca0824464865104be22d47968669036d1dd677983250cd719ac45a476591761cb445e820904be26743adc58b116d1be67a386f88e9b190c56a42f18e960bc23a0c3cd21c91cfe45288c3035e221239bd0dd04b6280c0e18131166a38da394c72102f519fe7158e311c7a19fc6ed47218c72091431e46f984ba2bac7c743ff87fe317a164d12b059110be21786f88e3b0c1c077471b8ab6444a064c0ef01d6032424b47019dba4392258ceab130d12b624a8de687a70f4c25884ad1acd1be61e887208de700ec0d68a1283631854171882503610fc601189e51fc20fc2374c5d71b8e174a373c6f11edd1b7601d88e48d2b00ec46c887f0d2a0b4c1868902811b023467b46db96ee245a0c5c0d703151b4e1168e5a864f0c9c6e646a189e22ec234ac87f059e22f2346c495214119ae32888c88cbb00447c3463b9bbe331a2f2c34d0a59177e7248e7d042235ba2ecc623246610f22dcc5b9061a22dc8d6803b11a516e686d803b23ce288a2c0c58115d20c342dc8b6e8b370b8c01645818b722dbc87a858110462c6a2c0cbbb0bbe2a8c2cd85810bb22ee22efc5b9061e2dba2ecca390b8709340e78f671e5116ee0fa87ed1e7116e63288bba8a3b093428e459b947200ec1678b1a8b032eec3218bbf000a161c3248bbc8a3b06bc69f4223844614721e1ccb519660f0c657454590e622c48f888708a3b2e8c515824d152d13fe2e58e21031a027a0a3c147063104862388fe517ee04847e48cfc89a32a04553899f0da627da260c4a7111912ce01d88728337066c2fe44af8c8a2372178d0a30a11066e0cd920083a70bc418682ee832300ec5179118814b064405281e703a512ae5238556894f170c83c44a584c207da22fc2e31fa9111e6738ced09fe3232213c8d7059a22ea20fc3952251106676b8ad321ca10521f3c8ad03ea23e21f2d0b91d6237621f0c089010e0cea1b4cb591db109861b48261112d08b611683e103ce2b2c2538c7687c332bc2538c74873f05a43d9438b871609441268a9287172ad41258b8486d3) (ReplayFast.packedGroup 6 0xb8c02281b080d30454055852d01da0a44034903b22b614ac27887b3027a027c059814d139a1e843b08439027e335c184800b0406083a09fc11501ea02ac29680ed0522142c22d850908fe17ec034903b22b614ac27887b3027a027c059814d0f42183c1d4804f03023b8209ec16d0f6e461a079c0ab0a5a03b42f8877701e504ee25381f6822b02ac296852b07b2165207ac0f50aae02ac296852b07b2163a07ac5571f2e013c31f86390be614247fb8507015614b407680690a5645ac0bd83d90e9103b62168431063d01a6055852d027610c4055852b0a5a350c034804f01ea045409e813f21fa03bc07691e9007e13c43d9881908ba06c41f0413f89d6205c0ea413d80d204f4238871c827b03d43bb80690bea04f430785fc827b04ec07a8507060e01a4055852d022a40ec08f83090b92203c66b804f0eee350c1a280eb0f221cda09dc04f01ea1ddc7cb86390c7e17cc2848ff70b5903d603480ab0a5a04ec22680f30be6142409e863f02da0bfc07a413d815614b409d844d01e617cc2838c710a1217c4228829123d214ac81d873900d2350c0278367013203d4184874901d60b943c882ea827701a4055852d027618e421880f2827714b42f9860f0a0e47a408cd01b19c103ce3908e0a80d301a42f980f280d301a4079c1430a1101a60a1847708e217dc055852d0c7218f40968d430a56013c28d850b08b60c2c18a8317029643cc079808708ae0f8401d856901e2400c27b80290c5a056464c8ccf189a3f7403440f3862a1c84055852d0a162d3c23885f70a56350c3469003062e158c31c804f015614b421887212076217c08c845d0d421cda055d03b015603cc09d85090a1617cc6a4872881e702ac6a1804f027a03cc33385f3051d03ce055813d027e47a46a1903b023e05042f985f10a0e14240b48529150a19cc199863f2456486c079859082d305042f985070c3210cc2f880ab027a04fc8f48d43009e149c0c882ed01de1a3427582e50a42163c1028926828302ac09e813f23d2350c027875d0e4218e410e80ef0d1a2ebc0a085d2827f013c3078761073e1c74770413d8bea02ac6a18e211a56186c66b80f50a4e48b40ea80ef052a1c3a055d03b015634ac30d8cd7027e04f439485f502d2123427b8471175e379414781151ac615320b4c0ab19ae388481d861b027a1ca42fa8cb10e4220e432b813f23d2013c0b48fa106c200840c14169a0763acc66b8e210f2a17d48f48cb11f2e186c0278509165a11fc2b482f30306429451e819f02d1060e17990b0827b02ac09f91e91f2e16d4695852719ae186c01d804f086a08fc2e3821d1f3a142c283811b09ee043c09e85fb0fb6105c1798591147a0ff418b843d09ad00ae0158033189d04fe055861b0e4234ac6588f9719ae3884027903b0f4204fc3bb85c70e52195c41c85f50f2a17f422d847f030318b48529025053605a61138318827f02ac30d87211f2e335c70d85d3086a04fc28540ab82d21ecc055859082d302ac0278169150a0f840c084f10b25060602791e906121cda0b4c169009e40ec0c08b4d048a10d419d8743030906060b480ab009e061418b804f0aae05f68f487368157013c05580b502fa0c24809863f04720c5c10e818082fb3dfc7c840ab809e02ac285850702ca17cc31e8ee10e4218e47fb811d1ee2100a055c04f0156155c878417ba09e3f82055c04f207610d422d817d02f6174c2fa85990a7a0fbc8ee83bb05e2060404380a1150a02dc05780ab0c1e1d843d98ee105fe0c1c3168545009605641c081950bba20c43288b87135902ae29e85f523ba0bc40258a85014204542cc804f23d206441768183087a02ac65e829f23d2360c51b429f9af236ec0b08195988236dc6d48db11b7610841068194830747a402782ed0322060a120d23d140636c20c1cc5f1b0648f20c0d03b10562d34760417d81121c842f98509013241bc027d03b060a0c3c1208353030205f4555922903062db43ca809f0f6618f431f85c90be614247cd8361001e008c03b83f3009e14a414f85910722107214fc18109ee358c2c7404f84820d4c0c0830502fa1e5481d8aab0c7e060c04f85c90c7a17cc284836100460fcc02787b310462db417885271012114484e8aaf053e34921a9c241061e0c14295852d06220d4c2ab872d0c72271c31f85f3065e2f0c283812301ea1ff422b802101a639648b583f109ed0d4e188852d04820c1420080870ffa0d4c6fa80d30ed50d4e296840108ae0c4418287310ffa0d4c2958823080a13dc5d7863703a7074c1ae4405904614b4200845706220c1439880870f2a0c343fe87e1016617d421c830f0c1e1d842fe80ef04061414005820f880a083c622885a880b3114432420f841e12a4622840510b912a626888790b72170c4694405988a0e9c838885888030c3c1208bc30f6647a41a9885706b90d9e08a85d286a714b418782391ec10d16296852b190a13dc3a48ee519c10906182809b048214b421684048483172c04d830f10460c140c08ac90f2a10d48408d490c7e47a42f9828f06a20d4c01091f71f561a2c260423f886a3f0a0e6c1cd09de13ac84c422d85120a1c01d826711c908167e9843c839b192c32484eb12d90486188830f098a0d142548395024212647eb85f3039a131428c920d0f3e1fd20e6c4c5068a0c3c25481210932))) (q (q (ReplayFast.packedGroup 6 0xdc421784b719ba31e40b080bc82130ef43e18109229618bc3088ad31c0506fe2538140821318a410784ed0f86146c1de8cd9194e333c6698527192e33740ab8109037e157418a8eaf237a3174625806b026a0dec42d4109807607148ec8f6d0212448c34a420f8f860ef41868cc3199e3d5401d8ca719be083c2c3857f0ae607148ec8cbb131e04242e5834319ba31e466882a30c6a239a107c03b061a071c58083b904de0d0c1908cd083ef099c39541c1803a00340e041ed86f606420eac1cd09f103b610e81ed028603b40ea88fa81db083c479830d001607dc11b81b311da23d42c58191133a23bc47b852f01d908de10788f3001606cc7fa87110d6a151c41188ce841f23dc10788f90ca2190c32788e911f623c42c6852f03220c34477800b03ee23b42648587104616340c888ef11ea0e9c5d38143119e080c0db81cf197a18b472f41f783ee087647c820f8c9223da0fbc1f711e2193c47b41f783aa23ec3b488d083db23a432888f683ab190c47b41b7859e050a064c0c9093d06c60d88309028606cc0ea830f062e12cc0f68651036d07b625981430ca201140d988e910aa2414134811120b61a74475890a83ab0c3c87b41b791d2490448641b1836e229c0a188ab03622f5c45486431bea22ba0d8c1b7114e050c13e825f11561c4474e81b10d6a3cd444a86512152225a0dbc54f036d06c601d82cf1125069e06b819583660a248ea86e70d6506460c888d3028624945e68899230a190c328892911fa0014186800b0276161c4904191924a190c3288929104623f20c2c06d0879060e327893c8303129c0a1417b807e406c075871b1f3d05a62f9846f0b3618ba0a1c1f702860c3c43741439e5e223474f888f0c1e050c7db887482873cbc4468e9f111e0c4473a8141001609a409f8885036a212c3ab80450f42220443f84690f7629044438df5111105060f6830d10ed04fe4458ba90b1a05044438e751d3e223c0b4887b1116050c43f860f0eae21e422083a720e204fc43e416982d2161c4434169911605a4186827282d339d474f888f008a1d5c0a1858d10f2159420c88d110fe222c1d3860f04e622041888305235e212c040887516a604446c2414391162ea42c68e751116190c328888f0a5e21da0a0c88b0c92161c446413f89da1fd209ec2e3034d04ee16785c28257174416d411d81360472091c0450255047e06682ae823b02746f9411b808233ba08cc0d702224594568411589e23b4207aca5d127903ce01d81ad05a903b632788f081a7149c09740b589463cd2052c24d035e128c816409f83661564714828480d33de47e982f31239013e1be81b32122151a022c0451a6203cc2fa80ed00d2013c86e406980d2011469880f30bea15da034c069008a3d8c23b8115013e13dc07a830908fe11dc0228617009e40ec22883930a5a3efc3c280b4813f045407980a500d247a40228d310b9a172c027903b01a6047c04f80ab03220902069c0f300d247a4069411580d247a402782f281eb01142e58df50ed6431c30b80f32092013c0b682ff1dc103ce0528069008a34c42e68df5218e3d8c30b804f2076046c7d7830b01e617ec2838509227231c477689cd101e3f8415d8c9f0cde13da079c0a5008a185c81d830b1f5e013c07980f50e72103c5bc40f581e601147d78df50c2e0b7a079c0451ec63e747e180691f5e34c42e6903b218e142c0b6880f09ed029603491e9008a34c405285f501de03b62388576814b03cc0528069008a37d47b18617009e0be47d780ed0bf611c486982de81e702946a1806923d2011430b804f1f86142c077811d1dd903b603491e9008a34c42e68df5218e185c027903b0a1205b477089cd1f92046205ac5150acd02960228df51a621734710903b19ae02944e685cb16761daa052c06923d201142968faf1f3607540774069808a34c48638f630b96185c81d87610f4213c405a872916aa17d48f280690076161c00280a519e203bc1718520814b011430b8d310b9637d43b08f6309e240ec2e680a5013e02ac86380b516aa20e439485f500d241242c380f3000a00ec3d091e501da0b8c22f90070a4103ce20e8f73200e21ca076c069008a40ec30b85cb016a1ca466b80d3809e0c62034c0451ec6013c698876109e240ec2e585cd014a027c05580b50c2e1ca48638b550bea1e848f28fbf00d2161c183857b0aee001423e80d31e4e04ea069c5211e2a445205ad03b008a172c69885cd014a37d4863852d139a1dac05a82ff01a502d60228f630b0e34c42bd862d014a40ec3d086170b9a14b44e687e10ad2172c6fa876b013e02ac027811b023a3bb453782c50a0e09b4670833f027502ae05a80b90a59029602290c7009e388408f8237008a3d8c278839f0a5a431c0b6850b20fe0f74284847f1bea38843b08d310b6a013c05580ed062a400c17485650af6129c88a8cbd199e31340528ca881db013c0228f63218e37d469885b50ec213c40b685090a160e7c29683dd20fe02ac077843b052a15ec09d40ab8b0e00140b6839f211e3114431885b14aa219a034c02d05d1011608a80ab0a5613c4296903b0f6603b4148813d009e03cc07a83a9008a183c3d982ff1dc200ec316837702460c5c0fb8261199d0116055852d0a56045427887b301da0a4409e903b0f421d84307804f0a1217ec03483071dc2) (ReplayFast.packedGroup 6 0x2c1888efd11b202346ec86b10e261c344a8860b039e07dc1bc8555129e0434101905912b22fcc4a9410d822e3bf446c82e7021a316c0778121029f2564191812b860a03b2086cda501de18ac1cb817a811b254477e811711b2073c188885d05ce002c06a80d71272053c046810d093e104c0958d57026a04cc7118e0902ca07ba095ceb50ba219940958d55113d053e1db90e51db5043608b831110ba0b9c00580d712a23bf446c81cf0c460234086814f06a22f143d9816312b2097c1188c7684bf045c77e81e3213a061a046cefd11b2160431d820318c22564182808d064603b20a7c11710ba0354173800b01ae24e40868c430826127a086c11710ba0354173800b01ae24e477e8623021a07bc04c814f02da078c3d98c7712b208c68a0867b0cb6191426e41ef9fca3aec24c415f836620a204fc267013d000e0e782670c1614d40d9869f0e0e1c4435b86f70d360a9c154856b0ada07bc0af82310b7a094c00142458c9e2372120c0c30dfe444a11bc11705ce002a114cad31d0d045e18681170015072e68183c51a2105260e782cf1979045e11481cb04fa052408b8ecd1dfa222c0e782cf197a07842e886650622004401080eb07fd08a60e58efd11c5072e32181490396163477e8ecd0c5e17c408b822902860b3c12241cb9da2072c4b88e151da23b3411b90e5039606440a4862f0be611144ac83a7099a3a8c22c840d0a0e143c75341cb8482436470a8ecd046e4394114827d022e3b4477e825f007e45d40758021039637ac74782a105463a648fb8e5e84bf072c6e24241846e09042b08ece848308dc13e8ecf21b218bc2f98ecd1da2385477e9101061e0e6c6be922101d600840f0824106b20602120c1811f3214c211bc2371da23bf485542378292045c31785f11d9a3b4477e82370b1a06dc120824584ce073c09d8cbd148e3ad418783e520b616b4562424184ce190c5318501061e281211bcefd1d9a18bc2f88149046e050a11fccbf198d08ee1db83b9004a273a11bc1cf059e164c65e85d10ac505267668ed112fe3b34321897a822f052408b830d1d9a3b448f090d916c5052606a862f0be6045c7668ed124420524615864f1875052606a862f0be6045c76692210c8619146144117847e052408b887c829303540a4811784c2045a0a4c62f0be648847688e68822f18bc06a85f3093208ec096823f046e0c347668ed11dfa090452781cf197a291c75a8c610ba207843328305002200841ae830f022e05242d78ab71ab207d46014241847604b411f82371d9a3bf4122830d148e3ad463085d103c21994182801100420d7418781490b5e09042df8e890bbe0c8c5464241918e2b644d383231ac908ee11f82370c5e035418685f31d9a3bf412083110476291c75a8c6103c21994008802106ba0c3c0a485af093226844ec825f0b7e39b211dc241062208fc11b862f01aa17cc7668efd04de32f40e789932442191411d426f847e08dc31780d5061a17cc12f9221166e098611b830d059e002a12fc9af059e264a122ccbd039e21f2120c23f0c5e03542f98ed10932252211fc30d1da2120c11f825f0482091212fced11c2a2562122c23f1da209142638970848b091411f82371da2223c1678cea848b0c347688b03047e0c3476884830483436468d423f861a002c11f90d9090608dc1868ecd1dfa035c0a181cf059e32f45238eb518c217440f08665002200841ae85af061e052443388271a4d08fe11f8e15065108fe3218239046e11942418ecd1c2a3bf411f87cb0286073c1678cbd148e3184749423f8b1a050c82a897484730c34005423784523bf411f82370472035c3304239847208a477e87ec847f43641148efd095d08e631785f301aa3bf491084af045108de77e830d0e9a08a67688efd11cd088610786050e6a3bfc1449196841f438c737920d0442083c80c42219f8200b426281850fde2292107c6490c822624235882321b907ae79c88f0837f2bd48dd41bd931a1642019d1c90a5900b601982930059005672d89f10da6136c37a86cf06c600520bad14718b904564b080bd8ca22412016c033051647a4019862d005a47a401982e705c602f41838674805b00cc8f482e30c1e166c2c5833d06260b9c12d862d218200b40a186d3063900b68f4803305c6080c523858b0e5a00b2019c0bd008a47a430786910f8604541368033062a117c87e870f231e06a208ac30d037a00cc189825b037d00ce8f480bd022a0c3434881ab02820644189825b04c2046c01940bda3d205d431680bc834708e416040bd817a0c341078315031208a464c40bd817a0c34107864f034506f625591e88347222c47182d3121d04be66281eb19d102f60ba91e900760b8c05e830d062606f42c3825b062a3f540c481a3094e46d464c40bda3d20b8c136803b02ea183c18682370b16001411f80bd09e608841e98521025e2e9464c8ccf06260c540f3c1e7236908fe8f4826d05c608dc5828556846f0b8c412813c843b073c3168cbc841f2fc41868906834747a43078243034612447bd41bda3d20b8c2c3826d0c1e06f42ae82430579079e91c824d02110716328890882eb47a476882e70cb105860f38cac8213213444b8175114502f613691e3200e117a019c3bd0212166c27386132296128413e8ca719b6334c14b828d0782317466a8033090a)) (q (ReplayFast.packedGroup 6 0x7740448fa9044e024a04ccefd022e000c2508097011a011c173842503c631841828b95011202640c38327024e3ea40768c4502c9025e2bf8096819b029408b82e715e202340a1800309423bf408280cd1801042e00184a11dfa2c62082c4a1178a1c947b586d2819b045c0a18e5b014a0b9c046800309423bf48ed80cd001606cc0828b190da643942c38966820b163441440cd899a147c292800b032206cc2c5858d07aa25cc46f81cf1cc5029608b83490f65013e1ce80ef0016064405280cd009e235a066c4c91b863c6c498404f9256013c49f40a5801636048cf81b3133a013c495409783c602740d04047822e0b9c023800a81271cfc1e18190808f045c84e8046811b427408b4047822e0b9c18780cd008e16340e14047819a162c1878311012e011c2c680931dfa045c332834f05ce000c0a1873f09420b2c78b810b011a36847258e2f1bba0a948cf4093819a16342c5830f0622025c0238efd022e0b9c00181430e7e0b2c049808d811a467c052408d811a37f426386b1127e22747a089408127050c001811705ce0b2c0a781af1a4e16341828092819b0c3c1888097008e050c00184a1022e0b9c77e87cb019a04340b181051b42467c8f086db074e073c727823b1c5d058e2c3873f029f36847218d27049a1772086c047012e0c4418780cd0006128408b87cb05ce04342c3873f1969043604b830f0006128408b80470f960c44066814305ce06447a3914f07720f0c082c1af1a4e31aa066c0030942045c1738f090386161c1db87cb18d6144c68440c78c1e0cf204bc047235d024e0d781b31a9629c48b48ab0808f045c1738311012e19740238b33007a01b2023c1170622025c33b809305ce09ac08b819105ce197400184a11dfa1b541828799018e2e5402340c7822e000c2508efd22ea050c24b87ff018e1c041e183550da6077404fc0891e85025e182849f061e0e5c1bc8003022e3f9418882e7059603b439f8f350d621aac3868ef10ab2218c4b3916312b9024e18881170b1a0b9c783830f0bf617cc00184a11dfa3fb406a8feb071e162c36a8143059605cc00687c1012e027c04980a591be3834470409f822e000c2508efd22ea0b9c0e1865d03c2033406a82cb013e1cfc6ec8699014903360a180030942045c1ad8725215a1b4a052c003022e3bf4173865d03c212848ba8143014a476c369851f0a4a0f4472940a58596091c0f8409f822e0b9c0e181430006128472d86f90e7e143c72a40978b16050c77e88dd011b25a44b6813b1145013608c88f08007050c11b808d000601342c3858b12ea193c32189670a5e25e2026cefd022e000c308808d0b160c4417382cb012e027c02686db233e099c05280cd06fe06c40c140cd8622000c046804d0c223bf408b82e7013e0b2c8cf8267036643ba026c3110006023404b8117059618440d9906b0d2e07c4124825305ce3bf42c58587013e03bc1d88c5918d63c9c63180cd20be319462a804d18d9033608b82e70c22025c04f80ef03660b2c835869703e215e42ed8c6e812f045c30885870b160b9c04b809f88de3f5c90e86930ae605e204bc1170596249417385dd128a36fc0ca408d8006162c08b82cb1dfa160411b808d012e06cc46c826705021ac4386855906f20dfc24f8938812f000c2c3894e811b3bf408b82cb0006161c11b80d5011a0de446c809f129d023608b83110006161c33b858b05ce406c2c08047000608dc2c381b3129d011e65a8cad07820f146578f6d1965000e046858d022e011c04682e705963bf41de800b11b225444a7800312a9011e0468613008e48741e69020808f045c173831101de011c046858d0012070c39f8c58808f02342c683bd0622045c17382cb1dfa03540238fdb23c2467c2ee8d81000608da023c08d0b1a0ef4188811705ce0b2c77e8379019a47848cf85dd1b02000c29a8551119a1c1c2da80970d6e1bdc7ba8801064a011c4d540cd811a0f34633408d862202340668009022e03541738efd1fae4784693800b233a04ec2ee40cd811a3bf406681e103c600840128099013a04141da84ba819b02343098311019a04340b184b90072045c1738613029e17ec23780fb061e46f4634819082c7045c30982e7029e058c0ba410d821a058e1aa8116821b045c1738613029e05d425d84b90bf6184c77e811705ce053c25c846f01f611ec620874b020a3d6c8e2809901360c141878f3b1dd2070c4f185d70c1a2a4486284d11b6a08346d740fb8ac2401a066c08d0c260c4408b82e71dfa033480d80ef076a11bc78f40cd811a184c08b8efd019a002417380fb020a026c1da830523f903ee17380231f560ed47a38174819b0c44086808d1dfa045c16582e70c26033406e83050d9203ec03291fd1f26348420b893281f7002c0768f390d661a1c36b81390222257c0e788da819b184c08b82e71dfa3e2c1b280910136058c0668105097a11bc07d835502e905964368850819b11ec25e80cd0ee2198a0b1c65d007e24ba086c08d0c260c4408b82e7021a316c120868e821b0c4408b82e7021a08fc0c8414fa43a03ba086c1911d0e3e4c80d8c5a811b045c17382cb1dfa16044a8800b11b2182c0e7808d03ee053c08690e50451043677e8117059623644a8860b05ce002c0e7808d03ee053c2c0810d047d053e46c8203029d043608b82cb05ce) (ReplayFast.packedGroup 6 0x47a400580d5247a358c4bb813301da290418788ac826704344c180d523d248f46b189770a6e363c4ab80590322433448883090262261c2a987070dee11244be90a9183104861bc837d1a66249a08bc1ab219a244409081170d621aac35286bb02564334488830f23d2002c17a810d1306433448888ad07ce42dc10b8133062221aa08bc1ab23d2002c08b80ed0f723cd2090c1ab23d2002c09086af045904868668911061e4334488812b115a1a8c0868983130e06ac109824d111904368f4800b021a25dc08b80ed025204840d5815b247a47ec3558ef1029e05440ab91eb12c5056e09081ab23d2002c08b80ed04d2056c35787b90501056e0868977130e0484094886b022e03b429e86fb0c86262c327896f029e01141e585ab12c6255c1ee850282af04a4435811701da0444090810d12ee14f44c390cd12221e7c321864f131625bc2d585c507ba441c4ab4121a0e625bc0a788ad021a25dc8948379025221ac8f48987219a24440ab841f072e064449b84410816190c370898b0db237d409083cb078e25f41d3895682af41cc4b7810d12ee44a41bc812910d647a4005811701da09a44c38947247a055c4b180451831055e088911b0dda07ca0a8c129021a25dc8f488210f161ef20a7d0cd16c104a686683111221045e86683051221043686a898b1bea47a4005810d11ca099c4be81430f72416a086d0d51316433448891e9001600ec6ca830512fa03b4134905b111903f6854897c80b70114262910315161ebc7f7808d0e9501660e68fec80af19244648601179101561068ccc80a7014c3268055021a014c4198641108e00b43ef80570366222a02bc10d00a6016c02a8833035a1904423802d0fbe00ec02b805902a1015608b812900a603f4320805b244a04340a7881f0fbe211c18886050f5a131402a8185102103f6094810d00b6015c02c81ab01fa00b43ef8151860a2c1c3f84129821a00ec094414f80a603f4022810d0c9620b2094c05311160b5c3f5411780b61cd435e810d060a1fc438b830d11910436324805280b7014c32487fa80a7014c02d876c821700b487b405b8ca21e5a02ac05700b60154340407b881e01ea082c2ab1de50406022908281fb1e8c321879680a7014c07e804709da1de402384c509ce0c3408083110e9d040608086830dda002c06b848908ca1dfa080c05700aa3ef400540fd86221ec4082883b10860c3c3e980fd102a042c02b805500b23ef434286a50e32168410a40fd86221ec418787d3020a20ec080883500ae016c02a8059061a0c143f187f3216e1b0435286e30e3203f410b8c250b450406082883b02023ee439186a70f8a015402c8bca820b041418887b1061e1f4c02b805500b20c143f987170d821b0c35286e30d0e1b447de8835102a03f481b912882170c343f141058fc600b442486431085014e02987870f3a0414016810a820b011c02b8781020a19c43bc84e30efe3cac37e86c50e2e0c143b341058016016c02b8fb10dfa1b1402384c51f8e035c38b876706161d3a029c0530209042e32287a2820b1e1c32788470c8a20b2029c05700aa00b43c380530fc60c143f987170d821b0c35286e30d0e0c443d88fbd0272205406a8fe101fa040618787d281fb0de402d805500b21b4441a8d45072e202a029c053005a19c2029c60f01fa04140298fb710461f9a029c0fd06220404082860f00a6015c02a805905ea1c5c36086c30d4a1a1c3688fbd0f1a1de43b1858702522bb2082d0850ece1c5c35f86af1e521d52080c101060a1ea2080c71704d21afc35787a5205a3ca401d87a681fb0c3c3ac40f386264762075c15102ae385a033d1ef0c9644140d6854f041200b431180f3001606d435c873501d619240168623038612c426784d9234e019a075c03b0c4e179c2f1903081a3131402387b8801b00342c140cd83d6002a060c02d215d0296016881c813306b45914021804a152c0fd8020801f003c075409785022322010c5ad0cf216c200dc2810015003e0808621001e006c1e687b480370f5c007c023001e006c0108621012e32944974097801e11ec08082790046188404b80c101a23ddc8964097801e008c00d80210c42024c0ad892e81270b8c8f4408d904616345ce404f90461ebc3a58fee808f0c44046858b022e3bf400180930b0e011c0a182e7009d0236049808d008e050c00184a1022e3bf404c858d0f96116405281910886237404b8968814b3bf408b80030286011c04680930132163425087cb014a193c4928459088625ec04bc4a1039e0e9c73080971d45029677e80990b1a2384023809300063bf4327892516522c9c21f904c8133045c173800b1dfa000c0a18047011a024c06680991dfa045c17380030286011c046809318720292066cefd022e0b9c0018143008e02340498a73014b002c4b489670133128468287110d6a151c19a40938622024c08b82e7013215845ef4099822e0b9c04980990b1a1c2c24f4099822e0b9c0b8808d008e064404c855701fa432204cc11703220b9c578808d0006128428780470132072c6b94099811a011c22c4093822e0b9c578808d008e050c00184a1014a024c287849f203632dc04c85870b1a06441db90c88133057c0054093822e0d54052811705ce2bc404680470006128477e810b019a05ac04b862b0132161c2c584591ba6)))) (q (q (ReplayFast.packedGroup 6 0x145c7f040f3a096006e016801b0c09033639a8eff0c960332075c10b0285037e085872e81b30e3441e40d3807a033e016901e817f002c4e2921081473c247d58480813f027c182900b0662431a04fc20f0a76027c01d80930e6a3bfc0678f350356158c1bc80bf062e028c37580d30c922ae455a40d3835e3cba067c0bf06222d1205fc0a3013e09f404987351dfe00ec067843d035602fa067c0a30b12027c06780d3176a132c0d78aa1061e285a069c0930e6a027c05180cf0d7a034c40980df01d609a43248a4d035e2ad41878b850c8e301c02285cb1c42063406c84fe81d72d7c50d81af151a0c3c3288b4081bf188c06980a317e9034e29d80cf0356158c1cc83790b12176404f80930e6a1bac01d848b01a503664e680710dca4742069c53b090e3bac23187ab1695033e051809f04fa00ec04987351dfe02fe79a82890c9226ea051c09f0a76081404987351dfe06ac01d8f3501d9027e8cb85890055024e86e8649007619040498601041e189a049c6491a2a2622033ca21143a019c4f9406ba12e48fa029c05308c10196029842280ab1aa4007402b8322024c067829900ca00ec0ab81e90a42033c186827d18be0c1c18a8313140e31340158f59193204d40518fa100d6042404f8c4d0a423ba469d8055199d01ae09a851b01d601aa051c03b0a420c541898307005a050442688550496333c8a28d3b046a0afa035c06b017e028c0bb40bf81be03641bd80bf1c25033e067859704da185406780650076055c0f48ca90a420c4c7ea8315061a164c12d80d3199e326411181e7029e1f0c0d485751d5e00dc626821110de332c1c540cf80ca00ec0ab81e90a420c4c1838fd5062a0c3489485630a76247429f80ad1e6248148dd906d1e761162032c0f302d2187c0ad830d019e489429d82b704da2b84171831304b6280c18a80fb0206019417b851919b503ee07d84b50ad244c44de8a8b1396389207dc18902ce12d417b40cf84da2b8406780fb0ac20a6a07dc03f092615844e940f382d2187c0ad815704da0c3401680f302be3f5401f80c323c6124c2fe86331ff503ce0af80410c3e09b41b580fb160a03cc3368163004d05a62c985950ac2156c30a831508be12b41314165939604240338c3482b700b40ad82e32019058e020801d2051056e136830d005a056c30f8a6d058607645a8816306d60a6c18a803f167e3abc013853b058d058e0ec861f04da340407d8dc101e5056e136815b058618542ca415b8b2a02b41368615058a44f4785831500220a6c13184951d5d055e0ad826d02ae0dc20afc2e30b2d056e049826d061a00b40ad815f076e0ed404e809b060e098c1a08e8c82bf08bc1368edd0ae615fc8768ae714da05bc25b810682b700ec186831304b6333c9128a0282af18542be85948273035c5a382868217001c005830d021604e20a8c479075a2f42003c2dd000d053e2768169092d04e659e800b000f04e4259803b029e0b2c003858704063b4426287b3059e0c94467826902a21a443e188d711b20c441a588510b3e27720a8c03b22a5001e167803b11be12cc0a78151000a053c3d981b305963b4426282cf0076238c00388d709da0912003c03b064a233c134837f000e0c4442841518596053c76882cf007613c48a9414f859e00ec47382cf007645c209cc2cf0db904de3168520826742345ac8206817b02f44b2802d008e13b4099825d15f104ce0238965017a25742c3882312be220446d8203036e087205ec9610ca202f434481331276259401681430a4604a41bf85590e221ad4005896511423ca441188da82671a244b2802d017a050c291812917062b7c54a837f219e04cc38886b50616151c5a18b150076064a099c18b138104862768046817b258405e804709da0482098cf0509c6011c17441298252258200dc64b0e6a3bfc00d412b80760b44597406980d20f2205dc67d017610f42fc85f1244e42cc31c41298252192401241298ca2246c482804709e20486327895a822f0db41ba858480f700e403d411189ea1fe2086d20b0b21006e0058b0f0035025e5f4809681fb3fcc14440d18c96485205dc84108790226307802480ff00b43d987b880fb00b41744065891e13da012d099021a47a408b8065025202ec1ef814f115a2084012923d01de01f43de8089011601fc05883f5002236cc6cf8201041636aa012c12900ca053c410810d01760f7c4b1893710d6260c866891101a2261c01285e90a7225f42c481910882101c36f8ef11d7e04440954025930e053c456810d00ca02ec1ef8963025221ac49b8983219a244401283791a8a1b7c3218703131640e43e880fd07cd00960688987025201940a78821021a02ec1ef8963126e433448891e9001604dc4ab8c1908d200943b781910882101c370842910462392012d1e9017601940868129004a053c41088ad07be045c0058d991aa606bc44640d1a3d204340328129017600940a7882107be24dc08b898312ee04c429b84091aa63664090402587ee0094011801308e61d12032d0cd12220c4486689110256019405dc04521ad01968f48133029e22b40688af5001621ac0868983219a24444b18111216e1b0c34381390176019460440d190d604344c190cd122247a4005894721ae01144b18111216e1afc35786ed1e72034477a413390d64334488810d1306) (q (ReplayFast.packedGroup 6 0x193c4b0409f8c82259204cc4371ed1025e51b923c812b0e7c32f4093805a02541a3893f066e024c0d980970132333c12889448133087c65440978716070c12d8e3a812b00ec2134093805a2692002c0eb0126153c04a8005012e0dfc01688c7013226644a18194813300b446381a71115025e1bf802d118e193c4f381a714b5025602d80250126211401688c7008e03ac26284e91e7a1dcc04a809713ce459c4ef4097a2de1acc378848908ca254a04acb31142a2cac0d980fc81271f2449e408d8d961d1c00b40898b3a1144406406b8112016e00d90dc80af48ec0f2404f8ac2129c09f404d8286110c085812f1cf500c60e684f4805f009400dc30f00ae345401680310132013c188801b00ae02c40ce8093009a00bc02d404d9ac6214c046402f80d6013c02b80b1033a024c0188311005e0ef47bc8453089604a45e1807f009901ae04c804f00ae02c40ce80930062006c188802d005e025405f865500d60ef40948b3d009b00b4311864b1ad22fd4026907c80d7026402780b1003600c40178095017e1954016804f00ae02c40ce8093062201aa04ac04f00ae0c44045872d086a0252049cec51f0a0d3474d405b805a01aa02bc02d0062026402783110036016c04680b10126027c420820f167a181439a8eff23121924464888b17d240b402b4093813214ec0168031009e0c4400d805b011a188c04980bb0b29023610281a5072e06fa02dc01b0132013c188802d1f56016c7b28d6280b702c404c802f0062208c2ae80a28037208c0178fb70132006c6fa878e80af2ad452e89a8803737d4301802d167a00bc31e831b009e02648d2801b0062015c1b485c5005a37d40d5907d005a1924445809717d21ad4356873b0c0a3a5406f84d480af026400d853d1bea013c0178011062200b4311859502f2016200dc04f013237d48d2862300ae006c1cb8803007a00e42ca849f07b238d200dc0990a7a00bc01880a3013214f40278311005a00bc4f080571bea07940d5854900622d4c8d285c508f6009c01c801b0c460bbc3dc8cbd151e39d46b680dc8037188c01684c50f72006a02bc0990a7a00bc0168fad0bf9013e0178099006200b421e80b11046013c29e85ab06e62a1c76c87531d6d013e02780570796083c04c80b1104610f40d586250199015e02780b1104600bc02b863d023a179202bc0b11046026421e81ab0062016c6f8831100ad016e02d8099009e02c4411819d087a06ac0168ef7098a2cf4066405b813214ec0588823087a00bc01880a280af00b43f48056809f00c404680b1013210f462b802d1e123adc0d5805b009e03d41de81290b120344233864b127902360588099087a00b40d5802f00b603cc0168fab03821314107846f1db2034c58e849a80b7026421e80b1035600ec02d808d0c0d028e0168fab014503d6544805a81a310f40d5862320fa442c8d0880701a1028e1b480a3223902c67db802f862200ba02bc20f0c9223245f4805701ea04ac16881391651015e464820f00ae27144dd402f813200bc21e81ab0c3217cc01680b10ac2127406a8625044102c604c802f0c32188c01687b9087a06ac016820f146e015a057c0dd027d00be04c80af0c2e17c43118311016200bc311856309a6473c2ca40b18c3602bc04c8d8b0622185c2f88623005a02c407d85630b2a473c17785ec81f7185c04c8391221903d646482d1137102c6196832f1b5902be01680990c2e03d43c7861b01f600c41828c5722d6371c7848eb70c6e188c05782ef06ba02e40588561083902be01680990c2e03d43c7861901f600c41828c5722d6371c7848eb70c6e01fc2e491a50be6188c1ab80af1552040c71a84f481f7026430b80f5006200b43c78f09060a315c75b916b0c6e01fc7d583110c3217cc31180fb06ae040c27a84f91ea22e5a081cd7d151e33aa07dc0f501320c1430b878f18ae45ac78b802d0c6e186c3118ac681eb186c016904b005a00c430c86170c36083c2ff86270e66188c325864920fa442c8d080d1182235ec60d40998622292408190e7005a431c19581ad0132042410780f521d21bcc07d4109875e139425d8f8909ca2f6204cc099218d040e8548a4881f719244f588c909162fea07ac02d041e2bf434581ab019b00b430287350c923bfc04b40bf805a2a1c1fc409986560262018c823035a00c40228b22812f025c4644093841e00b431286050e6a35a4375862318222fd44db907c80d74684325864920fa35a416880f51249016e01687e9017d013e016904a80630c4401880fb008a188c02784f509f611dc84b88230c3200b42ae819b0985013e01680fb01de0114311804f00b62cf46dc82ef0126335c066405b81f6011402d404f808a188c027910280b700b4325907d103624f2018c43d062203ec022862302060e4427d806b0ab600c42f9810900b60d3431e4109887a027e311809f0219016e07d843d0c4600b418880ef02060e4402284fb00d600c42f9805b02220d24084802d146d016e1a5863c8063188c21e81030ab6016c01841118c46074a02dc617021900c621e831101f601143118103072213ec01680ef00b617f431e834d0602143420880308207158c2f885410a76040c31e41098c3a0442081c32b06920d2c8fb818081f7011431180fb087a0614188921f060a2ce40ea40fb9eae0c3c01685610622) (ReplayFast.packedGroup 6 0xb428d80310a4e18f42ab915b044a10c418b80ef00420c3c18480eb04322d4c01a8e210b0e0a443748f710a7a115413f8027055631140ac8c4d193228c462f4035805a03ac27680ef1a52161c1748cbd14fe02ba010c4ed005a00640188527044a0c5c077804509e2139c3078369032200d43168021230e0c3c01b830916a63114770803b13ae338a010c031003213b42938225062e183c0228309061e02240104035805a0e7416390070612022439c827a80431ce45a980208063139c2788031174e161c00c84f109ce00c45d385cb005a0cfc1d940318032089400c804509ce183c276836909e20644018803501d604da01ac39d00820b1c03c4031803213c40c880eb0ac204da013c4e70c1e34b4710856880330064055801903463ff2010c02d09da03bc1048c450c5a009c62f800b10aa0b344284019808a183c2368019044e1e8401087f50aae456c2768031100a10c4099852d1f6e0252018c46d0032183c11380210c7a1a84590823d0a5a00c422e402188da00845d840338c1e3bcc2b8857b0ad244ca010c019008a00d40758019044e011400d860f004205fc31e8557060600e43168446804313b40458019044e0114307863d15fe0c5c316802d01de03ac00d8a7f00420a442c38032804331fc0108631030100e62d38100806f13b40498900806b115462885568067219c431885b16e22162013c00b09da13c46c081b10bb90066236860f062e009c038830f006200cc00c852c806300b439c82e909560602013c46d004e13c427687a1005e00c41ce8ff90b0e090c3168180806306440758137174e18b42bf8180805f13c405981bb08b9009e2368bb0802f24fc82d8940802b1b4c00a892d129e2dc44a94013847e396c4f882fb07820582006ced1008e01f2000c00d09de011c000802d131a2072000c00d09de011c00080170182004a00bc00d09de011c41f85f300024142009c00d09de011c40e400da1d24052000c0270062000400b802f00261cdc8d5800d08a611442258737103a0ce43d940278002114401780a4802f00bc000838f1fb2163400b802718a60bca018c02f0062163418a82f3002d00c618a8013005e00ec185800b028603b439f84a5016900be000845105b200bc618402787b201b200bc58900020e3c7bc83d9092e21a40364013862600041ec838f229200047f58fed061e0c5c0b98fcf092e17dc1198037007a089c0fc89b508a2388440e400180260c3c00980011ef20e3c8d88b8b09de164400b822500d1005e18980128003004c1898017002646c4039838f082a452403a8f7915ea032405f84ef09d600042a18dc913020552000c0c909de3b9c1fc809b086a02ec013849d1f760002013c4910f9a29b42ba8b4a802f004c8d8807100e60e3c8a4841500ea3de47f0847124460e141f18d07004e2cfc184830f05e6028c07f4013802607347f540138026012c01a838f1ef200c42c48e3523e60fe404e808b013602ec0299025007201dc18a8059093a03dc00b834905e501661fc808b0072351a029cfd9071e21041e480e5237500c6025803121d247a402940138096004c06c91e91e11004e11591b1028a11cc0098023003e012c0188035071e105477383750b22187c08b81db00b20ab42fe40598c3e0e3c58b8b930e6e05e41ae806f04b1014e39b86691861012e16c858d006243a47bc858b027a155c0e1825b0a1e1cfc2528e44806300d41c78f79006220fc27786150bf6162c1ed833d015100c60258035071e014c2bc83db1ef243a40184053904602a2025c04b006a46c47bc803700a600b430d82f30e6e01a42c48869019d014e05485d50b1240740738736809700d41c7849f093a17cc2fb85fb162100d602c803500a6012c8b590530b21012e01a805300960c448d88f79071e452420a83e9006e02642d280bf014e17f430d8b6717564072029c38f082a0fa47bc91ab107e17dc05380990b59012e01a838f082a0fa48d891490096127401b8b6700a616bc2d680e301860bcc056405387d20e3c8a4849d006e2d9c2d2810d071e014c71c814b0cb9014e07188190b21012e01a838f082a0fa47bc85f70b5a03348d8838f22923de402580390002065c07b829305e5012e2fb884102f900d61c78f79006a12748d5805300960c2c3a38c8701ed014e1c7849d0be646ac24f84150b52169c8d8830d060a086c3a3884102ba1642025c38f093a11d48d58415229246c41f480bf1ef2012c000805300ca00e41e44065860e1cda029c1ff141a0232025c5f3002207f40cf807701ee021c17980bb005a0b2201ac38f082a16a42d3914923620fa405f801b1ef2120c1fd83bd006e05140688f07107e40f45b385fd017a292c30d814b00ee3c4c7f180a10176049402580d3167e038c0c7819903fa2064186912b02ca054c8ed8067193632741af803500a60e0c08986cd1bfe37ec0328df6806b00d464940d384360432068d1b1006e0e3c20a85a90b4e45241f480bf1ef217cc23a84911006036c0cf80f7029600dc03b8f13019202ec01682e10591033604c80a6817f17ec4e48037093902f61c78f79079e2aca051c47101463f1205dc5ef020e11d424e40b18c4212fc2fe405b80b6438a051c16d0a11006e00d8114813f0dfc0c8405580aa4082035c06b1f6d006e05180250036027a051c9610146190c05e40a392b6))) (q (q (ReplayFast.packedGroup 6 0x33a4671804519c9000e01c8414800300940008131000e184c2718003000211bc0168ef9001e03a400e801f20c200240c4825b1e8a10940a1917b23b5007e00e80070b25007681084e30002184c007921d08de038c07480511f1212f2007c02d09c6000c6c7881c800f410c00385870b1a184c271846f01d2038c90e8fe70bfa09c4777801f1c1d001e2718003122600060129021004a138c000858d0b0e39cc237839b071a156c5a4801d1c1e02c470a4001800200ac27082630049000601284e30006000400387f7001e0f2c3238836801f000c0214007804a001c00084e300062e62003c04f004a408400784e3000600240038b6b0616051c2158592800f009427190210f86013c01f846f0c420152000c04f004a4084007837909c6000c06a8621001200ec23780010a6617ac29b80270386014c3e184df0796015c01088c705061ac4386800680af188401383790076020c04780911cee0d040588057079a46dc54f90931bde1f3a029c0252042138c0278003001e014c4cb40558bfa02c41b289c880a700042f5804f01aa00ec01284e3001218842378533004e0a0c358870d0a6e40841bc8f05000e0084058806100c62a7c2d9400781961562000c001004a138c0018007132d0086070803f00121cf42a483872009001e0278025204203540108379000d0086810837909c6000c004803b1116424c4fa4001804a4084271862100021f6c1d040018012009427181c3009e015407090210c420f2c26f803f06f2000c06a803b08de0004185859304b6014c0478f810042015e3e387d90fae1e6c3f24021800e008415a4053871227240e8404fa086009200dc063003500860da90310041012e025830d0622025c0058782809704840124049872a432a009c039002500de2e380371e6501161df8190808313f4093401b8a1a006a01cc3eb003500de1f6801a806b042c8e9400f807e003a019c10b0a39000e2508002806311bc434402f82160f92003c00723a900a6085905a802f070c0758016804b016c012402784ea17f200cd1f5003500567f0801a8027141c00d40119fa60f2456e8d7d0c5a2472006c4e9008d002e006801309e213b400c802d01d6004400a8bad00160ba400bc73f1951002e0058011001a13c42768015073a14b440692290b250056307863d00161794022800d09da183c00984e70b0e015c008802d00320ba412d804e802300340758557001613c40c884e70021004e00684f109ce183c31e85570656456c2768019008a004c316811b04b606042bd81de80270034278803b00160644273855700233d5409b400b801a139c2768019008a183c016863d0aae005400580ef190a04b47698013231a004414e803b002e444c2fe9003187a03c415582b9005231346678ccd197a129c02440178aae15c400684f1001613b40168c850aae10c402284e71da6004c00880171bc200ec307863d00324634077812d002a0a442cc854b0b4a1f740a5841b08ba02843168c4d1952333c0dc8ccc802f17e4570853d0521004e005800d09da00b418580ee80230114005800d09ce13b40168c851da613c42ab84310c1e18f400c918d002217e400991e31d8e161c7b88290802700b407784310c7a004c0628b2d0622052c1f0841b08b9004e01680ef024630f4596831108362f6a008d1130bfa03c4008827a8017002c00983110032093a005c013001a183c31e831b0a4e00b40058027002e00ec66b80ed005e0534087869d035e050a00bc60f001a004c188802f002d009e00684ed0c1e155c2188013062218f48ad852709e2064400c802700ba095c83f8739061601f4019803700620dfc0e28dbe8067161c148871f225100c6016800d00161314022801b006e0214377870d20ce4022013c14d211e017c4e64021836a0a2200bc30b16f1004e006855709da0064016862d0025005621880b9178643ca009c0eb13f2333c62f85dd01020934693400d801a004c7688015002e30543a040178f663b441588013002a1df401080470032096c0a186d305fa00d200acf850e5a0acc54f84ba80273b44023802d05d200c4768802d008e0ba43078013002a012c0e340158026050c00c804704b63b4401682e91c42008416580450036183c2c6858b018e17ec1328277055a047c15582751ffe125c3a9873f001603b42528c89002e046433f40138072050c00c804704b63b4401682e91c420084022801b0c1e188c28d8027002606442c6858b08a2115c22780330082484c2e48b6902020052020c191089e115c7108d770da60bf201cced1005a011c174803900633e1439680310566054425d80f90a5100e6768802d008e0ba430780390082162c025c5cb0af204148f24041807200640238ed1005a0ba4165860f174e3af419e858d06de09d424b81bd0e7e002c4ba80ed0756426a01cc1430032011c12d8ed1005a0ba471080210c1e009c00981910b1a162c22b844f006600d46bb8b690b92484a01ac25b0da62552019c24303ae34d2009ced1005a011c17483bd00260ac415680330b2644a475640318e5a3b4430785cf0a5100862948019008e00b40e1825b0b1a06442b08f090b0e3e4c2528e028033155c00c80210a550066010803108620064016839f016e456c5d88f5d0b0e1ba2018c0210a51009e54883db0321008600c804509ce183c27683690412) (ReplayFast.packedGroup 5 0x3bc2ee8c5e8007193c012800b062221840128007021608e4005800100d623c4134893d008e131406b91550d661bc42448465000600342c5800900522542001c0250002002c49e823901ae011c2628007021601ac47891550d661bc4244846323820de43078119000a000c0f685872252208c29e8013074a2c940a48be680130094005800d0b1a303a001c0250016000449e860f0472011c262811923820de404f81ed17ca000c01c80370035001e01280050016000403588f104720c4449e860f008e13144ca80d701d604648e091550d661bc4244846514a6003400c81ed1489001618780250016000403588f104720c4449e8005000e161c00489a315822afc4fd8abd01ae00bc4118a8280130094188800b00d623c411c8005000e161c3078b9b001230b46138a5b0276208c5984009804a002c000806b11e208e4188893d061a07d400489e91116035c08581af1b5247fc7194009804a07d4134800b006629644ca85b70a72035c6de85bb063601fa003c23918462aec610803314ad0016012823904d200040058005006a27ec0fa81b514822dcc63d85db13d1000601280470c5a00940238001000e0c441878793072e13bc0048592800f0c3c003800980120092003c0250002011c00384ef024201242c94007804a011c000848f09de03ac31480090b26156c1c6839b0bfa001c4e4805f00c6111c0074007804a000402384ef0012164c1cb8629091e0484212804d004a011c27780eb000218a42478009084a32f42c9855b0bfa0c1424a83111e2e0d648d98a7f01ba050a000c0250022005400480470c5a0c44277800101d6005c0038ed707720edc04d80232322111a00bc0250242011c2778311212a0094023862d0022002400b801d0062127200ec025008e13bc0088009003d005e012804709de0c3c00480170022007400fd15d0b250076012804709de18b41888121140e453c182835d1e22144200bc025008e13bc0758011002a0024314862d062204840008fb7174e208c2c9800718be080c00b830f212a278c65e849d1ac60f2402081430bee16ac03d825501b900460128009008e18b418884ef061a0484000901b0cba0edc00880eb0486001c187801d1c72060200ec1c90049004601283110242011c000801109de0024186901b076e18b40759095000d0046012804709de0004004830d0622406c1db862d024203ac0038011061e0c148a78f0e80230094023862d09de0c34075800100120c4480d83b7000e00940238491001218a4277830d0242164c22c8011061e00f480f401b973e116200bc0250b1a1162007c05f0035002618680470c5a161c1878016800f)) (q (ReplayFast.packedGroup 1 0x60008750800b00044874003a1ee000601280470c5a0014186800100060c4402583a2800b0c44186800101de03ac62f400380060004188830d01d6) (ReplayFast.packedGroup 0 0x6001c000896d0ca60012003c00b0049))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25716 : (runProg 6 (evenMask 217) (s25716,get4 s25716 0) p25716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h111 h116 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s25716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4504 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,(R (R Z5070 u84 84) u120 120),Z1072,Z1072⟩,⟨Z1931,(R Z5783 u120 120),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7308,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5210,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,(R (R Z6759 u4 4) u68 68),Z2131,Z2131⟩,⟨Z3451,Z7714,Z3451,Z3451⟩⟩,⟨⟨Z535,(R (R Z4828 u12 12) u76 76),Z535,Z535⟩,⟨Z1485,Z5401,Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6859 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z800,(R (R (R Z4898 u12 12) u76 76) u120 120),Z800,Z800⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨Z2651,Z7058,Z2651,Z2651⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4640 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5113 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5839,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7394,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R (R Z4776 u12 12) u76 76),Z334,Z334⟩,⟨Z1347,Z5248,Z1347,Z1347⟩,⟨Z2189,(R (R Z6789 u4 4) u68 68),Z2189,Z2189⟩,⟨Z3527,Z7793,Z3527,Z3527⟩⟩,⟨⟨Z644,(R (R Z4844 u12 12) u76 76),Z644,Z644⟩,⟨Z1560,Z5452,Z1560,Z1560⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,Z3806⟩,⟨⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,Z5637,Z1761,Z1761⟩,⟨(R (R Z2743 u54 54) u61 61),Z7091,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4722 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z5137 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R (R Z6713 u4 4) u68 68),Z2042,Z2042⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7516,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4792 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5295 u120 120),Z1389,Z1389⟩,⟨(R Z2240 u111 111),(R (R Z6811 u4 4) u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3594⟩,⟨⟨Z683,(R (R Z4863 u12 12) u76 76),Z683,Z683⟩,⟨Z1603,Z5511,Z1603,Z1603⟩,⟨(R u121 Z2542 121),Z6934,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨(R Z911 u84 84),Z4983,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,(R Z5684 u120 120),Z1820,Z1820⟩,⟨Z2862,Z7147,Z2862,Z2862⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4744 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5180 u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z6739 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3372,Z7623,Z3372,Z3372⟩⟩,⟨⟨Z473,(R (R Z4808 u12 12) u76 76),Z473,Z473⟩,⟨Z1421,Z5345,Z1421,Z1421⟩,⟨Z2270,(R (R Z6839 u4 4) u68 68),Z2270,Z2270⟩,Z3674⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5550,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z6983,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5026 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5706 u120 120),Z1893,Z1893⟩,⟨(R (R Z2901 u52 52) u54 54),Z7253,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4544 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5075 u84 84),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z5788,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7328,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5221,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6765 u4 4) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3458,Z7740,Z3458,Z3458⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4832 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5416 u120 120),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6865 u4 4) u68 68),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3776⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4902 u12 12) u76 76) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1743,Z5616,Z1743,Z1743⟩,⟨(R u116 Z2695 116),Z7064,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z5119 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5844 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3105 116),Z7489,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4780 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1365,(R Z5255 u120 120),Z1365,Z1365⟩,⟨Z2204,(R (R Z6796 u4 4) u68 68),Z2204,Z2204⟩,⟨Z3547,(R Z7837 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z650,(R (R Z4848 u12 12) u76 76),Z650,Z650⟩,⟨Z1585,(R Z5470 u120 120),Z1585,Z1585⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6897,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3830⟩,⟨⟨Z859,(R Z4934 u120 120),Z859,Z859⟩,⟨Z1787,(R Z5650 u120 120),Z1787,Z1787⟩,⟨Z2764,Z7108,Z2764,Z2764⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4731,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1189,(R Z5148 u84 84),Z1189,Z1189⟩,⟨Z2054,(R (R Z6719 u4 4) u68 68),Z2054,Z2054⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7530,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5307 u120 120),Z1393,Z1393⟩,⟨Z2244,(R (R Z6817 u4 4) u68 68),Z2244,Z2244⟩,Z3620⟩,⟨⟨(R u94 Z692 94),(R (R Z4867 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1633 94),Z5521,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2550 121),Z6941,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3931⟩,⟨⟨Z915,Z4991,Z915,Z915⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5690 u120 120),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2866,(R Z7167 u111 111),Z2866,Z2866⟩,Z4214⟩⟩,⟨⟨⟨Z268,(R (R (R Z4748 u12 12) u76 76) u120 120),Z268,Z268⟩,⟨(R u57 Z1242 57),(R (R Z5190 u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R (R Z6743 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7634,Z3380,Z3380⟩⟩,⟨⟨Z486,(R (R Z4813 u12 12) u76 76),Z486,Z486⟩,⟨(R (R Z1441 u76 76) u84 84),Z5354,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2276,(R (R Z6843 u4 4) u68 68),Z2276,Z2276⟩,Z3707⟩,⟨⟨(R u71 Z739 71),(R (R Z4884 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5585 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6995,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z972,(R Z5039 u120 120),Z972,Z972⟩,⟨Z1903,(R Z5735 u120 120),Z1903,Z1903⟩,⟨(R u57 Z2945 57),(R Z7262 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4579 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5087 u84 84),Z1088,Z1088⟩,⟨Z1957,(R Z5799 u120 120),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7346,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4768 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2166,(R (R Z6772 u4 4) u68 68),Z2166,Z2166⟩,⟨Z3491,Z7754,Z3491,Z3491⟩⟩,⟨⟨Z609,(R (R Z4836 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5428 u120 120),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2404,(R (R (R Z6875 u4 4) u68 68) u111 111),Z2404,Z2404⟩,Z3783⟩,⟨⟨(R u1 Z814 1),(R Z4908 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5624,Z1750,Z1750⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7072,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z5125 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z5850 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3211,Z7501,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4784 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨Z2223,(R (R Z6800 u4 4) u68 68),Z2223,Z2223⟩,Z3568⟩,⟨⟨Z654,(R (R Z4853 u12 12) u76 76),Z654,Z654⟩,⟨Z1592,Z5490,Z1592,Z1592⟩,⟨(R (R Z2506 u110 110) u128 128),Z6920,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3854⟩,⟨⟨Z877,Z4946,Z877,Z877⟩,⟨Z1805,Z5661,Z1805,Z1805⟩,⟨(R (R Z2770 u118 118) u125 125),Z7118,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4736 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1200,(R Z5157 u84 84),Z1200,Z1200⟩,⟨Z2067,(R (R Z6724 u4 4) u68 68),Z2067,Z2067⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7551,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4800 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z5320,Z1398,Z1398⟩,⟨Z2250,(R (R Z6830 u4 4) u68 68),Z2250,Z2250⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z4871 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5526,Z1638,Z1638⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6950,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z938,(R Z4999 u120 120),Z938,Z938⟩,⟨(R u116 Z1850 116),Z5698,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2873 u120 120),Z7178,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4752 u12 12) u76 76) u84 84),Z289,Z289⟩,⟨(R u121 Z1270 121),Z5194,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),(R (R Z6748 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7668,Z3390,Z3390⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4819 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5370 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,(R (R Z6848 u4 4) u68 68),Z2285,Z2285⟩,Z3713⟩,⟨⟨Z758,(R (R Z4888 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5591,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z7005,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R (R Z996 u4 4) u52 52),Z5056,(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1919,(R Z5751 u120 120),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4411 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1107 94),(R Z5102 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5815 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3056 121),Z7366,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4772 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1331 94),Z5243,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6783 u4 4) u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3512,Z7778,Z3512,Z3512⟩⟩,⟨⟨Z629,(R (R Z4840 u12 12) u76 76),Z629,Z629⟩,⟨(R u94 Z1547 94),(R Z5440 u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2426,Z6888,Z2426,Z2426⟩,Z3789⟩,⟨⟨(R u65 Z843 65),(R Z4917 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5632,Z1757,Z1757⟩,⟨Z2719,Z7078,Z2719,Z2719⟩,(R (R (R Z4040 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4712 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R Z5129 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z5861 u120 120),Z2030,Z2030⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7508,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4788 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R Z5282 u120 120),Z1378,Z1378⟩,⟨(R Z2236 u111 111),(R (R Z6806 u4 4) u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3574⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4859 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,(R Z5500 u120 120),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z6927,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3862⟩,⟨⟨Z887,(R Z4963 u120 120),Z887,Z887⟩,⟨Z1816,Z5675,Z1816,Z1816⟩,⟨Z2827,Z7133,Z2827,Z2827⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4740 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5173 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),(R (R Z6734 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3321,Z7593,Z3321,Z3321⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4804 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1405,Z5336,Z1405,Z1405⟩,⟨Z2259,(R (R Z6834 u4 4) u68 68),Z2259,Z2259⟩,Z3654⟩,⟨⟨(R u7 Z716 7),(R (R Z4875 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1646 94),Z5530,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6972,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z958,Z5017,Z958,Z958⟩,⟨(R u116 Z1861 116),(R Z5702 u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u64 Z2886 64),Z7203,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4264⟩⟩,⟨⟨⟨Z295,(R (R (R Z4756 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨(R u121 Z1277 121),(R Z5205 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R (R Z6753 u4 4) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4824 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5391,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),(R (R (R Z6853 u4 4) u68 68) u111 111),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3733⟩,⟨⟨(R Z783 u12 12),(R (R Z4893 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R Z5595 u120 120),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z7043,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z1053,(R Z5065 u84 84),Z1053,Z1053⟩,⟨Z1923,Z5773,Z1923,Z1923⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4458 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1073,(R Z5071 u84 84),Z1073,Z1073⟩,⟨Z1937,Z5785,Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7309,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5215,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,(R (R Z6760 u4 4) u68 68),Z2136,Z2136⟩,⟨Z3454,Z7717,Z3454,Z3454⟩⟩,⟨⟨Z538,(R (R Z4829 u12 12) u76 76),Z538,Z538⟩,⟨Z1487,Z5402,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6860 u4 4) u68 68) u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3757⟩,⟨⟨Z804,(R (R Z4899 u12 12) u76 76),Z804,Z804⟩,⟨Z1734,Z5609,Z1734,Z1734⟩,⟨Z2658,Z7059,Z2658,Z2658⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1116 94),(R Z5115 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1987 7),(R Z5840 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7419,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4777 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1349,Z5249,Z1349,Z1349⟩,⟨Z2194,(R (R Z6793 u4 4) u68 68),Z2194,Z2194⟩,⟨Z3530,Z7823,Z3530,Z3530⟩⟩,⟨⟨Z646,(R (R Z4845 u12 12) u76 76),Z646,Z646⟩,⟨Z1566,Z5453,Z1566,Z1566⟩,⟨(R u64 Z2464 64),Z6894,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3809⟩,⟨⟨(R u65 Z853 65),Z4930,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5640 u120 120),Z1762,Z1762⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7092 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4723 u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1174 71),(R Z5138 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R (R Z6715 u4 4) u68 68),Z2044,Z2044⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7518,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4793 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5297,Z1390,Z1390⟩,⟨(R Z2241 u111 111),(R (R Z6812 u4 4) u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3595⟩,⟨⟨(R u94 Z684 94),(R (R Z4864 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1604,Z5513,Z1604,Z1604⟩,⟨(R u121 Z2544 121),Z6936,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3881⟩,⟨⟨(R Z912 u84 84),(R Z4988 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1823,Z5687,Z1823,Z1823⟩,⟨Z2863,Z7148,Z2863,Z2863⟩,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4745 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5182 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,(R (R Z6740 u4 4) u68 68),Z2083,Z2083⟩,⟨Z3373,(R Z7624 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z476,(R (R (R Z4810 u12 12) u76 76) u120 120),Z476,Z476⟩,⟨Z1424,(R Z5349 u120 120),Z1424,Z1424⟩,⟨Z2271,(R (R Z6840 u4 4) u68 68),Z2271,Z2271⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R (R Z4881 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5569 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6988,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R Z968 u84 84),Z5034,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R Z5714 u120 120),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z7254 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z5080 u84 84),Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5793 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7329 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1315 94),Z5222,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6766 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3469,Z7742,Z3469,Z3469⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4833 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5417,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z6866 u4 4) u68 68) u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3778⟩,⟨⟨(R Z809 u76 76),(R (R Z4903 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,Z5617,Z1744,Z1744⟩,⟨(R u116 Z2700 116),Z7068,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4662 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5846,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),Z7490,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,Z5256,Z1368,Z1368⟩,⟨Z2207,(R (R Z6797 u4 4) u68 68),Z2207,Z2207⟩,⟨Z3563,Z7839,Z3563,Z3563⟩⟩,⟨⟨Z651,(R (R Z4849 u12 12) u76 76),Z651,Z651⟩,⟨Z1586,Z5477,Z1586,Z1586⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6901,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3833⟩,⟨⟨Z864,Z4938,Z864,Z864⟩,⟨Z1791,(R Z5651 u120 120),Z1791,Z1791⟩,⟨(R (R Z2766 u118 118) u125 125),Z7112,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4088⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5151 u84 84),Z1193,Z1193⟩,⟨Z2057,(R (R Z6720 u4 4) u68 68),Z2057,Z2057⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7535,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4797 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5310 u120 120),Z1394,Z1394⟩,⟨Z2245,(R (R Z6818 u4 4) u68 68),Z2245,Z2245⟩,Z3632⟩,⟨⟨(R u94 Z695 94),(R (R Z4868 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1634 94),Z5522,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2551 121),Z6942,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3939⟩,⟨⟨(R Z916 u84 84),Z4992,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1845,Z5691,Z1845,Z1845⟩,⟨Z2868,Z7169,Z2868,Z2868⟩,Z4218⟩⟩,⟨⟨⟨Z269,(R (R Z4749 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1248 57),(R (R Z5191 u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R (R Z6744 u4 4) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4814 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1442 u84 84),Z5356,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2279,(R (R Z6844 u4 4) u68 68),Z2279,Z2279⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R (R Z4885 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5587,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6996,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z975,(R Z5044 u120 120),Z975,Z975⟩,⟨Z1905,(R Z5740 u120 120),Z1905,Z1905⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4580 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5096 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨(R u121 Z3047 121),Z7354,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4769 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1325 94),Z5237,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2171,(R (R Z6779 u4 4) u68 68),Z2171,Z2171⟩,⟨Z3501,(R Z7763 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z4837 u12 12) u76 76),Z618,Z618⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5431,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2407,(R (R Z6877 u4 4) u68 68),Z2407,Z2407⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1751,(R Z5629 u120 120),Z1751,Z1751⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7073,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4683 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z5126 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5851 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z3221 64),Z7502,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4785 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z5273,Z1373,Z1373⟩,⟨Z2224,(R (R Z6801 u4 4) u68 68),Z2224,Z2224⟩,Z3569⟩,⟨⟨Z657,(R (R Z4854 u12 12) u76 76),Z657,Z657⟩,⟨Z1594,(R Z5491 u120 120),Z1594,Z1594⟩,⟨Z2507,Z6922,Z2507,Z2507⟩,Z3858⟩,⟨⟨Z879,(R Z4949 u120 120),Z879,Z879⟩,⟨Z1813,Z5665,Z1813,Z1813⟩,⟨(R Z2771 u125 125),Z7122,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4116⟩⟩,⟨⟨⟨Z194,(R (R Z4737 u12 12) u76 76),Z194,Z194⟩,⟨Z1201,(R Z5158 u84 84),Z1201,Z1201⟩,⟨Z2069,(R (R Z6731 u4 4) u68 68),Z2069,Z2069⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7558 u111 111),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4801 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1399,Z5321,Z1399,Z1399⟩,⟨Z2253,(R (R Z6831 u4 4) u68 68),Z2253,Z2253⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z4872 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5527,Z1640,Z1640⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6953,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z940,Z5001,Z940,Z940⟩,⟨(R u116 Z1852 116),(R Z5699 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2874 u120 120),Z7179,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4247⟩⟩,⟨⟨⟨Z292,(R (R (R Z4753 u12 12) u76 76) u84 84),Z292,Z292⟩,⟨(R u121 Z1271 121),Z5195,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R (R Z6749 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R Z7682 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z491,(R (R Z4820 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1446 u76 76) u84 84),Z5371,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2290 u76 76),(R (R Z6849 u4 4) u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3715⟩,⟨⟨Z761,(R (R Z4889 u12 12) u76 76),Z761,Z761⟩,⟨(R u65 Z1703 65),Z5592,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),(R Z7031 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z5059 u84 84),Z1023,Z1023⟩,⟨Z1920,(R Z5758 u120 120),Z1920,Z1920⟩,⟨(R u121 Z2956 121),Z7295,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4610 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z5105 u84 84),Z1108,Z1108⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5820 u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),(R Z7367 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4773 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1338 u122 122),(R Z5244 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2186 u122 122),(R (R Z6785 u4 4) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3515,(R Z7779 u111 111),Z3515,Z3515⟩⟩,⟨⟨Z632,(R (R Z4841 u12 12) u76 76),Z632,Z632⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R (R Z4918 u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5634,Z1758,Z1758⟩,⟨Z2735,Z7083,Z2735,Z2735⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5131 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z5867 u120 120),Z2035,Z2035⟩,⟨(R (R Z3259 u125 125) u128 128),Z7512,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4789 u12 12) u76 76),Z387,Z387⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨(R Z2237 u111 111),(R (R Z6807 u4 4) u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3589⟩,⟨⟨Z679,(R (R Z4860 u12 12) u76 76),Z679,Z679⟩,⟨Z1600,(R Z5503 u120 120),Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z6928,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩,⟨⟨Z897,(R Z4976 u120 120),Z897,Z897⟩,⟨Z1817,(R Z5677 u120 120),Z1817,Z1817⟩,⟨Z2830,(R Z7134 u111 111),Z2830,Z2830⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4741 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5174 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2078,(R (R Z6735 u4 4) u68 68),Z2078,Z2078⟩,⟨Z3323,Z7601,Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4805 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1407,(R Z5337 u120 120),Z1407,Z1407⟩,⟨Z2263,(R (R Z6835 u4 4) u68 68),Z2263,Z2263⟩,Z3656⟩,⟨⟨(R u7 Z719 7),(R (R Z4876 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5531,Z1649,Z1649⟩,⟨(R u116 Z2589 116),Z6973,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z961,(R Z5018 u120 120),Z961,Z961⟩,⟨(R Z1866 u68 68),Z5703,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u64 Z2887 64),Z7204,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4292⟩⟩,⟨⟨⟨Z296,(R (R (R Z4757 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨Z1282,Z5207,Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R (R Z6754 u4 4) u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,Z7692,Z3430,Z3430⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4825 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5394 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),(R (R Z6855 u4 4) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3737⟩,⟨⟨Z788,(R (R (R Z4895 u12 12) u76 76) u120 120),Z788,Z788⟩,⟨Z1723,Z5596,Z1723,Z1723⟩,⟨(R u116 Z2646 116),Z7054,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z1056,(R Z5066 u84 84),Z1056,Z1056⟩,⟨Z1924,(R Z5776 u120 120),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7302,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4459 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4510,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1074,(R Z5072 u84 84),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5786 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7310,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u58 58),Z5216,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,(R (R (R Z6761 u4 4) u68 68) u111 111),Z2151,Z2151⟩,⟨Z3455,Z7729,Z3455,Z3455⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4830 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5405 u120 120),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2339,(R (R Z6862 u4 4) u68 68),Z2339,Z2339⟩,Z3763⟩,⟨⟨(R Z805 u76 76),(R (R Z4900 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1739,(R Z5614 u120 120),Z1739,Z1739⟩,⟨Z2665,Z7061,Z2665,Z2665⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4648,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1119 94),(R Z5117 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1990 7),Z5842,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3090 64),Z7440,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4778 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨Z2196,(R (R Z6794 u4 4) u68 68),Z2196,Z2196⟩,⟨Z3531,Z7826,Z3531,Z3531⟩⟩,⟨⟨Z647,(R (R (R Z4846 u12 12) u76 76) u120 120),Z647,Z647⟩,⟨Z1583,Z5457,Z1583,Z1583⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z4931,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z5644 u120 120),Z1764,Z1764⟩,⟨Z2757,Z7103,Z2757,Z2757⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4726 u120 120),Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z5141 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R (R Z6716 u4 4) u68 68),Z2047,Z2047⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7519 u111 111),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4794 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨Z2242,(R (R Z6813 u4 4) u68 68),Z2242,Z2242⟩,Z3596⟩,⟨⟨Z689,(R (R (R Z4865 u12 12) u76 76) u120 120),Z689,Z689⟩,⟨Z1605,(R Z5518 u120 120),Z1605,Z1605⟩,⟨(R u121 Z2547 121),Z6937,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨Z2864,Z7154,Z2864,Z2864⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4746 u12 12) u76 76),Z247,Z247⟩,⟨Z1235,(R (R Z5184 u84 84) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z6741 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩,⟨⟨Z484,(R (R Z4811 u12 12) u76 76),Z484,Z484⟩,⟨Z1427,Z5350,Z1427,Z1427⟩,⟨Z2273,(R (R Z6841 u4 4) u68 68),Z2273,Z2273⟩,Z3677⟩,⟨⟨(R u71 Z733 71),(R (R Z4882 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5571,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6992,Z2613,Z2613⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z969,Z5037,Z969,Z969⟩,⟨Z1900,Z5732,Z1900,Z1900⟩,⟨(R u57 Z2940 57),Z7258,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5081 u84 84),Z1079,Z1079⟩,⟨Z1951,Z5795,Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z7333,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6769 u4 4) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3470,Z7743,Z3470,Z3470⟩⟩,⟨⟨Z545,(R (R Z4834 u12 12) u76 76),Z545,Z545⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5419,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6868 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3780⟩,⟨⟨(R Z810 u76 76),(R Z4904 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,Z5621,Z1746,Z1746⟩,⟨(R u116 Z2706 116),Z7069,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4663 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5123 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z5847 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3117 116),Z7491,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4782 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨Z2217,(R (R Z6798 u4 4) u68 68),Z2217,Z2217⟩,⟨Z3564,(R Z7843 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z652,(R (R Z4850 u12 12) u76 76),Z652,Z652⟩,⟨Z1588,(R Z5478 u120 120),Z1588,Z1588⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6918,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3835⟩,⟨⟨Z871,Z4939,Z871,Z871⟩,⟨Z1793,Z5652,Z1793,Z1793⟩,⟨(R (R Z2767 u118 118) u125 125),Z7113,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1195,(R (R Z5154 u84 84) u120 120),Z1195,Z1195⟩,⟨Z2058,(R (R Z6721 u4 4) u68 68),Z2058,Z2058⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7541,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4798 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1395,(R Z5311 u120 120),Z1395,Z1395⟩,⟨Z2247,(R (R Z6819 u4 4) u68 68),Z2247,Z2247⟩,Z3635⟩,⟨⟨(R Z700 u110 110),(R (R Z4869 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1635 94),Z5523,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2556,Z6946,Z2556,Z2556⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z917,Z4995,Z917,Z917⟩,⟨(R u116 Z1847 116),(R Z5695 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2869,Z7173,Z2869,Z2869⟩,Z4230⟩⟩,⟨⟨⟨Z270,(R (R Z4750 u12 12) u76 76),Z270,Z270⟩,⟨(R u121 Z1265 121),(R Z5192 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R (R (R Z6745 u4 4) u68 68) u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z7651,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4816 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1443 u76 76),(R Z5360 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2280,(R (R (R Z6845 u4 4) u68 68) u111 111),Z2280,Z2280⟩,Z3710⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6997,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z981,(R Z5048 u120 120),Z981,Z981⟩,⟨Z1911,Z5745,Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7289,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5098 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5808 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3048 121),Z7358,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4770 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1326 94),Z5239,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2177,(R (R Z6780 u4 4) u68 68),Z2177,Z2177⟩,⟨Z3505,Z7765,Z3505,Z3505⟩⟩,⟨⟨Z620,(R (R Z4838 u12 12) u76 76),Z620,Z620⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5435,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2413,(R (R (R Z6878 u4 4) u68 68) u111 111),Z2413,Z2413⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R Z4914 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5630,Z1752,Z1752⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7075,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4687,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),(R Z5127 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7503,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4786 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5274 u120 120),Z1376,Z1376⟩,⟨Z2225,(R (R Z6802 u4 4) u68 68),Z2225,Z2225⟩,Z3570⟩,⟨⟨Z663,(R (R (R Z4856 u12 12) u76 76) u120 120),Z663,Z663⟩,⟨Z1595,Z5492,Z1595,Z1595⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨Z882,Z4950,Z882,Z882⟩,⟨Z1814,(R Z5669 u120 120),Z1814,Z1814⟩,⟨Z2825,Z7127,Z2825,Z2825⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4738 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R Z5164 u84 84),Z1203,Z1203⟩,⟨Z2071,(R (R Z6732 u4 4) u68 68),Z2071,Z2071⟩,⟨Z3317,(R Z7561 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z440,(R (R Z4802 u12 12) u76 76),Z440,Z440⟩,⟨Z1401,(R Z5324 u120 120),Z1401,Z1401⟩,⟨Z2254,(R (R Z6832 u4 4) u68 68),Z2254,Z2254⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1643 94),Z5528,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6955,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z943,Z5005,Z943,Z943⟩,⟨(R u116 Z1856 116),Z5700,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2875 u120 120),(R Z7185 u111 111),(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z4248⟩⟩,⟨⟨⟨Z293,(R (R (R Z4754 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨(R u121 Z1274 121),Z5200,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R (R Z6750 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,Z7684,Z3424,Z3424⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4821 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1447,(R Z5379 u120 120),Z1447,Z1447⟩,⟨(R Z2291 u76 76),(R (R Z6851 u4 4) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3725⟩,⟨⟨Z774,(R (R (R Z4891 u12 12) u76 76) u120 120),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5593,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z7033,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5060 u84 84),Z1032,Z1032⟩,⟨Z1921,(R Z5771 u120 120),Z1921,Z1921⟩,⟨(R u121 Z2957 121),Z7297,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1110 94),(R Z5109 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5836 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3058 121),Z7382,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4774 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6786 u4 4) u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3519,Z7783,Z3519,Z3519⟩⟩,⟨⟨Z635,(R (R Z4842 u12 12) u76 76),Z635,Z635⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨Z2459,Z6891,Z2459,Z2459⟩,Z3803⟩,⟨⟨(R u65 Z847 65),Z4921,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,(R Z5635 u120 120),Z1759,Z1759⟩,⟨(R (R Z2740 u54 54) u61 61),Z7084,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z5132 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,(R Z5870 u120 120),Z2036,Z2036⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7513,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4790 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5293,Z1386,Z1386⟩,⟨(R Z2238 u111 111),(R (R Z6808 u4 4) u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3591⟩,⟨⟨Z680,(R (R Z4861 u12 12) u76 76),Z680,Z680⟩,⟨Z1601,(R Z5507 u120 120),Z1601,Z1601⟩,⟨(R u121 Z2538 121),Z6932,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866⟩,⟨⟨Z899,Z4977,Z899,Z899⟩,⟨Z1818,Z5678,Z1818,Z1818⟩,⟨Z2831,Z7141,Z2831,Z2831⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4742 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5175 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z6737 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4806 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1409,Z5339,Z1409,Z1409⟩,⟨(R Z2265 u12 12),(R (R (R Z6836 u4 4) u68 68) u111 111),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R (R Z4877 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),Z5540,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2590 116),Z6976,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),Z5019,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨Z2888,Z7211,Z2888,Z2888⟩,(R Z4301 u120 120)⟩⟩,⟨⟨⟨Z297,(R (R (R Z4758 u12 12) u76 76) u84 84),Z297,Z297⟩,⟨Z1288,Z5208,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z6756 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3443,Z7696,Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R Z4826 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z5397,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R (R Z6856 u4 4) u68 68),Z2295,Z2295⟩,Z3741⟩,⟨⟨Z794,(R (R Z4896 u12 12) u76 76),Z794,Z794⟩,⟨Z1724,Z5597,Z1724,Z1724⟩,⟨(R u116 Z2647 116),Z7055,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z1067,(R Z5067 u84 84),Z1067,Z1067⟩,⟨Z1925,Z5779,Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7303,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4460 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4518,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1075,(R Z5073 u84 84),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5787 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5219 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6764 u4 4) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3456,Z7737,Z3456,Z3456⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4831 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5415 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z6864 u4 4) u68 68),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3775⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R u116 Z2694 116),Z7063,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),(R Z5118 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z5843,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7457,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4779 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1363,Z5253,Z1363,Z1363⟩,⟨Z2198,(R (R Z6795 u4 4) u68 68),Z2198,Z2198⟩,⟨Z3534,(R Z7827 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z649,(R (R Z4847 u12 12) u76 76),Z649,Z649⟩,⟨Z1584,(R Z5461 u120 120),Z1584,Z1584⟩,⟨Z2498,Z6896,Z2498,Z2498⟩,Z3828⟩,⟨⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5647 u120 120),Z1773,Z1773⟩,⟨Z2761,Z7107,Z2761,Z2761⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4727 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R Z5142 u84 84),Z1182,Z1182⟩,⟨Z2049,(R (R Z6717 u4 4) u68 68),Z2049,Z2049⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7522,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4795 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5300 u120 120),Z1392,Z1392⟩,⟨Z2243,(R (R Z6814 u4 4) u68 68),Z2243,Z2243⟩,Z3613⟩,⟨⟨(R u94 Z690 94),(R (R Z4866 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3915⟩,⟨⟨(R Z914 u84 84),Z4990,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1839 u52 52),Z5689,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2865,Z7158,Z2865,Z2865⟩,Z4192⟩⟩,⟨⟨⟨Z267,(R (R Z4747 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1239 57),(R (R Z5187 u84 84) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R Z6742 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7633,Z3378,Z3378⟩⟩,⟨⟨Z485,(R (R Z4812 u12 12) u76 76),Z485,Z485⟩,⟨Z1433,Z5351,Z1433,Z1433⟩,⟨Z2274,(R (R Z6842 u4 4) u68 68),Z2274,Z2274⟩,Z3696⟩,⟨⟨(R u71 Z736 71),(R (R Z4883 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5574 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6993,Z2632,Z2632⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z971,Z5038,Z971,Z971⟩,⟨Z1902,Z5733,Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z7261,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5085 u84 84) u120 120),Z1082,Z1082⟩,⟨Z1954,Z5796,Z1954,Z1954⟩,⟨(R u121 Z3045 121),Z7334,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨Z2164,(R (R Z6770 u4 4) u68 68),Z2164,Z2164⟩,⟨Z3471,Z7750,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R (R Z4835 u12 12) u76 76) u120 120),Z599,Z599⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5424,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2402,(R (R Z6874 u4 4) u68 68),Z2402,Z2402⟩,Z3782⟩,⟨⟨Z811,(R Z4905 u84 84),Z811,Z811⟩,⟨Z1749,(R Z5622 u120 120),Z1749,Z1749⟩,⟨(R (R u116 Z2713 116) u120 120),Z7070,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4664 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R (R Z5124 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5849,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7497,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4783 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,Z5268,Z1370,Z1370⟩,⟨Z2219,(R (R Z6799 u4 4) u68 68),Z2219,Z2219⟩,⟨Z3566,(R Z7850 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R Z4852 u12 12) u76 76),Z653,Z653⟩,⟨Z1589,(R Z5485 u120 120),Z1589,Z1589⟩,⟨(R (R Z2505 u111 111) u128 128),Z6919,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3837⟩,⟨⟨Z875,Z4942,Z875,Z875⟩,⟨Z1799,(R Z5660 u120 120),Z1799,Z1799⟩,⟨(R (R Z2769 u118 118) u125 125),Z7117,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4735 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,(R Z5156 u84 84),Z1197,Z1197⟩,⟨Z2061,(R (R Z6723 u4 4) u68 68),Z2061,Z2061⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7548,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4799 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨Z2248,(R (R Z6829 u4 4) u68 68),Z2248,Z2248⟩,Z3642⟩,⟨⟨Z705,(R (R Z4870 u12 12) u76 76),Z705,Z705⟩,⟨Z1637,Z5525,Z1637,Z1637⟩,⟨Z2560,Z6949,Z2560,Z2560⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z926,Z4996,Z926,Z926⟩,⟨Z1849,Z5696,Z1849,Z1849⟩,⟨(R Z2872 u120 120),Z7176,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z4240⟩⟩,⟨⟨⟨Z288,(R (R (R Z4751 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨(R u121 Z1268 121),Z5193,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),(R (R Z6747 u4 4) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3388,Z7656,Z3388,Z3388⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4817 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5362,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2282,(R (R Z6847 u4 4) u68 68),Z2282,Z2282⟩,Z3712⟩,⟨⟨(R u71 Z748 71),(R (R Z4887 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5589,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z7000,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R Z992 u52 52),(R Z5055 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7293,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5099 u84 84) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),(R Z5811 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3055 121),(R Z7359 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4771 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6782 u4 4) u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3509,Z7772,Z3509,Z3509⟩⟩,⟨⟨Z625,(R (R Z4839 u12 12) u76 76),Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5436,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,Z3787⟩,⟨⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5631,Z1755,Z1755⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7077,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R (R Z4039 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z5128 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5857 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3255,Z7506,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4787 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,Z5276,Z1377,Z1377⟩,⟨Z2230,(R (R (R Z6803 u4 4) u68 68) u111 111),Z2230,Z2230⟩,Z3572⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4857 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1597,(R Z5496 u120 120),Z1597,Z1597⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨Z2826,Z7132,Z2826,Z2826⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4739 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R Z5172 u84 84),Z1205,Z1205⟩,⟨Z2074,(R (R Z6733 u4 4) u68 68),Z2074,Z2074⟩,⟨Z3319,Z7563,Z3319,Z3319⟩⟩,⟨⟨Z459,(R (R Z4803 u12 12) u76 76),Z459,Z459⟩,⟨Z1403,Z5327,Z1403,Z1403⟩,⟨Z2256,(R (R Z6833 u4 4) u68 68),Z2256,Z2256⟩,Z3653⟩,⟨⟨(R u7 Z714 7),(R (R Z4874 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1644 94),(R Z5529 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6967,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z954,Z5006,Z954,Z954⟩,⟨(R u116 Z1858 116),Z5701,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2876 u120 120),Z7193,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4260⟩⟩,⟨⟨⟨Z294,(R (R (R Z4755 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R (R Z6751 u4 4) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5387 u120 120),Z1461,Z1461⟩,⟨(R Z2292 u76 76),(R (R Z6852 u4 4) u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3732⟩,⟨⟨(R Z780 u12 12),(R (R Z4892 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5594,Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z7037,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z1046,(R Z5061 u84 84),Z1046,Z1046⟩,⟨Z1922,Z5772,Z1922,Z1922⟩,⟨(R u121 Z2961 121),Z7298,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4639 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1113 94),(R (R Z5112 u84 84) u120 120),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1984 7),Z5837,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7392 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4775 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1346,Z5246,Z1346,Z1346⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6788 u4 4) u68 68),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3524,(R Z7791 u111 111),Z3524,Z3524⟩⟩,⟨⟨Z641,(R (R Z4843 u12 12) u76 76),Z641,Z641⟩,⟨Z1557,(R Z5451 u120 120),Z1557,Z1557⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,Z3805⟩,⟨⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5636,Z1760,Z1760⟩,⟨(R (R Z2741 u54 54) u61 61),Z7089,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4720,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R (R Z5135 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z5872 u120 120),Z2041,Z2041⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7515,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4791 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨Z2239,(R (R Z6810 u4 4) u68 68),Z2239,Z2239⟩,Z3593⟩,⟨⟨(R u94 Z681 94),(R (R Z4862 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1602,Z5509,Z1602,Z1602⟩,⟨(R u121 Z2541 121),Z6933,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨Z910,Z4978,Z910,Z910⟩,⟨Z1819,Z5679,Z1819,Z1819⟩,⟨Z2836,Z7146,Z2836,Z2836⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4743 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5177 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R (R Z6738 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3328,Z7614,Z3328,Z3328⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4807 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1412,Z5344,Z1412,Z1412⟩,⟨Z2269,(R (R Z6838 u4 4) u68 68),Z2269,Z2269⟩,Z3671⟩,⟨⟨(R u7 Z722 7),(R (R Z4878 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5548 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6978,Z2596,Z2596⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),Z5025,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5705 u120 120),Z1879,Z1879⟩,⟨(R u64 Z2898 64),Z7223,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z298,(R (R (R Z4759 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨Z1290,Z5209,Z1290,Z1290⟩,⟨(R u121 Z2128 121),(R (R Z6757 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3445,Z7713,Z3445,Z3445⟩⟩,⟨⟨Z531,(R (R Z4827 u12 12) u76 76),Z531,Z531⟩,⟨(R u94 Z1476 94),(R Z5400 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2310,(R (R Z6858 u4 4) u68 68),Z2310,Z2310⟩,Z3750⟩,⟨⟨Z799,(R (R Z4897 u12 12) u76 76),Z799,Z799⟩,⟨Z1726,(R Z5605 u120 120),Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z7056,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4015 u12 12) u76 76)⟩,⟨⟨Z1070,(R Z5069 u84 84),Z1070,Z1070⟩,⟨Z1928,(R Z5780 u120 120),Z1928,Z1928⟩,⟨Z3018,Z7306,Z3018,Z3018⟩,(R Z4502 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25716 ok25716)

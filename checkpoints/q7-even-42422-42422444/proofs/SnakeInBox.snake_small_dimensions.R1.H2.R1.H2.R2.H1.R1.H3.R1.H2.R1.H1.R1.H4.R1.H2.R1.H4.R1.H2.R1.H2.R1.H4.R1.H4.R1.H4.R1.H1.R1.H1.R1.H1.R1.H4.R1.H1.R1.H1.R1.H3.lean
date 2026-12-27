import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37553 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3285391) (lf 909835988728627270) (lf 155659)) (node (lf 57727649128457) (lf 126452293746728) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 15436071014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 6124994653782087483412) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 1008918473160097803) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 1035927976698888244) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906933904) (lf 1035945570495938646) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 7453250300183650320406) (lf 811091) (lf 811091))) (node (node (lf 1261021641035644936) (lf 8855446045267516456984) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466155389082) (lf 1117015860944044084) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701915) (lf 7453178234893030866952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 96767761055776) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 116553870114856) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 8634103149472806371386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365607) (lf 8781559980984648679432) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613989) (lf 3408249) (lf 1044957171689521246) (lf 1613989)) (node (lf 128654538801323) (lf 7379517379178834346028) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449731143) (lf 1008916276150272072) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 8560009907512451268628) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940557) (lf 8412417942723020161048) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 15704342580) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1035951068054077536) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 7674755344256643710998) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302635262088) (lf 774704906270769180) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911309487) (lf 136347898544180) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 90169080578056) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522841) (lf 8191291205416773091360) (lf 3522841) (lf 3522841))) (node (node (lf 10625756950164884652056) (lf 1053944574500093992) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805189808295) (lf 6272568601973985820684) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 127554489745446) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109961364504713) (lf 10469212167) (lf 108864805060676) (lf 109961364504713)) (node (lf 95119232770189) (lf 128654404042796) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 8265123241897275113548) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 7453340371076686266388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 963882476215304244) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 5682227753418909384712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 7674611231267590848538) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 55530236715075) (lf 8855355989767643299894) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101206689) (lf 8781415865796572561416) (lf 15101206689) (lf 15101206689)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275619) (lf 1035937872303685672) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044949476249747652) (lf 131955623329876) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500754985) (lf 87970325725196) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473751) (lf 855785096081817648) (lf 3473751) (lf 3473751)))) (node (node (node (lf 112710479126669) (lf 14227767303) (lf 8560289158177139441734) (lf 112710479126669)) (node (lf 7449468967) (lf 8634058105779951190060) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 9150611997831264501844) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662138928) (lf 7453178242589612261398) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84023517546408279781031942) (lf 7822320290746845429784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 1008923970718318644) (lf 16644513974) (lf 16644513974)) (node (lf 1558297154224275530) (lf 81372987424776) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 8191264180520473935898) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575444) (lf 8855419025868775440412) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295867589) (lf 128655343566906) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 999900281473581064) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 8781559996377811468324) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 117656200593448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 136354072559706) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404873) (lf 12349177868) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375461) (lf 111062486171696) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 1071965575314260038) (lf 548883)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114362968260804) (lf 136355548954736) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411962059) (lf 7453160227091591118868) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 117656200593419) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 954865381221548084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1117010363788755030) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7453277321781414592534) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 85765396955164) (lf 88520954929289) (lf 88520954929289)) (node (lf 483357) (lf 1080989262411497524) (lf 483357) (lf 483357)) (node (lf 69825498701903) (lf 6051252706886319079432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 999900283084193824) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 126450682724392) (lf 12819095707) (lf 12819095707)) (node (lf 117661570236615) (lf 1053944575842664506) (lf 117661570236615) (lf 117661570236615)) (node (lf 108203214755541699262988326) (lf 8781587002582412951560) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 1044936279760633894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3506553) (lf 8560172060188781084734) (lf 319495)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8634112164368642523208) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574799) (lf 7674593213570546450452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 83566373699608) (lf 11879587985) (lf 11879587985)) (node (lf 3557187621) (lf 918844280247222324) (lf 3557187621) (lf 3557187621)) (node (lf 1531270608053633044) (lf 1117015861346893920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 122055857782806) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 1035913683047710748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192414) (lf 109963377180726) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926708973726) (lf 6494001586253917896712) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 88521223381137) (lf 14362001448) (lf 88521223381137) (lf 88521223381137)) (node (lf 12101532530700077023300) (lf 125358016593996) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076843046387410583718) (lf 7453160222693544607756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 8781695105466144456742) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 11543085063) (lf 8191291225207982391364) (lf 614411)) (node (lf 96768634470540) (lf 8043681230626878980140) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192781) (lf 8855464088253328293964) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 8560172037099036901396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182836931263069331474) (lf 112160387203096) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 105015642841255) (lf 1117004865827602484) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 96767358402586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1035927978309894198) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7305703361494888349704) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 1044936279626416164) (lf 3522857) (lf 3522857))) (node (node (lf 55528894341157) (lf 981896874993221672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747592) (lf 123159664394326) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454227497) (lf 8560027917512914272268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440987) (lf 999900284157935664) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13758734477) (lf 14630469643) (lf 8781650089261079969866) (lf 13758734477)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579145) (lf 1117009264277127252) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 7453205264187376533526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782210711) (lf 7822338305145354944536) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644513944) (lf 1117010363385823284) (lf 16644513944) (lf 16644513944)) (node (lf 12765570287405265141786) (lf 6051207670890045292552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 8191291202118238208026) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1026906485403975708) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7527172404258653405242) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 104462731952136) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359031) (lf 122056797306916) (lf 3359031) (lf 3359031))) (node (node (lf 15436529831) (lf 1026943867054456872) (lf 15436529831) (lf 15436529831)) (node (lf 1053962173398221003) (lf 128657893703776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835899593) (lf 108861046964236) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506533) (lf 122057602613296) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1220745) (lf 3506545) (lf 1044946176573243466) (lf 1220745)) (node (lf 90068884478223274941366282) (lf 1008900880973856812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9150539933640156676168) (lf 1695823) (lf 1695823)) (node (lf 130857656139978) (lf 8781325800401094754324) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473609) (lf 1053965465221333003) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 13422362676) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 9150593986731289870426) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 12349259798) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 1053928081825529884) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423169371576303644) (lf 1080990361923141684) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 69825364451407) (lf 7674566185375712411656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 104464342564896) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 12214255656) (lf 14966841503) (lf 14966841503)) (node (lf 126458200178887) (lf 119860189937736) (lf 126458200178887) (lf 126458200178887)) (node (lf 131407277777063) (lf 8560289124092278980616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 7674728331454972461094) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 111063425695806) (lf 40134926082057)) (node (lf 3020251173) (lf 109962706092076) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 8855491107652069310536) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 96766955749396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1008916274136809524) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 9150639029324633423974) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781975) (lf 87971265249306) (lf 16577781975) (lf 16577781975))) (node (node (lf 102815008792731) (lf 8412535038512355262492) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7674593206973476683784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 8560036937906308562980) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821505688) (lf 15435874344) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912455614661) (lf 136353133035596) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243941) (lf 6272586616372495335436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 7453340383171314171946) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887797112474236461066) (lf 12214255623) (lf 130855037943876) (lf 9887797112474236461066)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 1080976069211586636) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317645164718) (lf 8191264177221939052564) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295441557) (lf 123155503644696) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 1008922871206674484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 8781280757807751200776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884026638398) (lf 999900282681540634) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214830101) (lf 136349911810076) (lf 2214830101) (lf 2214830101)) (node (lf 11953868503918762827842) (lf 109963645616186) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6913024067) (lf 8560081958509419560968) (lf 6913024067) (lf 6913024067)) (node (lf 3260715) (lf 8560145024297365651492) (lf 3260715) (lf 3260715))) (node (node (lf 15302230181) (lf 1080976068271767592) (lf 15302230181) (lf 15302230181)) (node (lf 58829174317131) (lf 131955757547606) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 828755799320117260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 104465416306736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 253969) (lf 15435874315) (lf 8560289163674697580624) (lf 253969)) (node (lf 16040452267) (lf 1008900882987483180) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 9150566962934502342742) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 6125057705276382412822) (lf 16175145169) (lf 16175145169))) (node (node (lf 963870386419859607) (lf 8412670144302153367576) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638576050203) (lf 1053962166686400564) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7674521149379438624776) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211529) (lf 6125057710773940551712) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1008900880973791272) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 918836587021303866) (lf 56630151028807) (lf 56630151028807)) (node (lf 1044961022799544484) (lf 107761266884616) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522871) (lf 8781695104366632828964) (lf 3522871) (lf 3522871))) (node (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 126459138850916) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 8560199054298754662412) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424615) (lf 12752191550) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1351821) (lf 3473779) (lf 1071971072872398928) (lf 1351821)) (node (lf 129204361732267) (lf 1080958476085526572) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 963880279876485192) (lf 7449747535) (lf 7449747535)) (node (lf 1071985919098699946) (lf 828750302298767380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 128651317035019) (lf 5436219409) (lf 5436219409)) (node (lf 131953275027600) (lf 14630469684) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430150867) (lf 1117012562812010586) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 104463671476246) (lf 8121147495) (lf 8121147495))) (node (node (lf 720660063086346376) (lf 7822194192156302082076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672799) (lf 1117021358502264884) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195735) (lf 6493992579054663139336) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 7674755349754201849888) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 12482723880) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 128656283091016) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 111061815083046) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152083657170950) (lf 3441023) (lf 114361960628286) (lf 9740205152083657170950)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 9150539935839179931724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291503) (lf 12349243412) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 1026904284635496472) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1080973869248479284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470487) (lf 9150666053121420951658) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307161192) (lf 7453232287984164061210) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102265185861787) (lf 7822257242551085383708) (lf 102265185861787) (lf 102265185861787)) (node (lf 5570650179) (lf 128655075131446) (lf 5570650179) (lf 5570650179)) (node (lf 193520556703776) (lf 8781397851398063046664) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1032232) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 123159530176596) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 84671790792716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490133) (lf 122057199960106) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10537279629) (lf 13422362631) (lf 114362497499206) (lf 10537279629)) (node (lf 3154468903) (lf 8043744281021662281772) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 9150548947436481200212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913457) (lf 8191291198819703324692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1080980466318344244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 828743704423596040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16644964576) (lf 8560172040397571784730) (lf 16644964576) (lf 16644964576))) (node (node (lf 88521223397517) (lf 8634031075386093895708) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 119859250413626) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 891813890416492552) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 8191246171619522560036) (lf 3211569) (lf 3211569))) (node (node (lf 56628540137507) (lf 1053958868151468072) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 125358956118106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404901) (lf 96766418878476) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473761) (lf 107763951239216) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1433745) (lf 16643981323) (lf 130857453863016) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1053936879261270060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966728) (lf 9150593984532266614870) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 7453232285785140805654) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13745439023113) (lf 8265105198911463276568) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 1026943867054456884) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 6125012661583527231496) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7453232291282698944544) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 100059182432296) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 8265123232001670463546) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 7674755336560062316552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211583) (lf 828759099599880230) (lf 3211583) (lf 3211583))) (node (node (lf 57727112241161) (lf 125352782102568) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495239061920104516) (lf 15301853284) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076801099) (lf 127552744914956) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 909834889216999492) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286731) (lf 3309935) (lf 936857586492899398) (lf 286731)) (node (lf 10920940892388331929636) (lf 1080992560946429992) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724082829) (lf 131957099724906) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545428901930) (lf 6272568606372032331796) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 113261375897744) (lf 1053954470104891403) (lf 113261375897744) (lf 113261375897744)) (node (lf 62125695672337) (lf 1053942375476805684) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609772716176) (lf 9150639020528540401750) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 7674611229068567592982) (lf 811059) (lf 811059))) (node (node (lf 1261025489527668744) (lf 1008889887871205400) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816283967642) (lf 123153758814260) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001999) (lf 7674539163777948139528) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 855785095008075808) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 119852807651368) (lf 12819112095) (lf 12819112095)) (node (lf 118211393167559) (lf 9150611983537613340730) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 114358336749576) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457347) (lf 855785095410728998) (lf 3457347) (lf 3457347)))) (node (node (node (lf 882795696851353736) (lf 3424633) (lf 1071984267011932264) (lf 882795696851353736)) (node (lf 1053944579064430763) (lf 8043600165833586163756) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 7453223277486374420500) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 8486204919017992585240) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 16107044916) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647172) (lf 9150639026026098540640) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523800631) (lf 111060741341206) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 10469408796) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 102266795671606) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 8191093033839028895752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 122056528871456) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164750401552) (lf 13422362664) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535120437257) (lf 117661435084876) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394310) (lf 6493929530858903093260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375437) (lf 130853024677926) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 10469212171) (lf 7674755369545411149892) (lf 106507)) (node (lf 97318390243469) (lf 131952938975276) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 981896877409255500) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 104463537258516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 981896874993221684) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 6051162634893771505672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130745) (lf 93468823470106) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236565) (lf 117658213859356) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412128323) (lf 8412670160794827784246) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709957996704) (lf 828759097586614280) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326247) (lf 909828290805055524) (lf 3326247) (lf 3326247))) (node (node (lf 29140078370853) (lf 1080973869248479272) (lf 29140078370853) (lf 29140078370853)) (node (lf 936859236700815496) (lf 136353669906516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273269289) (lf 6125057699778824273932) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490135) (lf 882806693846089776) (lf 3490135) (lf 3490135)))) (node (node (node (lf 112711552868493) (lf 14227767307) (lf 8781650087062056714310) (lf 112711552868493)) (node (lf 7449600047) (lf 8855419034664868462636) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595529) (lf 1026937271729553492) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792661942320) (lf 84672461881366) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100615985504407) (lf 8265042148516679974936) (lf 100615985504407) (lf 100615985504407)) (node (lf 136351858475160) (lf 1026938369496236084) (lf 136351858475160) (lf 136351858475160)) (node (lf 1558297154224275482) (lf 8559955857719852957704) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 8560199061995336056858) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 981870489130188828) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369609413) (lf 131953878499386) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727339076) (lf 1044936277747367944) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 114360215797796) (lf 3473717) (lf 3473717))) (node (node (lf 127005875364007) (lf 1008926169741606952) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 14630764634) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 1044936278015803404) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 114361021104176) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 936859785516154954) (lf 548899)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 16107159664) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 7674521155976508391444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1008908577555300404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933443) (lf 8412724223781565628506) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 7674638250666331865110) (lf 2023635) (lf 2023635))) (node (node (lf 101715631349911) (lf 819740897712603164) (lf 101715631349911) (lf 101715631349911)) (node (lf 434221) (lf 1117018059967332404) (lf 434221) (lf 434221)) (node (lf 69825498701855) (lf 6125039683181291503624) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 1044936279357980704) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 131948911951912) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258823) (lf 112163608428616) (lf 126457663258823) (lf 126457663258823)) (node (lf 108203214782563847118569510) (lf 122054918258696) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211591) (lf 1071957877524906022) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3539321) (lf 7453376422963449479230) (lf 581639)) (node (lf 26941055131685) (lf 7822257251347178405932) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8855473093253559795784) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574767) (lf 91269397528596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027071633) (lf 10200875032) (lf 14027071633) (lf 14027071633)) (node (lf 3557187605) (lf 954873077803057204) (lf 3557187605) (lf 3557187605)) (node (lf 186922681532436) (lf 9150621013826612281444) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130791) (lf 127553416003606) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1080949679992504348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 112162400469046) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 7674593222366639472676) (lf 3293467) (lf 3293467))) (node (node (lf 123705863938201) (lf 14630469672) (lf 123705863938201) (lf 123705863938201)) (node (lf 12101532526851584983048) (lf 126457528238156) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870068535266164902) (lf 7674521151578461880332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 7453277332776530870314) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155085) (lf 11543085067) (lf 8560226106682844512324) (lf 1155085)) (node (lf 95119165653132) (lf 8265042159511796252716) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395921) (lf 9150611993433217990732) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796814) (lf 8560181044298291658772) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981046451145187346) (lf 116558433779736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 105015642841239) (lf 112158642372660) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 7674476113383164837896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 882806692369694746) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946378261) (lf 126454307012636) (lf 1946378261) (lf 1946378261)) (node (lf 55530505183301) (lf 1053942376819408950) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 7453277314084833198088) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 1071957877390688292) (lf 3162411) (lf 3162411))) (node (node (lf 10773132750418941878306) (lf 1008918473160097832) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1044949476249731208) (lf 125358687682646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 7453232280287582666764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 1044936280431722544) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112711552966797) (lf 15033171979) (lf 122059750096976) (lf 112711552966797)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 8412697199984778100822) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194321) (lf 7674566193072293806102) (lf 16175194321) (lf 16175194321))) (node (node (lf 100066162573463) (lf 8265060162915189489688) (lf 100066162573463) (lf 100066162573463)) (node (lf 1531963) (lf 117656200593460) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 6124994647185017716744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 8560226083593100328986) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 11543085096) (lf 2214846491) (lf 2214846491)) (node (lf 43435608825923) (lf 8412616119798322495546) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108474179749) (lf 8560145008904202862600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183))) (node (node (lf 126456052433063) (lf 1035951066443415592) (lf 126456052433063) (lf 126456052433063)) (node (lf 128657491853515) (lf 131956428636256) (lf 128657491853515) (lf 128657491853515)) (node (lf 136905372803273) (lf 7674755338759085572108) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539301) (lf 127555160834096) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1351817) (lf 3359091) (lf 1071967774337515594) (lf 1351817)) (node (lf 90068884532267570048622602) (lf 1026915279751774252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 8043744296414825070664) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139946) (lf 7453178241490100633620) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957257) (lf 1080987063388209163) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 13690830900) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 1026940570264436826) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 1080949679992406044) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 1117019159478976564) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 87970057289736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 7453367399271520305184) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 954863182198259752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 8781695088973470040072) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 107763280150566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061028098951421958) (lf 3359103) (lf 8191264200311683235902) (lf 9740061028098951421958)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1053952272424058952) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324303) (lf 855785094202769428) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 7822194189957278826520) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 1026930672914726964) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112082825364) (lf 9150666050922397696102) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 828752501724708890) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 91268592222216) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277089) (lf 8781397866791225835556) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837821505680) (lf 15704342568) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128106595147973) (lf 13691240524) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 111062083518506) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121270329483274) (lf 12214255627) (lf 8560289157077627813956) (lf 9887797121270329483274)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 1117004866230616140) (lf 62128917192721) (lf 62128917192721)) (node (lf 1076488969238724782) (lf 8560199058696801173524) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 125354526933016) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 1026937269984591924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 5534689829625983565832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040049) (lf 7453340374375221149722) (lf 2040049) (lf 2040049))) (node (node (lf 2214830093) (lf 10470015004) (lf 2214830093) (lf 2214830093)) (node (lf 117111747322053) (lf 112162668904506) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 8781442887394336833544) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 963886874261880872) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 136353804124246) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 7453250294686092181516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 8560145030894435418160) (lf 3375457) (lf 3375457)))) (node (node (node (lf 385041) (lf 15704342535) (lf 8781650092559614853200) (lf 385041)) (node (lf 12819226791) (lf 8855464070661142249516) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353737) (lf 8412724221582542372950) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 7453223278585886048278) (lf 16175145137) (lf 16175145137))) (node (node (lf 117659959279767) (lf 8486457120597125791768) (lf 117659959279767) (lf 117659959279767)) (node (lf 32439015923739) (lf 1080983764853276724) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 82472499068936) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227913) (lf 7453223284083444187168) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 954865384040333370) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 8191237149027105013768) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178813) (lf 7453250308979743342630) (lf 3178813) (lf 3178813))) (node (node (lf 57727112241189) (lf 1053967664244621352) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 128658162139236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465800) (lf 8781559983183671934988) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457383) (lf 1044939579503476798) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1613965) (lf 3539315) (lf 14899675230) (lf 1613965)) (node (lf 129205167038635) (lf 1116987273641361452) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7453205263087864905748) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 131949851967499) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 15033172020) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7453367393773962166294) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 8264916049926136627228) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11732412989545260630046) (lf 128651317035060) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 828752500516749320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 111061412429856) (lf 3326231) (lf 3326231))) (node (node (lf 53328528744465) (lf 954865381221548072) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874311) (lf 131954818023496) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 114360350015526) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13490069641) (lf 3473791) (lf 122058542137406) (lf 13490069641)) (node (lf 3288702989) (lf 123156845821996) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 999900282278887444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29138736029715) (lf 1035911484024455192) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578646) (lf 1117002666804314164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 1117021358905032810) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161192) (lf 7674593216869081333786) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 119857371906203) (lf 8264979100320919928860) (lf 119857371906203) (lf 119857371906203)) (node (lf 97322144410151951708749891) (lf 131953610063926) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321425) (lf 6494019600652427411464) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 96768029491236) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 918844280247222312) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 125358553464916) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243913) (lf 8781343810401557757964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539285) (lf 127554758180906) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11611021453) (lf 13422362635) (lf 8781587036667273412678) (lf 11611021453)) (node (lf 4228243499) (lf 963864886713696300) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 8265123246295321624660) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 8560226080294565445652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1117009263874179124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7453376403172240179226) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 8855392004271011168284) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295834821) (lf 123157785346106) (lf 14295834821) (lf 14295834821)) (node (lf 15772475619) (lf 909828288926007304) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7674755351953225105444) (lf 3244337) (lf 3244337))) (node (node (lf 56628540203047) (lf 116556688949288) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 126458467762266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 882806691430170636) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 7674737344151785357360) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1695889) (lf 1032203) (lf 8781695136252470034526) (lf 1695889)) (node (lf 1450033) (lf 12214255668) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 8486529212276024311894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 963853891597418520) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1035951066443415604) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 6272586614173472079880) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8560036935707285307424) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 426024) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 8486484160886587736122) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 111059801817096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 7010555472807673069606) (lf 3277119) (lf 3277119))) (node (node (lf 26940786647049) (lf 1053968763756265512) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 128658296356966) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076801067) (lf 130851279847436) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441003) (lf 936856486981271620) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548875) (lf 3342703) (lf 13289062470) (lf 548875)) (node (lf 10920940888539839889416) (lf 128651317035048) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 112713566560397) (lf 136355146301546) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630361895557480490) (lf 828744804740546580) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 112158642372619) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 100064014286900) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 1053959969005453398) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 93468555034646) (lf 679987) (lf 679987))) (node (node (lf 88520954929301) (lf 8855464059666025971736) (lf 88520954929301) (lf 88520954929301)) (node (lf 483381) (lf 1035953265466703924) (lf 483381) (lf 483381)) (node (lf 69825498701911) (lf 8559982879317617229832) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 123151745187880) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1026922978078392378) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 8191291192222633558024) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3449251) (lf 7453367415764194721854) (lf 73735)) (node (lf 128655344107691) (lf 8264961094718503436332) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448523) (lf 9150611991234194735176) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574823) (lf 90169885884436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 8855139800492854706200) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 16643981364) (lf 3691405331) (lf 3691405331)) (node (lf 186922681647124) (lf 1053965466563592288) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986798679) (lf 114359276273686) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 1008892084880834588) (lf 32437673631771) (lf 32437673631771)) (node (lf 860289795624386718) (lf 8043618185729653817398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 8560027915313891016712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 127554087092256) (lf 3195163) (lf 3195163))) (node (node (lf 88521357631641) (lf 13690830888) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729259970569) (lf 119860458373196) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394278) (lf 828744804203675660) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 8560289140584953397286) (lf 3391821) (lf 3391821)))) (node (node (node (lf 221195) (lf 327687) (lf 8560199085085080240196) (lf 221195)) (node (lf 792728653582860428) (lf 136350985551916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 7453367392674450538516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 8633913979596758794264) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 1008918473160097844) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248573974) (lf 6124949611188743929864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712016057) (lf 7453277323980437848090) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888236557) (lf 119857237147676) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 9150548930943806783542) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 7010555456314998652936) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 12349374500) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 1117002666804314152) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560226109437932765320) (lf 14228111444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642341) (lf 7453223273088327909388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359067) (lf 891813893100847152) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11611119757) (lf 14362001419) (lf 114362765934666) (lf 11611119757)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 9150666041026793046100) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792259289136) (lf 8781343815899115896854) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 118208171548823) (lf 8412616101106624823320) (lf 118208171548823) (lf 118208171548823)) (node (lf 136351858475160) (lf 1053959967663112244) (lf 136351858475160) (lf 136351858475160)) (node (lf 1558297154224209946) (lf 8781316786604770230280) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 8781559990880253329434) (lf 3449251) (lf 3449251))) (node (node (lf 86321998758028) (lf 1008892086894460956) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674949) (lf 136351925076026) (lf 15369674949) (lf 15369674949)) (node (lf 1603338648727339044) (lf 1071957875511640072) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506485) (lf 8191291207615796346916) (lf 3506485) (lf 3506485))) (node (node (lf 12215238823) (lf 1026940568519524392) (lf 12215238823) (lf 12215238823)) (node (lf 119860593524939) (lf 125359358771296) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905372803301) (lf 7453340366678639755276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424613) (lf 8191291214212866113584) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 13557497930) (lf 9518817198302440800262)) (node (lf 58827831877675) (lf 954857684640104492) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 16644030584) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 82473304375316) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 1053962166686400523) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 1026922976333217844) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 8486511200076538052698) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 96767089967126) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462601) (lf 10469310492) (lf 101715094462601) (lf 101715094462601)) (node (lf 434205) (lf 125352782102580) (lf 434205) (lf 434205)) (node (lf 52232909938767) (lf 828750301493461000) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 1071957877122252832) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 136347495333928) (lf 12819095703) (lf 12819095703)) (node (lf 126458200129735) (lf 116561655005256) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608643239) (lf 127552476479496) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 7453340380972290916390) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3187075) (lf 108864402407486) (lf 1122313)) (node (lf 3288703019) (lf 8412553061706957799468) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 9150620998433449492552) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 93468420816916) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 1026904284635398168) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 963880277192015924) (lf 3557072917) (lf 3557072917)) (node (lf 14295908548) (lf 1053967665586847844) (lf 14295908548) (lf 14295908548)) (node (lf 16712130775) (lf 7453205266386399789082) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897477251082) (lf 85770363109404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015575691422) (lf 116560447045686) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 7010510420318724866056) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 91270471270436) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938193) (lf 15033172008) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532530700077023240) (lf 128656551526476) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9076870067985174806694) (lf 8781325796003048243212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 12349423658) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217707533) (lf 425991) (lf 122058944790596) (lf 42334217707533)) (node (lf 96768634421388) (lf 9150485875051465343020) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843418129) (lf 1026932873683042380) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080995317913796782) (lf 7674755343157132083220) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537345173) (lf 117657945423896) (lf 10537345173) (lf 10537345173)) (node (lf 100617327796375) (lf 963886874261880884) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 76974940848136) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 909828290133966874) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946378253) (lf 128653330300956) (lf 1946378253) (lf 1946378253)) (node (lf 55531042054213) (lf 1080963974583681078) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 7674638242969750470664) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 7453340379872779288612) (lf 3195179) (lf 3195179))) (node (node (lf 10773348923201055662114) (lf 1026932871938015272) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663051) (lf 126458199326806) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 91268860657676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 1071957878195994672) (lf 3490139) (lf 3490139)))) (node (node (node (lf 918828892453732493) (lf 15301640199) (lf 127557308317776) (lf 918828892453732493)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 8486484176279750525014) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 87970996813846) (lf 16175194289) (lf 16175194289))) (node (node (lf 117658348617879) (lf 8412634115505134338072) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341803) (lf 1008926169741606964) (lf 4228341803) (lf 4228341803)) (node (lf 122610245001371) (lf 828744803935240200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 8781587012478017601562) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 900814488306286632) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 8855337977568157040698) (lf 47833655337027) (lf 47833655337027)) (node (lf 127558718603460) (lf 7453367386077380771848) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424567) (lf 130852890460196) (lf 3424567) (lf 3424567))) (node (node (lf 126456052433063) (lf 1080987063388209192) (lf 126456052433063) (lf 126456052433063)) (node (lf 128657491869899) (lf 136354475212896) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117024664621465828) (lf 111060070252556) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359079) (lf 130853695766576) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1613961) (lf 3391859) (lf 13960151120) (lf 1613961)) (node (lf 90068884532267569981440010) (lf 1035922479140732972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8265105225299742343240) (lf 5436465223) (lf 5436465223)) (node (lf 130857655943338) (lf 7674539170375017906196) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288604689) (lf 123153758814219) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 14227767348) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107586627) (lf 1035947769519194202) (lf 6107586627) (lf 6107586627)) (node (lf 135255098540210) (lf 1044936278686892054) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349897) (lf 774704901304713244) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705591) (lf 126452293746740) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 8560009900915381501960) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 8560172043696106668064) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1008906378532012072) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 125357748158536) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 108862791794726) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205143287027277830) (lf 3383707) (lf 8560199081786545356862) (lf 9740205143287027277830)) (node (lf 3020251149) (lf 116559775957036) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 1080973870188331080) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 909828289731313684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 8412490000317058220056) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1035937872303685684) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295793812) (lf 1080990362862747750) (lf 14295793812) (lf 14295793812)) (node (lf 16577650871) (lf 7453223280784909303834) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 8633895967397272535068) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570601027) (lf 125356540198966) (lf 5570601027) (lf 5570601027)) (node (lf 193520556818464) (lf 8191102041038283653128) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227941) (lf 93469494558756) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821472912) (lf 16107044904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 117661971955796) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 7453178237092054122508) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 114360618450986) (lf 3424597) (lf 3424597)))) (node (node (node (lf 81000834017453136398098442) (lf 12482723847) (lf 8781695121958818873412) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 8855355984270085161004) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 8043744303011894837332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 8781559987581718446100) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772373) (lf 126454038577176) (lf 116558702772373) (lf 116558702772373)) (node (lf 9076653869361651925142) (lf 1035944469373550644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 6272559592575707807752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040033) (lf 7453367395972985421850) (lf 2040033) (lf 2040033))) (node (node (lf 1946329101) (lf 8412670146501176623132) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 116560715481146) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 855785093397463048) (lf 7181459491) (lf 7181459491)) (node (lf 3326251) (lf 8560172045895129923620) (lf 3326251) (lf 3326251))) (node (node (lf 56627600613411) (lf 981901273039798312) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979639883) (lf 14362329174) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129453998121) (lf 93467883945996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 7305793455477668479024) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81605370723245044590002182) (lf 15704342539) (lf 8781695128555888640080) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1026915281496997932) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 8486511197877514797142) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 90170020102166) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 8855392002071987912728) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 8559964864919107715080) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260681) (lf 90170691190816) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1080958476085461032) (lf 4228112411) (lf 4228112411)) (node (lf 47834057990211) (lf 8265105217603160948794) (lf 47834057990211) (lf 47834057990211)) (node (lf 127558718357668) (lf 7453376393276635529224) (lf 127558718357668) (lf 127558718357668)) (node (lf 3309885) (lf 7674611237864660615206) (lf 3309885) (lf 3309885))) (node (node (lf 26940786663433) (lf 1080989262411497512) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 131956697071716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 114358605185036) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3539303) (lf 1071961177267748926) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1351829) (lf 3252619) (lf 15570763880) (lf 1351829)) (node (lf 129205167055019) (lf 94566456131628) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 7674566191972782178324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 6346382606463792283672) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 15301640244) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 8412490002516081475612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719070832476190) (lf 1117024657037197364) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025162959) (lf 7453223270889304653832) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424537) (lf 8560199065293870940192) (lf 3424537) (lf 3424537))) (node (node (lf 10625473221738958618640) (lf 981886979388424232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453641) (lf 136352864600136) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 81373255860236) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 8191291208715307974694) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490135177) (lf 3506559) (lf 127556100358206) (lf 13490135177)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 8855401037858544992332) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090855) (lf 1044936278552674324) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190509587) (lf 1053925882802372632) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 109959619084340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1117024657439916144) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 91269800181786) (lf 25233924214) (lf 25233924214))) (node (node (lf 119859250954395) (lf 109961632350236) (lf 119859250954395) (lf 119859250954395)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 7453250292487068925960) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 8191147092427720228900) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 954873077803057192) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 126458065109076) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243881) (lf 7453205258689818394636) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 130853293113386) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13758505101) (lf 13690830855) (lf 122059079008326) (lf 13758505101)) (node (lf 7449468971) (lf 8265123224305089069100) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 981901275455766612) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 127553281785876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84022336846697872777953286) (lf 10201579544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 116556688949300) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905995) (lf 7453151213295266594824) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 7674755346455666966554) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 8265105201110486532124) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369576645) (lf 125356808634426) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 8191264186018032074788) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 981902372551442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 128657491050586) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608659657) (lf 909828289194442764) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 108863462883376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1433759) (lf 109959619084299) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 963870381587218484) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 8634103164865969160278) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 91269531746326) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 8265123213309972791320) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 1053965465221333044) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 6493947543058389352456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 828759099197227040) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 109955995041832) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 8412724206189379584058) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 8191264170624869285896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 7453277330577507614758) (lf 3309887) (lf 3309887))) (node (node (lf 57727649128485) (lf 1080990361923141672) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495237412451287052) (lf 131956831289446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 8560289126291302236172) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 13154844740) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 1044943977549987910) (lf 286739)) (node (lf 10920940892388331929608) (lf 131949851967528) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912724033677) (lf 15704506474) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164155175485482) (lf 7231799298206673846292) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 116556688949259) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 12482723892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 1080981566769725526) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 828759098526138390) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094462613) (lf 774704900767809564) (lf 101715094462613) (lf 101715094462613)) (node (lf 483373) (lf 1053967664244621364) (lf 483373) (lf 483373)) (node (lf 53332690001951) (lf 8781343808202534502408) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 12349341728) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 125351036878888) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 9150639005135377612858) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 8560226073697495678984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 12349390886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3473785) (lf 107764890763326) (lf 188423)) (node (lf 128655344124075) (lf 8633895976193365557292) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448519) (lf 1026930674659786824) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897103) (lf 7453232284685629177876) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940553) (lf 774702701744554008) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 1032244) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1080987064327864416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 8191291199919214952470) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437673615379) (lf 1026906483658752028) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015844192430) (lf 8633913996089433210934) (lf 105015844192430) (lf 105015844192430)) (node (lf 8265145767599913156766) (lf 8781388844198808289288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 123705863954589) (lf 14227767336) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 8781695141208057757862) (lf 7231799293808627335180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 8781650069469870669862) (lf 3457357) (lf 3457357)))) (node (node (node (lf 352267) (lf 327691) (lf 114362363281476) (lf 352267)) (node (lf 96768634470564) (lf 11543756844) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843418185) (lf 9150593979034708475980) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994831) (lf 7674728321559367811092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1080976068271767604) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 7231754255613330292744) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339384) (lf 7674638252865355120666) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214830107) (lf 123155772080156) (lf 2214830107) (lf 2214830107)) (node (lf 55531042021443) (lf 1026920779055136822) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7231916385199915925512) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 999900283352629284) (lf 3457321) (lf 3457321))) (node (node (lf 55528894308389) (lf 954875276826345512) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044945627757707400) (lf 119861129461846) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454227529) (lf 90169349013516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391835) (lf 12349472816) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13758603405) (lf 14630469639) (lf 8560226109981379395658) (lf 13758603405)) (node (lf 11879702695) (lf 981879285223211052) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1080980467258097748) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 828750302432985110) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782161559) (lf 8855337958876459368472) (lf 118209782161559) (lf 118209782161559)) (node (lf 136351858475160) (lf 1080981565829988404) (lf 136351858475160) (lf 136351858475160)) (node (lf 1558295504352788506) (lf 5682272789415183171592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3482023) (lf 114359544709146) (lf 3482023) (lf 3482023))) (node (node (lf 87971467526284) (lf 8855464061865049227292) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026937276964864197) (lf 12483280954) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1603336999258325028) (lf 7453340364479616499720) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 8560226089090658467876) (lf 3522869) (lf 3522869))) (node (node (lf 15436464295) (lf 119855223881768) (lf 15436464295) (lf 15436464295)) (node (lf 128656686547147) (lf 126458870415456) (lf 128656686547147) (lf 128656686547147)) (node (lf 132506789388489) (lf 7674728317161321299980) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457381) (lf 8781587024572645507120) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1155209) (lf 3482023) (lf 999910180299456586) (lf 1155209)) (node (lf 90067113590792198824411146) (lf 981879282806980652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 9150503904843137646664) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 8559964871516177481748) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 119855223881739) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 1035930175722176564) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 909828289865531414) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1026906483658653724) (lf 88520954912905) (lf 88520954912905)) (node (lf 368669) (lf 1053968763756265524) (lf 368669) (lf 368669)) (node (lf 69825364451415) (lf 7453205256490795139080) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7453340377673756033056) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 8456142888) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865450695) (lf 117661166649416) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131407277777095) (lf 130851011411976) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 8560145025396877279270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 7674755366246876266558) (lf 40134926016521)) (node (lf 26941055131661) (lf 8486340038001930223660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1035937873914544200) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 7453277320681902964756) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7674638256168252833928) (lf 774702702281457688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 981894675969933364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295908500) (lf 1080989263351119972) (lf 14295908500) (lf 14295908500)) (node (lf 16712130743) (lf 7674566195271317061658) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 100066027552796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 117659958689846) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 8191102056431446442020) (lf 3211553) (lf 3211553))) (node (node (lf 725166411895472272) (lf 15301640232) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12101532530700077006856) (lf 131955086458956) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 999900283755282474) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9887652997286160605194) (lf 425995) (lf 127556503011396) (lf 9887652997286160605194)) (node (lf 1433647) (lf 900814491930394668) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9150666036628746534988) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913600174) (lf 111060607123476) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 981901273039798324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 8559919828922833928200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884563509310) (lf 12349292570) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1116992771602710582) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 96766150443016) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 104464611000356) (lf 3244331) (lf 3244331))) (node (node (lf 15369347237) (lf 1053954470104891432) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 128657222615126) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731139051561) (lf 8560036924712169029644) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 7453340386469849055280) (lf 3277151) (lf 3277151)))) (node (node (node (lf 139275) (lf 15301640203) (lf 130855843250256) (lf 139275)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8855419057754612645974) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 8560009908611962896406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117659959230615) (lf 8855355973274968883224) (lf 117659959230615) (lf 117659959230615)) (node (lf 3959775259) (lf 1026940568519524404) (lf 3959775259) (lf 3959775259)) (node (lf 120410684874907) (lf 7453160220494521352200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 130852219371546) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 981879282806915112) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 8855355991966666555450) (lf 56629748359235) (lf 56629748359235)) (node (lf 127558718603428) (lf 7674728314962298044424) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473719) (lf 8560289139485441769508) (lf 3473719) (lf 3473719))) (node (node (lf 26940786663461) (lf 123153758814248) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 15033417824) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 8191264172823892541452) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408231) (lf 909831590682116158) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1220749) (lf 3424627) (lf 1044949475108126800) (lf 1220749)) (node (lf 102816082665643) (lf 1053936877918650412) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 8412679177889687191624) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 84672327663636) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 125352782102539) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328720) (lf 14362001460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586579) (lf 1080983765792981082) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 7453340372176197894166) (lf 8523817079) (lf 8523817079))) (node (node (lf 6789122479188201341064) (lf 94568469331996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216672815) (lf 1080992560946430004) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 6125057697579801018376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7453376406470775062560) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 1035927976698888232) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 126457259802696) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 7231790286609372577804) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424585) (lf 8191246172719034187814) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 8781560010671462629438) (lf 9740205152083120300038)) (node (lf 3288703013) (lf 117659287601196) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 8412670172889455689804) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 936849887495585812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570256915) (lf 10200973336) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 1053952271081603124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1117019159881777254) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 90170288537626) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 126456051843126) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 8560036922513145774088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 828759099465662500) (lf 3309861) (lf 3309861))) (node (node (lf 1008894837687255184) (lf 16643981352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 128107132035271) (lf 119860995244116) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 7674539165976971395084) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473749) (lf 8191291210914331230250) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9887797121271134789642) (lf 12482723851) (lf 8781560015069509140550) (lf 9887797121271134789642)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 8265105231896812109908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 114359142055956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 128653061865496) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1053958868151468084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 6493920521460625080328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1974497) (lf 7674728324857902694426) (lf 1974497) (lf 1974497))) (node (node (lf 88521223397525) (lf 8486457122796149047324) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758963909) (lf 117660227125306) (lf 13758963909) (lf 13758963909)) (node (lf 15504023779) (lf 882806691161735176) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 108862657576996) (lf 3178801) (lf 3178801))) (node (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 123159932829786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 7453277316283856453644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 7674728336952530599984) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1302673) (lf 16107044875) (lf 127558247841886) (lf 1302673)) (node (lf 16040583343) (lf 9150638997438796218412) (lf 16040583343) (lf 16040583343)) (node (lf 132505178546321) (lf 8855446079352376918102) (lf 132505178546321) (lf 132505178546321)) (node (lf 16174948529) (lf 8560027923010472411158) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143619768341) (lf 8043744270026546003992) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 119855223881780) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 8781325793804024987656) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 8560027928508030550048) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 94566456066088) (lf 6375596059) (lf 6375596059)) (node (lf 56630151012419) (lf 8412679170193105797178) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 108860778528776) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 93469628776486) (lf 3162431) (lf 3162431))) (node (node (lf 57727649128487) (lf 1117018059967332392) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 136354743648356) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 122055186694156) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1613973) (lf 3375481) (lf 15973417070) (lf 1613973)) (node (lf 102266259734699) (lf 100067101294636) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 981894678385999944) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 87970862596116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 15435874356) (lf 3691421747) (lf 3691421747)) (node (lf 119861130461395) (lf 1026943868799320160) (lf 119861130461395) (lf 119861130461395)) (node (lf 8523800679) (lf 7453376400973216923670) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302635278472) (lf 8486276978811053899804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96114251522628260181950494) (lf 131949851967540) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025162911) (lf 7674584199774221926408) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490073) (lf 114359947362336) (lf 3490073) (lf 3490073))) (node (node (lf 87046200935750735069642768) (lf 1026922976333217832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 13422805064) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 6124994649384040972300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 8560226090190170095654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 8781695118660283990078) (lf 110511187435657)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 9150548943038434689100) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 1071957876316946452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801122323) (lf 1080947480969248792) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 5534653800828964536328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25233924200) (lf 7453250302382673575962) (lf 25233924200) (lf 25233924200))) (node (node (lf 119859250970779) (lf 112160655638556) (lf 119859250970779) (lf 119859250970779)) (node (lf 42336097181763) (lf 12214845494) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321377) (lf 7674611221371986198536) (lf 15101321377) (lf 15101321377)) (node (lf 3260711) (lf 8560081973902582349860) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1026930672914726952) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 128657088397396) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755017) (lf 7674566187574735667212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424599) (lf 8560289142783976652842) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 13690830859) (lf 127556637229126) (lf 95118293082253)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 8634103163766457532500) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138960) (lf 130851816718356) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84023517438318590189256710) (lf 7527172385566955733016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 981902372551442484) (lf 12416630936) (lf 12416630936)) (node (lf 52232909840411) (lf 7674512142180183867400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 111061009776666) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 8265123215508996046876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 126456320278586) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 12349145096) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 8560199067492894195748) (lf 3391797) (lf 3391797))) (node (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 131956025983066) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803303) (lf 936849886958714892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539297) (lf 7674755358550294872112) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 26941055115281) (lf 1008906378532012084) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906966672) (lf 1026938371241181270) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 828755799991205910) (lf 974899) (lf 974899))) (node (node (lf 1261025489527685140) (lf 981868290106933272) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 104466155454618) (lf 1080987063388209204) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034767) (lf 7231817306008113594376) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 7453277327278972731424) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 112155286732840) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8634085135074296856634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 8560199052099731406856) (lf 61029808365639) (lf 61029808365639)) (node (lf 3350935) (lf 96768163708966) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 1117019159478976552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920055308) (lf 136354877866086) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 5682272796012252938260) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 999906881764573252) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p37553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3612f8f8d1a023b14730809103ea05e43a080f91f63005c7094e8181ea0b7a19fc33f1f623e6415b8e811cc13ec619f9151067e3e647c6c25f02ea01147d982f1037a143610a874d105e1de48d5436b8a1a01d219fcf8d1f9e3b4c7d88d671d2e37940148253008a06f40fa809102e602d4117821122a61d3c3a687530aee207441787d10dc21bcc38387590e02003401b80750512014c19f836b088640948158529205d454675c8d011d8a36d475f802904be07d4021822f22a1477e3948214a3bb14ac2969189893a13da394d1890e513a06022825f056e3a246778e811b5207d404882f1037a08bc8628214a3b702ac23e477d8fa21df28eccf85056e3a3a8ebc1790e8147562828a58a3a711a42044723905a1c8a8e8c0b101ee03728e0c18b2381473e0e3909aa39b060404151cb81ca13528e4c38709a945968b28214a38f0c1c49b51c58b764362385c70b00e9469601491a4a38702b42138082a38302b48dfc4290105452e8a580528f131e2437751bd828206ba8ddc25922391e2e3c5879d905e1e72382c26501051b7601280750dba1c128dcc291010544e603a913901bd281e04f91b6940727f4501862d140d46de1338082a36b08540038128a36701ec14c47aba2ba1d3a22bc7ab08ad46c63828074a23f447c0ef48159062205434351af8cea0a628d6c02503e200ca8d5c2f1063546a68ae875aa25700941d2803488b314c422c4741804a46a43e8874103ba001c89551a9804a1bdc019477b90021dea8d3c2290525469605a8173008e0bc415b8129232a468e89d8726a25b003403a912d0dbd46863e88752a33f02042404787903a1e1a8cec66921511e4e3bf8792a3371df43e8872aa297452c03a51998e0e01d28afd15f0339465e08882e88dfb457437e5195816a03728c9c48f09fa138a8c8c4fd193d463e134832aa31b1224251420f808e083a8c5c30516c1462640087508e071ebc3bf8702a30f013c8c2c7530fa21c028c1c09f04860a4a3a3c80f0e8d445624491148dd31ba43dc518184ce07928bfc4830a6945f634b86baa2f720dc3e3c8310f8d45e689d874ea2ef14d424186bc90472094411470d8e1a01d28bac7c30fba20f23d9c8310f6543163a590c5050d45460de9151223945ce35085050d9d45c60c4832ea2df16cc84d4833906a20cc885516d8856020a8b5c4370a5545a60c682c501d5459e08a80a3035d459603a912d0e99458e416874aa2c3207439e515f8e62457640e86f2a2b700a40fa8032a2b31d3489f82888df720bc37d47578eae0a228abd08d0fc145562b291258d0e44943f05153808e00a40de914322a3084439d914f905e1d328a6c0292285452e382882d0df1452600791478022059236ec6dd0dde00da384c70900e9451603a837f0e121e3640e878c8e731ce48a1c1bd03bd450637d913f905e1d6289ec42501051d763ae8074a277207438b51398e2e2074384475d8e1642f406e46e38dc61d72389c82d0e2544de13982c303c944d64008728a24f449c39c513382e60372898c82d0e7144be41787248f1320b43c4512d905e1c1a88cc0950e5b067403a91190e591cfe03b82928e331c64400873ea257037401991298e26449e41686ee8e1f20bc3875125906a204a891c6e30e81448641b87f990621fe288fc74100ea1b8c386511d837a077288dc2870eaf01d43ab9119905a1c12849c27303cd203641d86610dcf1b9c406508fa11e1ae2194c69721250c9e194807d064d445e22785d121a91dc61a984ac8dd71bac3b85115894a444e3dc86bd0dd31ba441446ed8dda20ca888c0e705ad443e030840ea21b1a642df86b8a2171a5c367510990421d7e418875e8ddb1bb440f86bc8d4b1a941b984bea20f020429651058d2e1af2881c535090e1f5c880c7b5094943fe35186ce8ed320d43b450fd8a6643ee3d988310fa943e60678160a1ef126487ac0cf095d43ce24484a4a0b718941b9905aa1e3036c15d4817902e1a1a3dac8250f691c7e374871ea1df1ec43e2c8350f8943b63e28835103d43ae05482928dcb1b943b682baa1d312fc3d887bd906a1ef2873c22106011d864128760a1cb09c411050e38d52438606d84c0a1bf09bc10f50dd84da088286dc35f08111e161a8800d0f0a20b436d50d98d96197c86bc833106a201a86ac6b921a714cc241c823104a1f5a23cc47900f6120a868c4870945433e17f8303219b09bc11050cb885a0fb2864c9c71872173461b50c79b060e6c6bb50c5905a1d5a861c07700f614aa3bbc433031e1334293428b84aa0a2c18e8757105a1dda860c38b0d620e2285fc78f217b200438c50bb885a0e2285cc42f07d942de0518181021206ba85ac437010542ce344868f09a542c60c28526836f1aac36341b1836e01dc0d850af88521202856c299215701f40d950a981520a62853c26b0ca1135e21683e489a3135c34584d0a14b10a424080770a5514a621383b107151496294807f0a49428e0c2853d085214aa850c401213f10941f2509d884e0ee41c4509b8d76159484cc8210fc720c43f150978d261a2c0c3818905a911d61e984e688c3118423a8082a12b1a5c2d485ad0b5e186c849c6bb21231b34847c81f211b20d4419508b8d361af2844c68f0d1616a42d1908784ea0792842c69d0d79420e13681eca10313f483fc48f09c141f622283730751) (ReplayFast.packedGroup 6 0x11c11581bb051920d613b832c9033044440c47538e6a1d3a03ac07505623e643a98fcf1d8a3eac12d82f102ea06f410a87510ef60c6a418c6c5232d20be0a482d8905b1f6c29948258022479a3a9c7531f65205e244834909451d4e7cc8253102e01d415881bd0ea636d411782110e9e45840ee81ef03ea3ad40098d008ea706f412988250e9e1d448b0877b03ba07d43a98e791acd209610a821105e208bc6f248179fc2205c7d9481d860a032240dc541090120660ae8e2e902f3e640078075206206f412982b1102e07d468082f10ea608548a78778902f06f412982b10e9a1cec8a7821505e23b7a16cc0b310050b46168868d05b10dae0bd836a851b0944146481384b6461a407c04322952016014911e9007096c8da4459882e1162400c0a921591ff60b691d08fef09648a94037804a00da019c025006500e60128038806b009401a4129808a04a20eec02903b9014e021805280af010c02b4211808e0842095c045025504be022812e86ff00ac1bf404f8086013a1ecc04907b10df6015837c870300ac1c0412d808a04b20f0c02903c1077e01481de81c3009c07040df804e037a06ec02701b90f5e02483d680a3010c02840558086015210ac04704290f6e02483da8427011c10947f1904a205a3f2c8250fe11efe41287be8f2f20943cb476d904a1db238ec8250e391f7641287e48f4b20c43d2400d903a003239ac81d0e691c4640e87108f0320b48d846db905a1b6a3b3c7810ecd1d263c087488e431e0439047db8fba1f6a3e6c7dd0f991f0e3ee87c28f731f743dc47a98fba1ea23cdc7dd0f350cee407833a8fe7203c3fe47ed901e1fca3d3c80f0f4d1e6640787988fcf203c3f34759906a1d623e8c8350fed1f3e41a87ec8eff1dfc40247af8efe1eba370c7d10dc11e0e3e888028e6f1f4439b477590021f3a399c8010e651b7e41786de8d0f206c343477390321a1a3acc8130d0d0cee3c1833a86231dcc18846e18eea0c42006c6e100191b7e36f800c8db71b6c006447d811e009423e475385e205d412d831a8e9b00a48dd474b816a009c899473d82d61d2a398c18322cd1c1e08391688de709dc8b6407580ea40c219fc73103390a36862821080eb0cfc6eb828d00ea3f82286c181021603aa03ac2551c4e01d475c8d011b6a3afc75681f5008608bc0de8211227e478203ac50d00ea3eca23ed15f006501d60148175008a095417881bd0e7a0854075874f0e9a1d4c03b807f103a20bc3e886f30e0e1d643808ef9012201d423e8dcb1bd911f60fa8091005201146f6822f028a00dc029828907260fbc21e865508fa3c6277cc2551a1e47a46644dcb845e461a286c04504aa3dcc6978ef91b960bc4048850c9c4f3ecc0c08255008e389c75c8d011b6a06f411782110e9e20743798eff01ea03aa713c0471d1e060412a817505e2389c0de82150e9e207407580f5021645427c2ccdd02923322713c0471b96389c11780b30292084c39481289d1f060408280ea851b0a347f0474b808a02cc0a18128851b3ecc6eb833f1d1e0a347c2873d1a023ab43a58e13020e3b3239ec73d1c9e041c8064f8584aa34bc75c8ef9012205d417891ab1c4e041c7c2428d9f320a3476f474b812206f4023825501fa456c377882d0e960844115914380323ad2146c73d002e0a3239ec255008e06f417882150e9a20bc383874f103a1cf437986e102ea00a405991b50286343c04881f500ea450c0068037082215dc1b7839307163c5a146c255008e06f417882150e9a20bc3ac87070e9e207439e81750052337404881f500ea450c14684110aee19543138e550ca201f407551ab81fa050c392819c9d1f011c12a8dd7067e3e640de8e8f01ea042c8a8881d0e9e08541788ecca2a31bcc6ad8eff8122456a747c18101d538be04e81ae9baf0cfc8a88ec51efa3eac12f81bd001e375c7478eff028a46d405980111c5d454619f91ab1f66095402381bd1d1e003c8f18db51d5a08bc108874d105e1d648a891e0a3d3022c1178145230d478e12a81bd23c607bc00891e7002646d40598e22a3cf479c0a281431b31479e6de81491c35478e0de91e3045e08ac8f2c0131b89478e12a804705e208543a6882f0eb247846de808b230e05240088e1aa30f011c17891870429478612a8095050d46f610887530fa21c048de804ea3bf08bc1158dc4a36b011c0ba82f123be04a28d5c2551ee63ae402382f11d1e3be404a800f1b96143611781450a191c9602387330e5e200441787510e4a46d289fd13f0e993a3e0c0810901d514368c38212867f0cfc28690309cf3003c73c8de49d13004c7a64e7984a601140de822f04221d4c3e887010116013c0a4872b80223902286c72b1d8a3df47d58e89008a05d4178825f037a0adc286472b801e1cac7d98255008e06f473c8e611b520bc4045822f042a1d4c3e887011d1e46ac7348145009d46ae08a82dea32b0044709511d85be3c1273cc2b7037a011c01482551cf236d411782110e9e207439e911d22a307bc7c6c0131d6939e615b8179037a011c12a82f10a191cae12a8f731d7239e46e5804702ea0bc405a822f04261d4c3e8872b025205240088e268e7305d401482b723290cfe19f90308e2f00a401983910dde15dc4168738867f0cfc7cc436b8e9e1d3440e882f0e2e1c1c1b580de867f0cfc7c682b71d45)) (q (ReplayFast.packedGroup 6 0x47ec6b38cc9100646940598cef19ba060408291b0a3f720948fccf99037a003c6f28803016600446cc4b279fde06f440180b31c69209603a8f9904b206f40238029164e47e48fa88251ace0bc410a874f229e44ec8cc8739082233bc041818f1afa105c2118d791b0219bc8d551f9964e3e6412c81bd008e00a48fc8d6705e205d410a874f229e44ec8cc87390822473467751f99f3209640de80470052003c6f282f102ea08543a7914f2276466439c8411239a36a28fbc17502e63a5a593c1411f3209640de807504d62c9c4128d671a1e0bc40a1821519ba1d3c18086152276231439c8cef020e356a412c00f104947d60ba816b1e1d45960078d0f002e050c66e4b2784b206f40148b2700fa4562593c07d035e01d41358047164e47d40078d6722ca3602593d02f1af20bc485b811505a247641808b26a3eb011c6f28df322cb0bc40ba841922c947ce1f78050a3e31b5c14c4e138152384a8f7c53d036547b633a8480a3d719cc85451e98cea150440051e588321e028f1c1910649001e178825b0e46458c8ef8007042947860c191d0a3bf0bc40ba8128a3a309a48dec32b23770cb41538302a16b092c1494b278c2a2c9a3a9c191216907360dd82110ea607328d5c6510c9e156c30b515189321dc2891c63f01051bce0c686f2a23f09648a691230dee00e2397c6fb0e5d11f60a2847ca18b10dc862433b86761dca85ac27721690e3e21984cd071d44762ad85a880eb403403a8fe09d7f08d41464e2f846638ba709c54108f50a360438e26829b05240598087037a096488e803280eb053403a8f9904a60a3404a91511d7e36d40de822f04221d3c8ae911f1c261c1c73091ab1a0207d407d8032a357094c75f8db5037a465488fc095029e447a8a8cfb3037a094c8a851858f8a1f4c29951519bda02540a2911f845e389a146cf9904a6053403a828d1d7e36d475681bd045e022c0c182110e9e46848ae870122a234040fa8033006e014c88f80f5088e46ac0558edca2a3004c3988eb5028238ba146c28d1f6505360a68fe0a29702cc0a182ef0e51451e2138388903719c440d5143884e11ea40dc09d103505360a68fb29af7042c8b448198e9e0c9c89d82b10e9505367cc800f1af6206404e8f99001e01d40a691431a0246ec70987071cc203ec8c2801d1d69450e40c809d029a3e648a190ac9f633ec40195143802e451c8a14fb183ba1bba0a6c14d1d5920667cc800f1af63b7c40c8fb101ea3e648568017228700648a54fb181ea003c0a68d01230a450a40ccf99001e20646bdc1f51af520667cc800f103245446808fb1237706f412880fd236b3bfc377916322cf08b4108515190323e6403a90ad002e00648b4914b01fa03ec704514ba30a452c0a18e22a28f03f472748199f3206f4128800f00ea05346808ead030606bc40c81411c2645a473080f90162451a22bc78108ad431613b86509f9f104420b84191afa36040c88fce9ee70b14192428d9f3201d40a681ef03ea0a347b990c51a1d3dce0fa81ef037a3dcc7d5c0111af53dce1288f731bba38d4117808b0292389a7b9c2511ee608448d087011f56022c8f28cc89f574544009873122ce37127b9c22f23be004c6644f1b822206ba146c1f5215905367cc81bd04a20a340488f1b1ee636f4117821123421c040a64f739e360a347cc80751ee601e40c1809104a2077437c8ded045e05360a6804e83bb06f4898916303ba3eac10a4f739e360a340488f99037a094403a8f73236a03d40888ddd1d8b08bc76251b5830606f48d58dec9ee73c6c1468f99236a03d47b9822f1bd946d603a81831e360a347cc81bd235636648da82b10e9a448c37b8eff1bba03e41628da8a36b3e640de828d00ea060c8d58f1b05be37728d5c09104a2011c11791bca2cf05040274f1ba2ce3c6a394c1290e5208528b3c28d1f3201d48b391ab201946c60ae81aea35703d404e8183035e05748b48e4f01f23a8a8c3c43507154616048825104563be28b3c1bd04a23bfc377913122c6077410a82b122bf0bac193514b837a09447b9822b1c4602cc8a3ceff223b1bbc37891630e1e207410a4f73837a0944108874f22ba3bfa146cf99037a094403a828d01ea42b47b98dbd045e08443a7916103ba0ac488e4f7381ea451c0458cc91bba06f4128801323be08443a791611ee5451e07a81bd04a2452c664822f228d452e8af801304a2477c6ee914b1e85457e0de825100261cc48ef8141042246843808011009e366439a8dc49ee73dcc0ee514784221d3c8b081dd05620b7c6ad4735837a094411582110e9e1cd415681ca851b01d4146808b215a36f48a38cc8a2b70cc41bf5147811637748a38730a2b315040d951538a8206d2899c42707210a367cc81bd04a242b41468dbd1a1e08bc108874f2342458438081dd0562454c899911ca2a736f48f3804e851b06f40148251008e0a34664822f0fee08442bb874f234244ec8b0870103ba0ac48a88e8f19de05cc05a80df0e1a12dc1bd8411072235d28a8ccc91f0a013a8a5c14d1c5d372e2a3909a851b004c0de80471b960a341178dc4a267044c782511f84a2456410850c580263bca856c00f1af51c663a687190e953f3e13b80829f570ac417583249ee70ac416f4ef983763b161088eb98f5600ca73cc441033d38be0dd8e27809e375e8c282109b97) (q (ReplayFast.packedGroup 6 0x32e0038f9900ea032c04f80a9015a0414818412587460fdc01a86fd00a104168fa8259037a011c01482f1042a1d3c3a8914f1d72457489a8733233207c408291df016600d4092801d1de639e47ad41259c3639e4726410582ba479a065c0cb02ea40c2065c0071f32032c0fc81f104b206f40148075024a041481a8fef1bca04b478781451d7d04b609688311c8104b602380b302920a34114829b052619543348675010240dc81784190e1a1c243c1915d001a18ec01a836f0aee0e4c1c5902a820b01d47cc8007019607c40fc812504b206f4023802905e208543a78751229e46848ae91350e6646643808411020a04b40ae8035003a0d0a0aec01d1b8a0514779412da3ce477c05980351b32386c1c98051033e0fbc222852f08f63932082cf990052096402381bd05e208548a7919908221d3c89d87390ea21dec89a916122ba01d400380cb03e207e4092815d1d4606047478105035e0ac40a0831f03c204b42bb86370a2200d4041839306e209ac82b838f20d105760ae82f302ca049a179c47d1bb9049e0c0812682bb36a44178e08824b04947a69035029b090c339829a824b09640de804700520bc410a874f0ea2453c8ae913b226a1ccc8cc8739024a05340ae91df016600d417983430486460c14d826b0602185446281070ce640421a1c39308223bcc7af819f0a5e11048f68f5a8677063c07542f39c36388c729819f0486110414d86751c99057600c8f431de63d7c0a18e23020e0c0433988c5053209ac30a414d88220604041826b029a05048ef80b3006a0e4c0ae84111ca6395420c881b1c9905360c080191e86049e08581ae824b006473940cb800e3e6412c81bd008e00a40a680d7067605d48fa82f31bca00cc37786f12262458c37d870f0e9a085410882b1024a049c1198e8f00a21b6c7a68e4101960d0c010902485e705d412c81bd008e00a400b8e41016600cc37786f12262458c36d870f0e9a453410a85510d4e0bcc09280cb09161a1c37582ba867701d47cc8007029a09640de804700520dd475c821505e20bcc6f280330dde1bc437a91310f021bec38787330e9a453420882b10d4e0cec7208e8f1e1e0514028819f07de14bc21f902f08fe19bc33a90370af640d219dc72306750dd603a8f99000e05341ba83771e1e12547208717003a3d3238bc25904623be224ac259037a452a1bbc259037a011c0148181002e390405980330dde44c43c086db229a10441bb8083205609ac38b9037099a108c819437584b206f41ba433b8166052436d812b00a2032c2a88377092a0d0c19d447d905e38d20a6c259037a053474b837585e23ae410a414da3ee09643a082b7029a3c3c1ba847d1bc90dd612c91f70e820adc05a83750e6300647a6414d84b247dc3a082b71fde02d41ba8f4d056200646f2814d1c82044416f437584b21d0415b81bd008e00a48d686ef0e2644c43c086db01be453420884b706ea0dae2bb83912055001e7cc8075000e0dac68087311cc236f47664731814a09a439880a504d209640de804700520a4c14c82290422453c8cc84111d123b84769c19101053a2621184171dca19bc76e474b8306020a398c16d1d5a3b3439884ff00ca0a4a1b5c259037a0dac03b80a5013e02a46648d0f028a05ac3a58cef1ab61c1c4128cdd05d602cc394474b82d609a412c81bd016a1ca4175832a86d709640de836b0e96206667788191ab538be8a7841923312066383882519ba0bac10a8751226a1cf46bd8d0e8e97356c05a817304d209640de8819199235f468781450e9535f60c1823502823c6c7c24819816a05cc1348259037a35f43a5c72905d620643a54d7da2ca05cc1348259037a011c01482350282204c0c18fcf22b235e21b5cd7d06d536f608691689b0315642b64d7d809613fe134801321690dae12c81bd09fe0dac0078dbd02d600448f38d9901661ca41758ddd104b06341348f7290271c348d0874ba34e08421b5c259037a00a4392800f1b5202d41348047052608a4108874f22761d2c158801123ce1ca41b582eb23c637ba1b5c751226a02d41b5812a8e4b05ac0b98e6889ff13fc0078ddd021245a227fc4ff028208d40078da8846b060c1348259037a05cc05a872905d60c9415882350e9513fe398800f1bb908d638a8293229e08a410840079f3209640de8047005201d411a80a5013e02a40568d011ace343c66491f51af20bc40a28725042a001c0cf914f0df2466421f8050846b3e6412c82351da6340427f8ead001e36d4409814f232913fe12c84ff0282003c6da88139c5e3e3227fc00f1b6a13fc85b8e6089ff0adc0bc919504b206f405880dd0e2a453c10882331f1908d67cc81bd00ea13fc6be8d81104a359c11a88129b03012c0a291e70022343a6bec259037a011c0148777104a359c1788175105e204c8d2821519ba08a4677874f0ea2453c74791610ef6466415881e1063e18dc6c08d7584d60a4a412c2591c5e3a240de882f002600447114777809609640de814102921cac6b38f8505e208543a7913b0e7233bc0c08105035d1cae3958259037a0bc410a874f22761ce485b80111c1113fe7cc8259037a011c0148075104a46c48fa91f91ace343c17891a50e4a0854677819f0ea2453c2979135233204b420884db09fe35f40c78777010635d413584211b0146c64128f99037a) (ReplayFast.packedGroup 6 0x3c3e2438f0e9e3b1f8c2b24f1b8a8e455278cc50522e63c5e29a8f138fb620f2787d173094a3c163da88389df3173435c4ef38d2e4452772c49d09e53b8e30f86cc9dc30d4c25a4edf895a3b6e347856c9dab126c3b84ecd84de0cb2762c49b09593afe21b86509d73028423f4eb58ac63ab63ee87fa9d3f140429a4e97893612ba744c7b30fc6158c34084a289d3143c2744e79890e1ecc2514e73893612ca734c5e70ad91d36035874c9cab01ac729c13502c9390630d86ca9c6b0d7c2594e2f8f4a1f52713c6b505a9343e68786029c47141429a4e1b86b212d2709c7f30c0938263478df18ade37b6010856c9b8b12642574dbd89f6442a6bec35f0ae535ee10d83028c07187c3014d678ab218426adc3e109e1343e3e887a2964f1ecc28287d50a65231619e84ac90631ad407384d2905f04d427948258a02139240dc8290d79206624491010f91204e137832a9007208435e47ab81a612ca3c4c43b0a651dde25284a301720cf43a6c167081e1d060ca843b0a711cfe24d84f08e73012402386028e630a3c8dc472f835a069c041472b891e13a2392c21b0c251c8e2ac856e8e33086c17e47178f4e1f2a389c04900860fea2cdc049008e11922a8c6b909ff208c3fd43fb88920fea24ad19308fb1f2441186bc88cb1524302443f8912139a21ec26f05f245c218fc09d010506760ce872f009d0bc6178831e882302ac8f7438f84020cdc1cf837f0f1200da1bcc185015646fa1bbc09104020e9401b436f8ab618421b5c5210687127427842ef830e04e211ac259037a46d20eec09103ea09640de8ec4839b127428c84f0833f09640de8e26824f06040da4105830606d203ac5950b361a52039c00f02bd00e689381de800f3ecc76f8007033e021c6f68017007101be8ec8fee8073001c0cf808f1f3201d4093803903e207e48f08ef3020a3c7201cc093011e01bc0388073039a386c78c80b304d20bcc78e82ef007208d43778e69031a0772177c3a500363c4a11ac1bd005200e488f86ef0aee1c4c36d81dd01be01fc25b837907223c5a0e6c09300e602140e6900b04d2060c8e1807303ba1bbc01c90010732006c7fc41cd84d2060c0ee86ef1af600e483282350282073211ac2690306470c11a8e9f0732006c74d41cd84d2060c0d9829908ca020a093c007033e024c0478f99037a01bc0398029024e3c3c70d8f1905e202cc10a874f22ba458400680191de607c401c914d07260dbc2bb83751e2d049e0cf8f99000e01cc0428075039a07c40fc812700323d0a093c2ef0166049c7a681052069049e0de82f1042a1d3c89d87391006050400c81271ce50bbe71181051ca50736003819f012601bc03980851f3201d41a181cd1c6a02cc7f781bd00520bc410a874f22ba45840068039229a0e4c1b7857706ea40020e6c08500e6024c1a181cd0302042c8a941cd810a01cc049834300de0bbc05983771d2e1cc4037807100e6021400d9025039a40d433a91e900ca0a6a0e6c1bd00520e942b08039039a1bbc114871322621b6c14980df229a0cc404084b706d50dde0de802905e208543a7915d2276458400680390e7245341c9836f0aee3a7c1bac42707150bbe72082ef1c110d0e0de902f1c9a0bc4059821510061d3c0a0913b0e723a84093900a833f001c7cc819f1a0202140078db5011a022476e8ead1d9a004c08a80411d6a0ee41df82331db63b8c2be81f30fed067e00380851f3201d40cf8343215a004466480891a1e356c3838d7d19dd0dc624c84ac868706f40398085215a0d0c7c28cc90112343c11a88188687021427f42d985620c9a0d7c7f10f9213820cfcfab1f3206f40038073010a0d0c0d7819f001e0b6405988031bca022478742d99c3602246cc419f9f32001c042807306862c9c7cc81bd00ea001c0428073068606bc0078165033d06be6b382d919b9067e0428115008206f4039819f06e206bc0d8882f011a01f4817847305310d0e1ba91e7001e0d0a1bac1410eee0dc46ee800f1ab50dc60de812706ea003c6f283711b510dd60de8d6719de0dc6178873922f208521a1ccdd0286343a177c2b70e31067e3958cdc829b09a4875412d89121382082c09f0299032e03e873e800f3ecc7cc802900ea011c0de8259000e032c134812d033e07c40fc8eb51dc63b341778ead05e63b7408280350dde458c10a821105d608a441282950cd23984772816d23c90bce05691ae85df02a485482930cea08a408282110f5600d20cfc0330dde06f412c9163042208a4134873f03b904b6134812d02d6067c0fc82ef202247ac78242ef825a05a413482ef0e4a0b1419642ef825a05cc6bd8ea2833f04b40b4826904b23ec2096c259037a00a4096819f03e207e41778ddd1e86404417980a9015a3c148058145024a00847fc42f384d2011c4098269053219d4334900b0832404a177c2ef00ee4742177c269008e0a4c14c822904221d3c8a791a122ba4664380841105de014c146803507de10f40a0814907260bcc0a28f190cea3c72179c183035e04447098e4c85df37c433a86691bd610646f9419f837a096475c82ef042905d60c68082825b04b43778259037a458c1088229013e05761348292825b09a48d68033013e09640de8047005207e48c1829305323d7c11486750cd208447ad8e2f1ec1032e0658ede820b3b741d180211da9)))) (q (q (ReplayFast.packedGroup 6 0x10c66a8ce504ba17f420f83d92066002c045821519ae0bac197404d830610cc37783ef009a33741f983f519be336c05bc53d076211ea026c0b502e6010c777814905d60c94127827304d2013469d8d3d01160f3c819404d81be1c5437d914f008601340279033045e0f3c6a5404d809a022c6a58d2907a606f410840258d1a1a4c08584d50562060c26984330e021bbc08886db046a012c16c811501ea00940ee8339016e3a34109c269065902de742808705621a4c34684d3106a1354219829d062602dc1398212816f08bc12880870822384470081f5016d104604381490dea3682109c6930d1a1b6c41a84d5064a0bac1098e0c86730ac43808235004a060c349868d0216134c26a81110db6012c16c832d0562060c41a84330dde042c088829d0626093c13982690672428c745433981ea0ce430c84108673382c74183391cf5186621981ab0a55077608586db1cc5009611a808703061a34349810b09aa134c21987010dde0ac436d8835022203d401281dd0b02093c13982690c321bdc3718ec31d9118660198ec903ea3af20eec2b101ea0444349868d0216134c26a8701046a00943488183106a10cc37786db00960b64343861903b91bd637e804e83bb060c41a84111dba3b04776832d0bfa09cc1348ebb03ba3b1a30cc04b066b04440b242d98306339a012c087004a010c0c184330dde20d434884b702e602d406f8715217a44bc37d86f5197e00d426d83930d0e0b6419a8619065a093c134870b1fbe107c7f34619866a021c05a817301be1c5437d80430e6a3bbc0a482eb00a20c941f982691fc10cd605a817300860cd430c87359c9e38b472f825d19a1186604380b502e6037c85e86f5006607d438a86fb1dde0524175804f064a08bc1398f76866b021c05a817301be42f437a803303ea1c5437d83351dde0524175804f064a08bc1398f74866b44dc71442d9810e104429e847b028247ca11ac68d0d26042c26a84d30562045407a84b7066a08d40228173016a037c38a912f05b232fc26d86190e6a03d40c18433063e093c668826901be42f437a8cc11dfe428c7f14cd18126104c8194cc1830610cc18f826904e6093c07a88351efe3e8c048841f20651cd630c868d0d26042c26a82b109a61c0411a833502e602d407a84b701be1c548978cbf09b6045416c8691030620d421986ef0d0e0c7c134827301ea02d40b980df217a1bd400c90a30e6a3bfc7cc47359efa3ce47ef80932359186615881830d261a3408584d3106a135421987010dde1a4411a833502e602d407a84b701be1c548978cbf09b61a1c30c811505b20c7c1348273049e453c89d87351a9634f469781bd064e0bac10780190456347265fd15f025d1cd60c18433063e09a4139824f02e6011401386ef056220d408a87351a5234ec6a981bd0bfa084418382148e6b060c219831f04e6093c3778835022a1cd43848099214634c469f8d89037a17f4108827f13651cd60c184330dde20d420f83d51a82409400c8d268ddf09bc04142d981ea12dc05a8173008a0b640a0915f02511a1e30990ca85b312dc0c1883508220cb4127827304d2376406f90bd0dea0b646688ccb013240da16cceff1b9908d615886930d1a042c269870109aa044408a823504e6079211ac2d905ea0ac40c186db106a03d43778ce7046a09a434346ef85ea060c36d883508661a443098cee846b36c46d98cc11b7636bc81a82348db70bdc1934687856216060c1832c866b060c349868d0216134c38084d508660cd42c08da304d2020a2c0c68d0d26042c26a84d30866060c18f82691d190cd60c186930d1a042c269870109aa10cc088811501ea1d2c127827304de1a1c7008d951c06334c0fa8091066a14fc0d943358562060c41a8e1108660a7418981591bfe02de01986f1008e06f401480330dde44c48a685770d4e16042bd82bb1c1e1dac40a80b70dbe0cd41c583b31c0d1a1e15887010e6a0c9a19cc02503ea3bfc0de86ef22c644c48a686a705761bac8b380470bee153c8658ea30bfa399434380b306721b6a39ac183106a0bdc17a82eb0d1a1a4c08584d509a610cc088811501ea060c3a5824f04e632fc74280f519ee00646cf874f22ba36846758ce903de1cd26d0ceff1cf9367e10a9025037a39c267bc68d0d26135426984330bee33be677853f23b933be21990cb07ce146403381b2997f32fc6d68da11b3e3bfc0de86ef22c608542fb85fd1b52432c673c51902ca06ca380c183056201e4196421384a208bc67782130e9e46848ae87011f26013c0a48ce699df08bc2fb90cb1cc233dc2fe8cee9cc33e4c37886fb00a6013c1f981491cc140de20c9032a06b17dc2fe90cb1b6940ce01391389ddf02c40a4812982e604a48d180de9d873bbc761865b045e0a240fa91371d793e4e77f803500660e8c0fd81e51e5a00847c9502f8d661a52815c251050e44fc107502584a206ec1158210a02710842bc837ea02345041445001830e03ca7f7c42d07153f3e17c90de9f6718047d8c3131f57082c17e4b1d8f9a20f43e587f30c3e17fc33d86ca85370cac17b91bc852b0a6c03c8294931b01ac0b34987963a261c4c685c91615261e2e985c5130d2c7658e898b0b9a2c22197c269065d3e367af85050f6242343654f73832a14d27b0c5470ac93d7e24384a49eb7161c7a6c7cf0fc1) (ReplayFast.packedGroup 6 0x9c4041515d889214ca8acc30510ad4556185884aa2a71e7c8a7c6e92115453609a90b4a2970a9c1694cd5838e33528a0c7dd0ac944fe3d48810a27316dc0e28f60a26f099c0f551338fc61d12898c4ff0d7944be34885a8a257199405b86bea25302840365127886e447e0c8852a83c306f40f05109860a22da758c34f046936e624384c28e6b36e439a8eb099e333c46af5101815a02a42a14c2f985230bc30e8c329853189430f8c28a18f1acc2ab85a28f1b1e3486350f1814a0a627bbcd8d0f1b3ddc3c649bb869e0d344dd50bd8ad242de6a58660a16b126c279508f8d2e423c36550ad8b1e461a37ac0870dea00ca851c42f09da14aa487c90f214624540e3891ca147070c0e28926921f241c48781c9121141ee05491f1036919360c6832c8c97192c040864ca0d3086c12350658c4a1b3441c876d0fca0ae434185869eb7151c7b086251eb504be8d1812e9cc71a642a38e630d7540d681a8828a0c3121425150578dda1b2a81bc4ed02751b6e10791a10db5053e0a7819d811206726dcc14f028636e281ac7db0a714096243881b8d3612fc3e1881a9fef1ad416d4fe78d1e12ca7f0c35f1f4d3f7e05b865e9f4f155c2b64fa3904e1afa7ccc6250b093e5e34684d89f270e7480a4f85a0820e9482f4f7d87320e7c8274f77873a0e7c8364f75879e45f2665cd7907ea332a3c7c13507ad1e3682c83a720bd1c2635c8759103d00063c7878d217a1c2400080de9e73155c2b74d518d1e1a2426a4d379aa234da795c79b105119d62fa85f30aae15ca2d5c1f103f63e6c33a8f7e8b4f16ac34485a69dff0e647fd4ef58d7e3bbe37490d09c1b03ec7064e35893238d2776c6970d953b761f086109d9301ac2074ec78fb614d2761cebb1ab13b060ca81169d7b151c2b14ebb873a0e8c7fb4ea981b63aa2751c0c50955381614f8e049ceb07bc0f88d4e851346a41444e679cea348407d8ef49c0b151c7b086a7224933c667880fb01fa3812678ce1901f2399a66fccf101ee337a74ece9d1f4a3e5c2bc8fa69d3b3a74830857b20c53a762be858320f53a2e41686ce9d0f1b2c416c82d107935460f78d509d0b04d40b04805900a438a705c0fb01fa382a68fcf2b03f2347a741c0311a1939ee0fa81f11e6d39c60f88d8699cb155c2d448058f7a1f4a3cfc0c51ebd183e306860f0b451e1e11383d7854e0bfa1a8c41307e20f5c1a887870f3d1fde2c981e68f43191c2ad85a287b30f6431d87830f4103860b980b501c1078612c81e08eff05e4070475587ba0daa13fc0490bfa06f413f880503be1fdc3a182830efe18ea13fc27f04221d548a7877f23320a1431d427f850209fc672863a9ccb0d9400e85728c1310c430483e692ab1fcc3e548a19cca39c445080c512a939c606080c711e1399645c892701862b4a731c8210fc6158a730c6990d71397e24c8e4f8d6a1a52716c3c722660f2a3ddc34d09561edc3dd87e70ece159c714c683055d38461a68e078a92158a701c6b509a5380624e84f11fde13626ffc34b0b96158a33fc5c50cfe1f9c2b2867b0d061aec88482ae8cff1d8c41382af0cfe1aea6ecc1830ddd37362808dcd0d0219f46ebc5ff22421b2a6e6c501163a367a6e0c1c7055e1d8c3b287e70f72159434084a49b77171c6dbc34d1d11128634084a10acd36ce40486649b5f0f842064d1d8aae34726d6c7a90fd136ae35a84ce9b4f0f7c2054da38c3e36862a48eb50bfd367e28084e09b2f18742a785fe9b2b01ac1244d8984f619826a9c1bf0ac9352e3ee880a9a83075c7c44d3f81720aba69ec33d096100e601c80369a773a1c7bc82b71f8134be3d887bd098134762ee856c9a0f07142b44d01888e197a67eccfd1b560fc46d34cfd87e60fd474e4cfba11a1b3267cc7b9094533de1e9908099df186c3664ceb8b9a426a674c7e70ec5339e35891c899cb1e0c3864cdd862a0ca266dc5490ac9335e1e985fe99ab17242b24cd387a61382660c6a921e132fe1e9860493af1d9c3dd49c7893613da4dec69d13791b963728838937b0aec419c6bd10571bac415481d9052421237ec50109c500d601a86fd00a51e760a781431b6d1e2e3f888388e6b05246e0471584da079a387d12b22520372380c26703cd1bee4eb89c7069626f2371c7c70faa14d236dc04704a21c321edc52d00ee11fa1c0c41b066e0e043c583da8d0f02b423f41cb83e206e40e546198d3e1b322c0c0a90e9511ee0c2808288233ff41d19014879f20cc40f43398a92426a197c5c50ad20c9684c86ba85b3127441742358a92159a10ac69d0d7108361f983f11b2d013602682e683bb198405bc6e7104d01360c1804c80af45ec271404d8daa06d2012c0f91d19001e158800705bd002e03c81b4800f1a44346869303060ac408a81110216134c26a84330e0220d436d86ef046a012c16c8687004a001c6808cfb1a0e09742fe800b0b0209cc1348cf919fa06f4045822f1bae014a005c43307de0fcc1fa8d03016e33fa003c0f5022a044408586930d1a134c26a87010562060c41a86db046a012c16c869108661bbc343802519e612dc0b980b501be1c548978cbf02e602d406f87150df6012c0c184330dde0ac441a804d0016337469e8f851dde015c175820d064a09cc003400b82e602d406f87150e1e0ac40058eef02922072005c173016a037c38a879d229e)) (q (ReplayFast.packedGroup 6 0x197a0a5d21924822ac457d8aff124a2bb42a7860709121fec3ff87f90f6a1f943e6880906a2139c32f814b072a129a920d219242e180c6e687f9155e2024227865ea42f2bcc90b8b10a0c717a41e04b178a1e418a587cafd162e2c6c56b8af1161e140490a917b247f1a7c31286caa47b2b3c91dcad91b9a2b4291cc54919a9485e90a89550c0d25862a48605061a1ffc90b8960a46f465433081ef0b0d48d635684cea46702b414c523195362a9c551922f9b9a2a62916c32305a948ae35585a2a453300c3128bfaa44f46bc55052259b9a488e1868944a4430c344a7506386e6418a90fc30d12a548764c58dcd130530ae30f862d1855486e0eb82bc98ab14042828c54a433187c3168b109fa33fa47f686c91fa1101645e84052409485e3e692158912367a909ca99152a2a6c5528aa71c2712246cf86971c2538de25184bf072a14ca202c43108be01fc03d86d7080a06cc71b4f7789123ddc21f52118b9a24328e8caf115fa2c6c877c4891b3e3dde87784a29c6f08fc207833d0da6432c10583cd02760d8c00f8357002a3ddc33991af1c6e470c18991e523a20c3441b894512a2254c280910a9c6f085c10583cd05fe1e1c346869105c2168c8e191e51c6e0c348e88951121a252c41085cd1cc13dde3398a910f1b1e347bb4405880a01a42074c758a1e31d2907c34d241b3a24410520b818e031444f52098a023dd2202c40523d1481e1868948a40b22f41f651f5861a24ba71bc949018e38da8f5c549239f17348e750ed8ce2103a208c4111abd40d63e287d29c2743b435d4b878f8a10fa5c0ca99153a10fc4cfc5491c261f2a45ec8bd206a01ac5c0899f04160f348f5824d037e073c8c5830516ce2d8c4cc8b8716b947ae5c08b82a0b7444c2555035933e2e040358aa11706093410583cd037e073c5538aa312f62a745c3c6030a9217245594b8384ca089a5c0c06b07ba04d472a816316ff13cc34982ff0b022df600e824c96d72a541828b54956f01f40da499f87ba47ac035820b079a089c132824d037e00740e780211d9211a4236843b131a0654369905b16fe0c144cf8b6713322adc5b2499f96fa2e0c4cf8b6b0bae14e424186be96ff3b2421d898d032a0c145c48b8116fe2e1c4d08697206a3be255bc5cd156d47ae035813502c613cc34991eb1bb20bfa1e7c3cf0d7922f645e91f48c0f153c3168606a407187c2e2908ea3eb47d449b91f5234548062d685a50bc60e22618c7b9105245f2614cc29186147de84691f0a3eb13cc349868f1dca0bfc18991f523ee1b5c36a91af22020c344a4895312a2253c2e291ff8c3e0ca28fbc20b23ee0c344a683cd128e0c4c4a9894f128645cc8908602a3fb008420751fb88d646928fbc3130da60c344a8894712a6250c376c6970dda45ca8fac4f30d260bfc1898ee504160f348fb91f50daa2a845538aa30c06187c3f9883b0d9a1a5c3508ae8a3eb0c4c8fa51f990761b328fbc4f30d260bfc1898ee50dae47d68e18aa71e332a6c4918a971e1e054478c510186c638fe0e78572917b22f488091c89c7738cc71f86c91c7547ce411917ca2030f748d8846f00c6103c0109101049947ae03191eaa3e3189430c51ef82fe020a45ec8bd23cd47b61b1840ea3d711c4148840f23d3008412651e7953647961868946917b01a445e51b58d2e18b42a791310c0d22f645e91c8960f20848be48bda36a0f7445e91b1015a073c1264b0589fe398245ec8bd23852ade2a491e295673ab42b248bda36a0f3445e8ab3156e46bc582830d129e254c4a485c7069a368a582c30d12792ade8da83dd08d646c2559c3dd08e246c245ec13705f646d427783dd04160f348d880ad0156029c2358471049a06fc00e88bd130e47942a2867b0d2a2adc2a7854915662c245858b05161a445c358850515c52ade5838b17156e2c641a6832ea3cb479430287fb10461f7435f85651615479658d8b071632478e34b909a917b478c2a286950d861ab435786ab01e6045c67888bd0a9e22ea8f1caa10c0a1fec3ee8a91153a0d3411a51b5a36a47228f0c2650531476641086b8a3a31ecc3fc84a30d0218128e4c937234546e60cc88d29c6f38dc70c85311c7546d68e1840f06c6103c1ee83cd234a00848d8824d04f60a448dc820b236a2a842a48a9ca3872a548dfc30d128146e6186894f127a25246dd85c7089e36ca8dacaa10c0a1fe44048a9115462a742e3844f0cc946961ab840ea0b72a4454e8aa50b964692572c26d044d2a2e58d8b17156e2c3c572844f20b524ee545830d060a24ea545ca8b0612249249cc305061a24e28d8c217026e020a49bc30d060a24da8d7c30d129946b6138864e950b1a5c34e8a84a3532a948d291a78b9a25ea8d2caa515422a74553917d0a9213fc30251a392460c245434f9982fe06ca1ecc41f07b10e3e20d838e9eb716c47ad4e638b66398a1a8c69f1f310cce1998350a34312744184f8d8b8235027c2c6a11f190f6e21483da85e3096c1784db98d3636e27becf7d1f09373630f8dcc8b0309a42c04129816a04a2274c48f09d10496046812488b3025c22c50a38316428a81bc18b206d4676135919ca32b16c47b050e5832220d23fec0270ff9182e30590e4a30709b410f5165803645928bcc08107cd45c609a84f4a2d304d48b3c4f30d260c0a8b2c0171ce60faa8b1c43722bf) (q (ReplayFast.packedGroup 6 0x4a960e38f60a547128425152a1884a0f9a0aac7a50f6605523d4d28d2522470c3d4820b251a4a441e69227061a252449f84650ff61f74758929f838e243294ec34f21a11ea61e6928d2522082c8e18a93153a248c550834f08ca1fec3ff87b50f520556255815507f94a6e35885a2a53317344845297885a0f9a94ac69305fd4a4e1e0801507914a4609a83e70dae01ec03f806502ca058c06681b4a37704ec8dd4f97a52206240c68f9706054a4617e83010d1a061c26c5271854e0c8c17e4405a51a49c40a5928d25220c0418182a7080a0cb2948d28d02754a3e17e818902754a360a583dd22ce04dc398928b80d20922944c401084a12b424d83eca50f4a0c764528590421f1c8405283884a12024f8c5d70b7e27c293ec6b10b59468e8d1927ca5030d7c256527f8a1e138293ec36100d249ee1f68425081d49e60e389a2a37346e44a4527786c201a41f6845f081d49d603f832c890714d424186b8a4e71414635527180fe0fb28d1c49b2362468a936d26d152146c61b087aaa347468c24d84f3236224da8d1c49b09e646c48d1526f8ff61f74703526d860a2d42935c44f0a7146c61ee91b08ceb19d42ba51b1893646c40318361081e12cc0568b7ca43b1adc36c5131860a2d8a5c1cb8304993be61378ef383120caa651c489161f01ac45ed2610d7d154658f8b03162a2af44c7861d1b2e2c3c651414b917a052c2a84e8f860a2d6a5b2c30516c9267e1828b668f0f0c145ac474d9cc22c520a5c14b117a082c1e68787133e3a3c3a68ef317822f1430187fb104645f42dc85d1177a49345c64ef397822eec7798bc49d1f267c1e6874d17822f0c5db8bc50daa37345dc474da4ce267c3a6820b079a3a3c77c91310c0611945fa4e8f97be2f645f185490c061fec3ee8cd51355328e22785d50cbd327614f82ae933f267c5df4ad386aa3b224cfc74d15a6085c03583cd17ba32745f48c070d2e44544cf88d6993b49746034afb88d6020a4cfc06b0356058c4cf854295a72f745df83cd15a62fa436a8c0495a712245698c068f0f22f40a582172196082c1e6926715f6328c64e921d24d62eec035820b0a9218143ff87f30f9a20ec3c386d717711e1e2808d9f104a4204776910b090a048c5da862d062605940b18bbd0f0e1ac474784d8a4d71a5c03583cd24cb12249355115818a445290ecbc5079a3be4898c6050a922fe264ec6d3181a2f0c1e68ef908ca1b4c1e68cad0dae3272656c48915a5328e9338ca317c61a5c10583cd17b21524652d1310c09328e3698be095f722f40a58bdd177e499c36b8afa9613048c21f4afb891201ac1e68afb24da01ac6568ca524c21afc2e68a0495f7122436983cd194632ec569c5011b3e1f243e387b50faa14d42528195017226323a6d2670e99267e212846f24b51d3610583cd0e9a2a8457d921d16121fe477c880915a62b6456e8adb0b8a267a584c6050a922c343018b08a43b2bbc57a8af315ee3bce2e28603133e2c3e3e8880695f70f3436a8b0f1de63be4302854915f22bec5844ef9891201ac1e687fb0ffe1ed43e6843f0246059405c84a9067a4992779caef15e62bdc57686030ff220244cf85c92439267e30f8da30cbe0cf421d8ec88eef0694041474d84161d3454a86d70da601ac1e68ef90912267c3bb925d15f2152430287ff0f9a10fc091816501723bca3bbcb0d1606152430287fb0ffe1ed43bb499f96162c844cf8b009df31b4c1e68aef15ea2bdc2a486970c0a1fec4118ef913051d36578874d15ad49b634b926b8d7a20843d987c7094a10fc05c812302c949a633d86b8a4cf0d8c932cec924c710941f65261904220a43d987778fb61dda92fc0ab02c5497624492150f921f1c3da87d50eed491e90a850123a31f3441e86ca8e9b0f3436b8b1b15fa474490a9247067a1f1c05c87d50e99496e09880828297052c8e452598876197a92bc6b1099d1c262a786990e1147e63dc87e8a35f09c41134551844e101604083ec829722f410583cd080a052c2a891af23852c3e5678b0f15ad46be831925523f246bc90f86030d2e44c2921c69708fb11f490a51f9a4aa2a8455386030d2e1fec41187b5153212248fc8a9f0aae490a92ad221154947ce2dc923f23e620e2929c0e709a149462dc8e60a4631a3c34484cea3f31a7c316860724621fcc18991f8a46312242a7869f0c0e1fec3ff87f10f9a0a74918843ea49f174435c524d86aa3472921c6b9094616bc91ec33d0ad948ee0c3813aa45f1a142525225815612025c0c0d709a115460a58405117a082c1e6922720c62e04910830d243e15444a45221861a25425c0d1c3154e180c30f87fb0fe620ec55286970d9a0c4c5c052058b8a19825c0ca9d15322e042a484890246490a831d22115452c3e91d8adc8aa3171430186970aa12bee5778dcd1619267e4cf921492c3208435f414b880a22f4865820b079a481421284310daa25844b39063161e492c0a591c312ce2bec8f25217867a12a257dd22517be48543e587f30c0e2ff20a5d23d02962bec9179216a497487c5534b0fa196259c36a83cd235e2c3a831c35520c54926189923182460bfa4b3c5db0aae48aa4b0c6d504160f34913923123ca470c90f922512c20c344b34afb95622bec2dd8afea48f206490a4fa78bb63e9a922c1230626490e3f8829d05fd49063fc84a79012) (ReplayFast.packedGroup 6 0x52c67592770296254494492ef80ce498e1b0840e960b056c259495192a233ac58283eaa18f11142994b05a18e052c675927724c62c1419e83530a92473c96892ed8b96268a582cb0524c71a5c1fe4b05a1960f341fe8b0524c611a497485e10781498e2a4926325d70c2c5185263a2f2498a974c30b147d498e2e5909a92df07244b750c78dae052c675927725220f3493190c707fa2bbc585850106164a1451f52e7854e397a972c50f18e54b8e34882fca5c307144c752df893612b496ec01f1d2d4b6e2ab85d90ad933ae0a5849b19d60d9425651a38d621a528b2c1c313d133ae675814b229a2bc4675814b229a2542675cceb0296453492a4ceba2ca052c24d84f3026e45348d192db19d54886153832105f933ae1ee8aa7153a1cc434b8549048e06fc675897aa2cb052c8a69165244245940a5914d25b7487c34b92070a920c348e7890ca3530d6c256516582960f3454e916525b2092c10591a8a5b3126c96ac021003a12ca924c5010f9220e44128155a492442a0a5c14b02aa2efa959c62d1f5e448430c41558da6052c0aa83cd25661b5c5db8bc51772140493190c7250a2ef2863d0cb218e4b3621883eca5671b5c0a592b302aa0fac9668bb7178a2f0c5dc86970a024b5421d8469171a172c96bd0d322f94b560a591c3061628d4764833d134e1734968c3251c0d4b360a58bba960b3ebc2d98b04a567052c54a52859f5e44849094cf999f2381a933c34d1c2233e667c87e8a4bb2bc44a851798392071c4b5495192a2248a578c30d22f12476186891c8f234a1435c47838f061e4253cc1e50b59052e36986d7029529ae06284a48c0f29841858af0880b2c6c1858a78829705540a583cd17ba2fa460392431809052e36986d702aa052c20290cb07da10c41f5845f218e11f41e6860717c249745f64607879a49949338bd706161a5c5358607104245f42e089708c0f153c24487c70ff2205421f92cd0c0d499e9218aeea4cb2a6454d92150a02490c3e68b13107a484a92ed2150a021f3441e8bff242718b434f86caa21b3ebc27f910c880b052c202815507d51016202815524cd200e14f8815100532b61a78e8893c712242a48697242a14043e487cb0f9a1fc43f9883d053a11947d8910a8297052c0aa89e2948b0c2c5224b0b861628ea4f1c3cd08fa278c577830b1476490c5224aef861628e24f1ca9d2426469c552447d954e0ff61858a46829705549688aef07fa11f45f68155079a10140a5806b049606fc5fb8be1242a1f243ee8235067a0d34764846917391ea62e689e288fb11f434b8155079a10140a5806b049606fc3d4854919d626b23d4c69724ca322a23ec69702aa0f34202814b00d6092c92e81bf17b24b4c4d543fd879a0ff45f68bf717c248543e487dd17621ea475843fd88fa2f5c2448be507fa2e9a23ec69708fa2f642a48ba5069e4acc2e689aa95df4b440aa83cd161610145778af5195a2c02577c69702aa0f34202814b00d6092c0df8aef24ba2be4969898495df2bbc4c192d38a9233aa585c3cd25aa2c2c56492d315e94b5696a8af9158a4b4c57652d58d2e4b542a4847d15860d3c95985cd13054b5634b847d15dd4b460aa92d5181a0554202806b17de2fe45f189b909124b4296ac3cd17f22f8c5d992d389120ff2968c5cd11790ff61a784a30f6e1f9c3d387f31d620ff423281bf0096082c12552cf8f8a4852966c20b02464b2e14e8302a37704ec8dd8300a593082c23252b1a5621fa2963c1c712ed45be28286ca924f0c3c4934e618a8e1a648b74e37853e1a9c3ac4a818d322a020aad2c702aa433473091788f871f6c3e187b90d42121c2828e36a58f05548668e6112454b1634990cea5870d8c2b952c18d22433a95fc6b305ad4aee54885d712f54ae624e8daaa56f13bc34a52b586162a92866c13522d213cc34990cca5230c2c51e50cda19a0bfa946cb210c5a2c4a90dc6b1070e133a908d2b9154d46d62e58e10a2f30c2c48b50c78bb2169c33c90c723013ebe2a7862d0bfd3e5e1858a34923b0c2c48e4f1986162902730c155194b0c344a8c30f141105563698155251a32923d4c1c7136d17ee2d98e6082ab055494692910bf61b5c4a345fb8dae4adc0aad28d2522489c3d4928d252214bc9089179236a4a5c0aa895312a2248c48686970d7a207c84687691e3224bc170829f0bf6250c7cb832d05fa1a3426c92ad01ae486c4a545fba11a1a5c24385050eb23bb42fd8faea36b1a4c27783029e33254434b82a706060bf4277831322e61b344a1862d236a252a0aac7a924224a3494b9291256a0c341e68aa7152625ec78c8a7b05c242144108155067a0d2454885e71a3a2a7c0f48f8c9e330a9c95d8303107213bc4118f1922fa4af62e08a9ea5771a5c153830305fa13bc1898f190d9a4ae63168a9ea56f0c3454d5211a51a4a44913928d2522484492a52b5861a2a92908d28d252248441868aa7153a2a4c2a4834f234e4aca908c94912a624fc2a4834f24224ace2b1909922f94ac63dc84aaa55f1a6c5ea4f19854e0bf41898f19236b1acc2674b079d122c1a3d4c6d30f51329694891c28f534a343d49291244d1ea63d4928d236a082c94883cd255a0c344a8894b0a9e1a6465252ad8aae17640e7856ea557155c2ec856ea36b1ea410583cd154e2a948da8a9f2553155c953c5d91be1))))) (q (q (q (ReplayFast.packedGroup 6 0x143c3e284e2964f2c9c868526586921114889d0fd2319439e282923e90231f6c40850e3889211145cd50d38036059258dc48f09fa438a568cb1b21a604d456850d396162ac418583fd1e3228e48eb8a3307a637343698a42a19b0d742b64fb385ba1b1a766c50524252c6e5858ab10b5e17942f485db06160ff478c8a43146228fc30f844f0d3e436427d8501219a28e258cc3d31b2d2c561818ecd05fd2c0609a8adf854e433a2b8c35d0ae12b6e3e7880695a34b046f84acf86c64c72562ca3b050226b255dc809100e1fe484686cb0da219ec7d94ab18aa22b7c53b4a838c3e1a8c3654a7f865a439a53bc135219a433c3498a6f89ee299621783e694af0d248684551a66e154454c474d8aae28922a8cadf0e9a4cdc2a88a9b15422a5452b8691154e29bc19e8e6914c929be8c68a930f620f4c9674a578aa22b7c99b8a9514ae29965518a5d954e3a1c5494a57a19e048c56787c90f6a46345538a93067a0f4c96d9264903b1ac440e4a51a10e4a6a3a7c387079106ee0dd800d041f1d3c1074a4d8aae15c2512c3872535288e10592ca94430a7c15d481d870e16a23a6cadf144215443a68a25103a2b2455d8adb15ea292c58c481d94422b7c2a8874d144a293454c8a93152212241a48a23231a0f4c3dc881d150529365108551152928965628ab114fe2c045688b1515d928863a68adf02824cd4512830b1442299453b8a57149a292e2448a5c94470d242228a4a94430c2c5108a511446292434e8349088a1af441088290f4a1ecc3ed83ff095614cc29c80c5144f05c40ce4a21861628cc510869d0d7a20843d9918d069228c2510c4891442289c52ec349088a0f4c525c4a307f21e9c3db4a25861629bc5298a4b144a297458ac3490d3a444c8c64ad7a1a61af23a6d337054e2b7c3a68a9b15ae2b245908abb15ea2c641e98349088a485438b83f895af2a6456b87c9154e2a8454983d324292b5e41187b5231a0cf435f86bd251a1a5c34c92db16292b3e37e843f15960f4c58d474d8aa22afc56e8aab159e2b5c56883d30a0211149a0874ca66f4cdc522534381ce3fda9a0c123219d4cfe2448474a67b112499dc61f0cbd4ce62648694a05f155c817533795be4cd41fe830b16163c645198a3924870f4c92146fd89121bf299ac5511f2d4c865228aa4a6273e5c54a51ed80ce47b28ebc06706c649ea8c2c281262d41963519064a0770a7c34e82b895bf1b641b18adf263a019c8764adf8aa204d40988adf0a56428c2148408a06b10bc2964fdfa0da3c9429890769c5f02ac8874b179d223e1c6af8fc71c723fc4588c25f056e03e404891d68297052c8e94afd8d2e1a7434c8b4895cf03b41684adf82964c82557c449089e2aa22a8c3650aa129662a7861d0c011d36299903509c91546762931314b21d341b886d31fbe2bf454591850aa217a483b45518aa212b2545cadf15ee13f457545518e9a3f7c3698a5906e24614347856d08f22bf42ed864b071a2a2c5738aaf089e2c4457b8acb07a61542588c61f20e62b7e282850115bd2abe5548aad1c5e2aba573cae715e62c7c55c8b1124322c5a7efc4b5207612b23a6c3710e992bfe2238fde95fb2bb45708ac515fa2c0c57f930387a64c0a999d1ff154d4cc699382ff265f060c0b0429784ca027c14b528da51a17442e9897ca51b262c2eb8ab88e9b1d3436c503b8d26433c0ad927a9627187c847474d8e9a179c2b68b058d1e1eaa3a6c525160a4b6c52c84ad090a1a3c349856d219e0e342d7866702461d3458c8af516422ba49468abb162e2c4a3a6c74d207620823a6d17d0e9940ee3e38aa1152611d454c4b05a4e62c12788cf11207214c481d4cd1897a02c40248cd0813706a40b3809b02314cb659d8b391b2e2cda995c6bd26531a7434d8b2ea64f05840b2809d036938be22483d31c5d49ee93d840ca64b1034991c0a109014c2e13282208c170bf4305869494b3296424d813509ee45342179309895a0d7c1f353078c3e3bb28c2c52506ca0dc2743c3d31b99296652c83fc9c5f13f48c2908094c31a847434a5994b20d641af833d16163c645308aee94c7153c3168fb30c312986280830b146628c41e9844507f238bc2994a5995de2964585930914c20c2c78c8a632615436e2ed86c694c710342569307096929863698a4494b34c2458590db26464c941858a6114c6294430f8449105a0dc452c482d8a0a20b4776532586163c64985ca3307a64c2a991d3092643019c20650db960a4b6c78c90db15dd4c7e2828bc6a1b714041858a33147e0f4c9424b05a1b61034338856d0d1e1a4458290cea63b4b042b6531b890a12b298cc50f1dd94c5e0ee917ca62b18942dc865ea62716bc76f53118b521694987c43507114c26984842f214614ac986c07d0322439a984d14d26120faa985cdcd14854c261af9289095a12d4207930782b64b12982c505211d4c0e247850f163a1382980c3591a394bfe28786caa5fb048c273527f891e49fa97dc04b02c94be62e8912a86a30dcc1a852f7897e49de3df87c8a4e749dc93983eaa4ef254455092f7029649cc93b52f792a23c6297ac0cf096949ce0a5914d244e2546369895099d7140493949718392071c4b8495199d60fac4a88aa5029633ac93b895114894bce287850118f124b650e830f12592546675895107d54bc686e82fc92a3) (ReplayFast.packedGroup 6 0x4d144a853939672235c06d8bcea72315246ff538f8d2e1a745a6538d8bea40729c4c20b27114e2e09a84f6a6e34dc423a5389879a18129c3c2e905a14e1603c807706594e0e2a485fe9387172c2e685c513854e061e98c3ea1c3143c870537f81b63a429bec6d700154dee7d892c4a6f31a749685377a3fe11f29bac5cd13694d462448487178d438624790e0981f0d3c60753418a320b623ddc0c50f75129e3f184a6a5e34a3499052e18d4218d43654b458d421a8c5a2528d8daa002a78cc30b12e931669468bce80af1a84287848f00ae1b2a607c34d181d286e244848f18b12556237845d01050f564aa847480174d440058f191542002e50d800b054e0f541858a1f0a921a74969d1cf12d50f565048aa70d2e0f544bd51d38c3e113c2e390d8a2eb0d4c8e95151870e13ec9294f77826a0bfa4f7c50f02a9002e0058b0a93c717344f74635a2ea1302005c6351e32002a31ac00b143611f42a48697239e115e185896a845b187c116440589120556410881f0f8e42340aa84e287ab0714969414b812e115a005caa12682052c87b92e11436002c553850107aa1ad48678123080a442c18982e925e1101641b88390f8e208c412917d07a6172c549915115210f5624c8a7b210a208c92483d323622a4a0a5d2e11436052c20243cf8d2e0f3a0a5c50124061a5c54a884d109e2a8c4f18f7707aa2a4c0a587d5104220dc299853522fa442c365816f012e172c31a845682972a5424487e30f661f1c8da84a302962a429a0d2e1143611f454b937526824d9a9bac31305fe048c24a4231846215929b4c2550132446a970caef026a433a50bc3d324911b6e2f09368880b286c20292e126ea285c36d52e1a6ee0c2c97086daa6ef1734185898e82970cf40a54977931e0c2c4bb414b88d2052c20484fb079a13829bac5cd12ed4ad6196827704e6169a958c29f0d461fc28bdc5af0b493e8e1a792b11d61291628086fd22f643fa116c5c50459286e0058a1b00164ad250dca45143508c63f38fa2845b08b440487e30ff2336c11892c4a4df17344c95099a4de4b1236dd0990d7d094612886da93d716cc2e689ea90071a744015373855a0ce284cd09919b54dc690c8234a6df47e4758536d94d20c2c57c4cfb99f6201a9b5c03104111dd628784e28a2f1c2c3ba8516a6d30e1c2d352f1854e4bc48a553678d42123c28780570d9d4d96033816696172c2c54d52cf826a4d92005c00b1616002c54d496f838e25ba963c12302c137062e48dc09e2f3c5c3674abb8c3e17243658ab3a2ae336a511ca1706164b8250bd2c714391546533830b15ed002e2a892910da6002c67c47df9e32285a005c47d0aa21b4c51186ad00162acc87b8aef1576290450487df146a187c24492cf26ce1b1c2f181d122f2192c7a553678a920b748bc8a1f19b61a8c14f9124a59f17244b54abba6c6140430f830b259e08b44038abb211a0a9c5418a7aa59f17244bd4ab388fa288c0058ab3116228e45208a090a9208dc51a80c526ce43cc50f87b1054e1f1496790ce95674d8c0058a2308fa31bc2808ab30a92187c9b3830b14f60a9c55d822d0b920c2c4bd5367891214043518a83106e1f1c40a86fd053a4d029b1c30b15412ace989823781a63712116c5490cc208b411b8ab32589288e51181230da6002c23e936319f333e45515363a63e4d9c51b8a3926c629029b3d31f18de0c2c54b8aa126c71a848c9861f23a131be1858a9895bf14042828c6e94474d4456f800b08fa288c369936706260bfc14e931f0616287c51b8a43147229043519362a6cf002c23e8a230da64d9a8eac50123a94d9e67c8f19263e152430f86d1106e20e43fc92c504160c0c14e830b143e28dc51c86a3091e1fc2511cadf15161b4c511831305fe0a7453e8a99154229ec5518a9726c71524541848f0f15288e54586d314462a8253ec6a10d4629f2511c549153229ec5518a970d4643fc30f848f106e1fe440a8a23258923de280850511ed4c7e280931ea61b18b451f52c58a92180253fc50f1ed1002e09a930d026a4b1416c8523219e0a9c0338a7f26ca002c0b152c5826a4b149b1530da61a0b6424e852107ce13da986c135258a04d441784f7261a40d29b2c0cd00ce05929b1c13509ee20bc1ee930d0a5922a60e288a8a6c30d348c64cf98616290a3efca4119f228d2390c7210fbd4d7e6a5866499f328e45188cf914794d76051816699f30d342e3848919f14d6e2a786a70c3a4d660eb8586a6af0d4c97a4527885e149a57dc45b15f54d5621f935392aa17fa9a8c5512521271e09a89c6a69f0f4c1fc5291a5222a729a6d2eb15213dde1e9834f231a3ddc3db81230fe64b241814aef95de2a629a5cf19154148663e287e09a5f0d3c8c691f90ad12b4622383f8959f058400b81629563121c697455195a215445504a7780f614b22a8c551026a2b4455886d314ee2b3c36285db0c962a9c90c901e94ef29dc2a85091a1221af29a4c3cd1b2d125634d8494900b20142995347815606d403f847ea4ef49dc84045518aa22b4455045518aa22b4454c52c1850226aa52ec66110124b0440345518aa22b4454d4551a3ae15445688a5d0da62a8a9a2c42f07d14cde1408660a66b10941f4512b8ba60a04895531d8c3e4c5a967c1230df92c261e68b08a5970f3419e8408a5831fe48468a62a51b)) (q (ReplayFast.packedGroup 6 0x463451c4b71860a2dc26e3c63d0c252b062069289081d049656081251aeb034c25a4cd18d923d02560c36502492ab60c193f703690496092932094e303340114a679aea409a117cfad1f8e08bc6f049998a56428c0bdc19105fd0496954812502f6002c7de417b824a002c0bd8a71160a2664092800b1d1d26667f58df9045e08947dd46679ed237dc11c8fe884771b247b4417b960a05ec11d856b21d908ee5828a71024a002c11d8e8f0cce070c37ac307150d199e183899884773a3c6e3823b1e7505ee0bd847c845710a4296417b8bb2299c333812500164e0433885af14e22c140bd8ac109e905ee0058133242213ec1a18aad071a002c90886bf104e1e6419e802120fa005400f822502ce05ec189919b212105ee27d843902824ff4174810b01ea06a4041824f02f61b247dc8fed1eda363c6fd822b03f61bd20bdccd102f63a62533c12500164e042d785d9160a0f9c23e800b14ca10c4040807f06564ff45338163232e0592533c3cd252e13bc00590312059049670681250ce247b2092ca67024a11f2747d3d9145104967ed83e50ab22c140a086670ce2184c95d8021002600740b3816502fe428c7e78135043e01e40da80f523420494556caad1d1e14145569395860a2d5a8d0d1a128014aee2ec85af0d7e29c45828573067a005400f816702ca05fc8518135043e01e40da8715104e1e6495d91a120fa0c2c9f78a3aa5770b8473d904d93320c1c4b54fdb879a16bc1f1847d27520c2c7ed4d75a09a1b248284a71a7ba29c41b192da96cf169c9ca90ba94e3501c0058b67280e29c40058d751f7a19cc9f68ac189f62b027ded2bb1f794fee33b840aa7bb501c9548d1307ce002c0658b05133e441441487db0ce63824a07819527f613c427d90570a6a4f729fdd3fb133d503e005899f02c604fc27884fb20ae484472183051f79393e24e8e4ea05b002c81684fb2801344e0408d12a81b09941358612a80f15643398df0a7034fec23e4e6d830e03b2706c5591be135d69fb815c94e329c46ba4d1380f60a4a641c18701d504966fb8d8b209a04948354c7198e24e046414cf38f8a2092670ccf31c3e38346704cf39a2633cc07e8e6c9a2703dc07c8d12a80b09bc113540385ae0b4c886c18d01d92c16886801b00322c129d3c69309592c165828572a3bf15649d3510da21a006c03291dea61b357c7e381f51f0d477e36b94030015443636b80192219466e185930c85e302cc8ef919b05e1443600d92db00ca5014a0385730aea11f4344868f281e13c41e68fef281a133c886540f89f650362d79210a81710cc1c5540985b60b82556caad15353ef65af85bf16a13ee67de86c91f71501ea02940700ce4feaa03c06508f9501600d94038ab200642b94fdb946a28ec7098a3896cf291c1838b669a9b35347eb83991fb5500617093fca7ff0e5c6bb53fd9fe2406c364901ea7cb148c9cdc13309e540c64cf8ac109f636ac9f2850527c52b068189056955b14145668ac127362ab29fdd3a9060a2d545a88b5b16b22d845258b52a7f304c419181a501c6064a95dc305257541f654d8a91152e2a4c83e8a9ea7874fa44c84e7ba786346c73d8f28a7ef01e403b832aa7eb3f1c7a2822b1f594fce114847c9ab30e6c1d38d58a7e3141482b53ef904e1e645188a3f146641f451b53d9860a2822986d30d148129c603c807b0ca5296e52d91d51615299e3338d6694b729c453384fd14b54f0e9ec93c2a74f4e9c30953eda0f240f43649076a7d73f4c6b581f51f1d2de61828b78a7d30c544cc53e784ea079a848c697212109fe130827ea0af1a5c82b510da7ca14145f48be717da44345c953e5979a2e3c5e7910d17a54ebe9d79326a7c73a3c54d53e1888a14e262ac50518e123e662a88f8a7bf3e1c7a281f11abd4f765f4862d17cd40b68478f7527b60c5481653db967218b459b521196ca423c818ce43060a40b65b0862d16bd390e9088aa099a340c481690391d32390c6688d68a7b307ec0f78d2aa7af11141d753d585c240729e9cd631f9607d47c453d1891e143c35253a3a74625ea47fc8ff17d94f3e0b38165034a04fa7fbd1270a5614940c78ff6a79b038c08c53cb834a064a888c6b522214f26035840aa78f039c16853c59abe1bd46f052658356150a47fd3bd24c923f6032824c91f3315c2878c5a91ef23dc47e850f11f123ee47f84fd11f54f0e7bc8e7b1a852d965b28aa4a78306ac36c53bf96aa0c5459653bd97c214045f653bb986a1114628499f933e2a9a9dcc76d10712d1634b8b44a76f01ec03f81b4a76b0614296477783521dda9d9c5dd20394ec60c1832aa7434e847bc81f91a854ebe0c281609f671abc7d953ada63e2d6a9d3c559274e37c29d5c5bd18014e9e0e782470cd24e9a932cbb117c22f0c9328b9ca73711149cd53a995362a4454c8a93152a14049324ae785d22b9a92cc1ab24b2150a9d3c24b048e017c9d2c26b05314e8e1828998a74307dc1008d2aa73f29ec18a8a86a2cf156410d8613273e04d48b3830104ee06448de539fa6f615649cec21b158f184c30b843107c92ae6563844515714e6e1a49046a6f7156488052f18c3e4362116c00b0dae08b2969d37b1dc508b69a592f1045a15245238a090d2e4b4a9ccc3cd081508b623e822d06162a8a9cbc5cd12e94e5635885a48677135419d84cea68b) (q (ReplayFast.packedGroup 6 0x19bc240460d8ab618342d25427812251529e9c4350721107e0c680f284ff107c13f5353814a020a01cc18f01d9000e0018038a15b0ecc856510980be059a809d0131ae20e748235013872a0e646c146f59c4a1bd2794c20103f63daa726cb35062a2d725a3d085168d2456599831516b522ce0748e02913b22744598919018a2452459c0c10186283244ec8b3113a031c4574e47891e4d4a712c30b060a28a26cdcbb71742334c5da48c3a212230a106c20d1c8d36666cc8e4d07ea366a6ccc3f707e23662198c3312025021e1c28e24806b021c01a4d2b8c7a509a004d033000200241be4d1b9a363d247c481f11ac5346e69581f903e6346a695cf2903fe34aa89bd137289a1d6a9d0c30303120bf2451c8a312ae03144944f27a7424f4a693c1f303f2349a778cd19115534a66858d099de207e46844d0b83fe07cc6854d25837e41a268cc9ad0332243268bcd251a523c9c68b8d251a523c9c68c548b92f645e44d74d299a4a07f40ff81f31a51345e0fb8d16a9130e8482c5487814a01028d1c4992345521600983ca9c2f112429c47358e6a385a76fc3591dbd520e17482d4a6a70f4c9a984e0a9031a3434885a2a35746ac30a4f2783f208040ff8f26a25f1a34897547f8c3e46127f3c35f1fce35f2a3ec5cb0d364b42a3dc923129e335448651b58b9646d2a3cc23f04d20c0c0c480829b47103c205833d079a368a71fc3651c7d4a261af8ec925124aeaa3bcb571d0a2f1a8e6c34f1c0d45961ef840895f3473408e4a69a36e16924c2c98515f20714508497192e245945344dad87fe36b42b454758c361c926e5c2ad1b9544968928562a8e7094c0ef490380c6093247dc5471c6d23de47b88fb120551c635982da95672acc771546f8ab6184a9acc6a726b1490613d9240a8db0b4c16b818d1cbe03b2744ce8923b14d7e9af85689a6f0f848b8482b862a1a742e08d37105645f2583c3490b962c1aa03c437085e0dba0bdc18b02f53e0624e83e49a6f075ca034d259f0234dc6924f819f0207d40f88f3e9f033cc40fd8f80a8d7140477650d58d3613f486a46358d4218d436751b5864a46d295bcdc522c3007c25650e9a1a2121c8744cd3891e334a81bd2b70605371e10d830105fa1a4481b86168eb7156c6e34287a2c21d6c14354698b62189434f90d8a8cf18f41b7546598022d7c18a8b369ef351940fe81f31ef1519679b81f71e51518e1a58562a23b193c88e86509c2f367470b81451c3d518605b8664a8bf09dc327545d9abe03ec7484e8d9a9e03ec74640df816a037a095c0b50255516e0c482f90271516621783e4a8af136c09d545583f600ca1bfc3b1228d0cde19b841b06fd03c60c780f0a8a7028c0935451814e0efc240800f08f21094206544f8aae176c2b7544d84da0792a25c0a504ce0a62993d32703020582a24c0a30369511e2168390a88b23340cc8942a8872fbc46e819912a51e0e13591b3214d18ee3c1863a8847108c20c8532a883009c01482bca87f0f8427b543d820e03ba13ac27503d550ee3d9879e9b971a646e5403781220a2401b543989fa14d2a1bd14f21a150d635686c69863121c61884a4a8671a3c53784f28f171e2c36754318d261a34269542f8c3e129c66d542d8cbe352c2b1542b8c3e4b449c183f10cbd50a635994278ab616929b4c41702fa4da29d4c17d062e446a8abd1f122ae4652128c61f0d2e153c8be8329211e4614410882702fa1fe43f686e70c02161401582ed04a1446e04c8417223549062a487e70fe64ea42b24eb9a48217fa201c4031d7150962c1857b200d508e3f187b30ad20ab425446e58d461b9487f50fba1f6128aa10c21d042e002aa0fc17f015644f2a0ec26d0105506e2ac8612a8333e1c15b8ff0a82f156c3925415826a4a52a09d0050afa3e1aa07c70b0ef6503aa08c0b1092613020edc1db0b0d503e182831aa8130f34308540785420ae2a00c487097d4ffe2808404a7df171490280b7816e1aea9eec0f901ee34529ecc2a70e314f163f187f91ec24ea696281bf2703082c1234eef9dde441291bc547106e20e441d87e30fca1b9c91b52f38e4a086c97142518c4a1a646cb854f0c024c5498b841d0b0e06f412851858ba64612128c09904a1167e2cf93e69eb71a7c7ad52bb80d610323aec0270eb900060138000a55b1f8c2b4529b815645b2908ce391abe03e474851a18a0243fa8cdc01b003e057a7bec07900f6193a7a7c07d00fe193a79ac613230616b275bcf7d1ae24ffc6c64e258c864a6a070c72722760382178ceb71c4a3d3c11d8f351ed205dc178459d8b3a1a528cbc489095140b60c8832a9edb1acc2d4423b9e9e08ec7b64c91839e15d2582c2f902c5049658292ad02492ade03c8ab6960b04945828c9120593ef60bf813e99233ef40928b05039e3242876c01d02cd324636b824b049a43b410b86730ade007c348933102ce04c483d4c55a5e6315464850ed8ce615d283ecf8303e23552818c45f1b4d3ef60928b051f7a40b60e7902d0ade15647dc502d8ce609327dec125160a073c07a82290282092c12687150ce615bc2ba86910d12033400a816502ce3ef417c810b28113f6e15391109f7b357c7a293c503e23e1a7ddcf6b1b1a07c47d04fb98496093414782269d3314040aa4e8f83062c526fdcba306922e3a092c6d7024937e60678e969bef) (ReplayFast.packedGroup 6 0x50d209cc18905ee04e201bc253006d0a26048820105120dda581c07700fe1202570cb030a1e2b82928d2e5193d306628084fd183117fe1f885fe89ff494427f8a58a81713f4247919328721304091819501ae064a39fd2730e7d42cea0590b2917f060c0d948a59256229406388beaa3341bc32c8fe2996f02b42404cb1996232da648c5e706ba3242a8bc21b2835545634686910b49544e035927aaa2316d42a39462aa1f0f841b7550d8d3e1404367550b821606c2a84d40d2465541e2248664aa0b10ac2405451802a5142a81cf451f8e07bc7c3435586aa5232a80c2e1023522ce28f88b295ef31740638af6a9ff086430a54fd80d2102a976d2ed0b9a175c5ca52eda5da26baa05d40b1aa139be84686189c4338849ee8e6ea9f71a44a6554f9977a18b45df54f795260c3449f54f58c5a415a934d26917d139367268bf8a35f1a443468ae5235e1692a79c48f0a1e12faa6cc505218d514e18a917296ef0c5487f4ae395c60c145bb46a9968a1aa45a752f78a1e2fba900c48f25ee334a64ccc55193131062278447188132f60558cbca3f71a7ca6c40878bc2021a8b7c6a122dd0a1e0568286852f08fc14b46f584521bd2084c10928a5100e21284029e5f055c797515f830e04fa58bd30d162d266621789989fef10dc7fb50e18d56480260fc6a121c109fe014827e871f02441c749518bee25424f8c5cb13e1306e02e91fa9827304c60f85051835404e85d9147081540463088617086a457a293c4ed0a4d037e0b980de8117009c0bc870c809f022c808804e86630e5c1984cb9a02632e48204ec39d86400aa78c3bf077a3b22934c8d703322532744c34f1d1137fe86387d50fae1f8c41192691bfd53be4ec85cd18bd483690686bea9db121c93054eb84f610ec332528b8a0a3a2a370c6e10e1945fe17d928aa11745fc84551778a023a2a388d193028e50e219fc5c103ae081a064c4870d361af48bb8821103e20a43d987bd0fb63d7c26094110a6605b407b80c9012e1c4419f54e9807e017c05747938172395220ac7930829539e06894e586b612c2a71c71505f95386a2780211f4d46a624c91a8a9bf0a7440a54ab8c4a48dc91f5455a4760bfa0eec1dd0d754b1e24490f309c602e496353eda1761022841d0ed049941662a39358997b10ac3a54cbb86264fb265cd4ab20b132ce2f181b683db07b484182fc996332c4659862d197132c630f8625196132de65b8cbd0c3a32ea143c42b28a908e60f7823901160a1aa6ec6b109a9536e08a8040a9b3153c3168586a9af05c40b78f749a730a0469c54d58ab6089aa69c559024a0d5473444a78c3e129c70354d18c2e1844138865099f733ec32f542d8c4a50b2a67c0a90369533613982fca6b716f49ad54cb85aa424c16b54c9864e3fc20f6c27303d947de8fb87e087ab0f4c1ea85fea98f151ca5c52b789324adaa62c2a11029530e24e8d5aa9830da426a4cef8a8a19ec6778612a97f52442d2545f831e14b286bc6d121ae3622284c2770322058c1958135224e142436b90c48a1309dc0c88163065604d4893843702ce0be4284855b0c2e0f944aa91c7803e103a284c2770322058c1958135224e10dc36b945e8183030406289408883110428492d69d37523400c8dae9adf164413a4ad586aa15d2555d1c7122d26ee6b783f31ad922ee67e8e9a8df722ec37d89cc91e72aa41a78aaa8df71bec45d8349137d22ee4dd86fa9147228c47980c3018e22ea479c8f301822b52a5ec61f25894b862f38722a273179c2b7509f89ae427c1e14fa5803a00640b24f678a3a150c21384d09e6706649f04f2f82fe04ea763c30d159539c6a2181b11e0d1b8e28086e309c532a662a8ca89c5317141944d398b92189485b91388c1b432c306875a9a6b1a848b792e11f0a20f407b8ec69a63086c1254d278892197a68fc7e30ebe38a42b24d0b9a163ea47b881f11b25342e6938d3903fe3cca684ce711a16342469885311a3d34c679781f91a45342e68581ff03e634d42988d309ce339c477b8f6f0a623d9a738ce71297a07c477d85311f4952f668a85311b2139c67388f9e8c1f519c3ad84d70c1d48b607182a7245952ee31e9416a247190489154b9869e158a2b8c5570bba15c2a5bc69717c544ce8998cdaa96b147c26854b38cfa129264bc38719c92b661f6840a92572b6406180c512552b664ad80c115b111ee217847a991f119c2074c8d89fa321a636cc6d0a0a3232387cc8f15be325a047c08f0e1d149e0c58526a9631a2c34982d4a95f4f9c30954ad86e6162a6b4cd8b1b1e1b246b454aba0260e8c6bb4b1d87a62c74272542d8b62151ca16545da8ba3c1aa54c4992501529e1539034a9430d64258868f1cd127be24789ee96eb52845ba54a58bb21b62a51c35d1b0152861828ae096131a24346821b292a2c24181549f879a4f22a4ec33d079a4aeaa4dc33d0f55526609286d8a06b20bc9c5817b2069278e4f18c9ea92f064429654958436185aa49c3e10c2d38be0108e2ea9231a4434482d28f03105c0be87808e9709dc3a5548f81ea035467853a58c9619442188616a2b70f7c1b74737847a0a52334c66927491bde39b86f6882b10541ca915aa91b15642b946dd84d60bca1bec0ad06f9000e00186dca2db0bfc11345a18b32168434a459d8b2e16721bec26b22d90006000837ca8ab)))) (q (q (ReplayFast.packedGroup 6 0x5de2bb86912542403420e817715ca16642cb8fad200a407c12e85fd0c760cda0bbc6b30aee0b4c16b8f871cda06343798ecf231e204c80f81771f8e09fc7d655878d66561c0f195432b1f0c8c0415587854e0b4c16b832102e9021e9ba92ed070e561c9188086ab1b0fac1ab806924f556265f2946b17b1561eac4937525da078cac3558ba122267aac3c3870b5e134407495870105562697683870b5e48c47b6558788ee4a4aabfc9372afd206eac385cd10362f2aac3c81b1351480690095858d36560e4d485cd17954806ac185cd17962fcc5d4920117b1560e4d489a5135648044d95581937217345fc557f92f6173454e49e198fe17344f0557d81a255ee1b084b4aaf31494296818b09ed55deab885a2aaeb1a3c06984aeaae71694ab8c68f01a212baab7c2e900720b52aa1c2a72a85377e6ef8246aadb006c809556b8d1e131c2d155698eee033408b556786461cc400555658e624972ab1c6d726e945868b084aeaac31a5c2808ad69fef1a3c2658f6c8a3f147c2918ff6aabf00841e2555d89e213cc9398ef2aab7190c1c285a6a92714140645375a926171435b9374aab31a4c3d5c35b0f554ae628c92b88a3b039c2d78ce7070e1a3c9298f6d0a3e14740f1808308c200fc3a74b85961a0c145c25455a8aa0b6aaabd3b12aab00f408f55538d66121434786931eda0b6c1b480d70985550eaa182fea9cb034ca725551854e0bfc73682daa927524c5fa54e589365392aa7c3130dd9524e2e989aea82b186c8485203861a2a72855c0e301052926280914d14913b7e1898cee9a5333f480a455f869e4b42274d53f172a524c2af8b95173e2ca434e926d22fa505441087c71736216c42c8b9115220c2c51890ab06260c6418b8d2909d22e62694c30b22fa209c37388210fc6187c90192391a523b7a274c21b25c60c0417e83cd02461a4c27284e921ea13ec5c78c832861157e5ca8b9f165249b42af9493282b04d434e917d10421fe45cd8a91061628c48558313282a0c041e6820b043611945cc50aba2fa207c846832923e23b8c30d8b97282e2e622afd4930d3a45f441087c717362e445c68a9109120a7c1859423102a28c419e834f0abe2e2c855867e982b304c280850f18295536035816296cf51345b355398c3e4902855c0b92a5d402e323864901051e8632387a1085a0dba7ded53906dd377e00c82489bb70a9c0c582fe984717046114da58fc21f4496248fb891e23ea665c079215533266768da5117600d21face9712f90fce1fa8cc907e60fc46ed4cc99ff20fdc6ee49bb9376332c1f883f719910fd66ef900b07ea3fea4becfbd02c925b64b6897caa973a5c25a954993fe006c7de54eba9d63b224b6c1c912d93dce7b9898ca79f01ac9e75547848e092c04f8298a64f39b4993532f83124cbaaa2c34f11bd550e73682d4aa8313f4845553f927a54f61868a90a29f453c94e553ba54213d2a9cd0bb0b5954de035898d1d924aeca0f8164aa6b17144b055338d0252e2702c1c70b6e3812a98c3cd28cd54be03592bb02ca0f3497e4f358ab63cd2a96c06b0495490637392410cc1524e5cd85c5173927062e685b3138136861e98da0a0a711e48254961995a2582822cb51060e28c276cd053208a137c76c405da87e356c1f082f90c2a1d4c238805d08154b8e10d92e32929516e1b28e6509655056a0a938aa49f14fc56751dd8d264e2a612cc2505f250fa862c43723b930961f094930c2a156c8624c119ab634dc34783e12926516c27a4c0f9822303c61251e1869e2e32408c8111a4d4196032824b1f4a00747decfbd02cd0df6972821b292a185434893a106f93bee0359489051e0a444c6816523de117c9e483df085e49cc7dc4e318152478257fd24f0ba22bfa663c0ad236d26ee4dd8cc693af275c64e4d29a236197a4ded0051f0e160c80f41a387e2138206cc0d902fa26f20d0c1d70b7a4192038c1a300e20682012c0251c6134566948ef71a2a07c477d55298b7254a2a95c4db07c954a634c861d03b9549e27e915ca91301ac1265419a8323a42374c6e91ebd516630d8cfa9dbf171434e81dc9b7f187432f4cab9dba1a3c6ad4c2d83f634ca5b7c5470b62158a4ffc01f21a5249e10d8d7b06021a441538191106a1c9248ec91d124e284a4fbc49b027527164e289f71956173c61649f78b8616dc61249c5938a27dc2da89fe96db1a4434685a9210e52025b4cb6f16d211245b64b6f888a113c5b74aed88be11c40414ae18bd23b7a221c6210886197a4c2c015096925c630e85ff8bfe197a4b2c0c31ebd0bc64b889848293243c178414592ca05240a28e1c92cb36740a18dbe92bf257c4ae850f12c92a2e5458ae115d945160078f8180260932515c305145536d685d836e8e3710b47c090ba8e070afc2d044eb872e522220ad04f20be0e54836400991f22f12002c7fd082a1c6a000c009000a000222ac043009236d2209c4eb28b1014e20983f308aa1c0c0294fed862a2d8a502c61d14091086015842122893a8606884b09b531a6c19c4cfda03e196c7e348bb99fa22ec6d483f71d41197632e86571fd94dd65fa9375181154969198081196d548e00e801f0ae552ce3d994b2aa4352542188724aa3f00649724d2584f63492a8ed2e5003241a2a8dc1cf04b334c400d948c842306f412c8210a5cb086c12443778bd2) (q (ReplayFast.packedGroup 6 0x10e22cec77701061cc4a7440dda4e64f240054097ab024dd49768003011e11cc234846300da078c23b808301c60ac435980f50876025c06e84bf02d20526ac295830b3a0524337c505127516769f8893a897f04cc9e540dd8b5e183c0b4899f2b0a1adc35e881f0f7a20843e387b3066212fc2618ad701ba53bc8648cd318b5130e545850f0a0a2de225fcb752ac22b5c67584198b9a2772198d5850d7a207c846958320ae4c649f88b791515025e9ba92ed08c601b40f18477010605a423484730006023c07a82b1054e4fe404b813705fd025e9259585012e560c0a4850f059314145eb41498d7a207c3de88210f66470c06ecf5f090e4344a0884bf0982037485f8330812f561435e881f211a20843d980972b0653dc94e958880eb127c2d0406da6ea1acc2d786d700da01d40a483130592106426142c986264dd49768003011e16bc16484c3898619e220cc3130b5e09a44cf94150b390b26189918f133e0f3c54588f9083202e4063932f263e257a0a4c00325da00f403692ed0b5e0f249ba85af059205243369514829305249ba92ed0006023cac285af0d7a207c3de807500da1acc16982db0216041c1e5866f0b2a560caa986948cdf16bc69585a50d1e006c1ab8167252e0bbc27c42c9a6ea16bc3598d2b00ea01b433c8645044e0b2219bc47d0dea2c2c8ea905682934dd4976800300da023c36b80750292186c4cf905715160c149d641498b5e556c3598d2b05621694a8a867929220b6c086810b020e038c8af83cb00421cc48cd801b044a1cd40a44075a6ea16bc36b806d0d6634ac939833706260c8403a91710b3a186c848924a8b3b34ac2d2868f2ab901d697680030b5e4dd4aad8177007e0c4c047958500ea169c1e2861b067a1af4848882113c21ecc28ed0d10993276c2e68c6280eb13249768003054e023c24f8074899316bc9ba86b31a564bb4aad83230cf21cc4ab3925c866f4dd42d786b3054e4bb4001808f2ab61b5c036958522960b6c086810b01c61af41e483cb066e208440f87b30f7a01d42429553067a00842518c571a12274a19bc5af1a5619e417e8731261501b69ba92ed0b5e556c23b806d062605dc19b84c38c36562a19bd3750b5e1acc69592ed2ab611dc0368177062611a400186d7011e16942d3868f07724a5c27883370592160413482930e624f3405c899f0833561435e88210f660f3c47c8f5f2b050cde13794d480db4bb49ba84770b5e556c00186b300da169c897864521560b6a036d2ed26ea16bc3598d2b077201b41539515235e19bc2d782c99bbe074468b904c812f23e4776406da5da4dd423485af0d6634ac94b83b1077211dc001955b0dae0b4c16d80e3020e020c32285a50d1e025c39881d1004601b49be84f103c311f471286f526962a4c5858a992486283204bc24f0caa09e404b82250452130c4cf4097a842085c89481d10045023e35985af070e039c28e925319ce1274ab5916b030a00f49e6801f078d000e97686b326ea16bc0f0800309f6558c97686b3056216bc19b84c90b3a1a4416682bf05923a44296818503163b3c02280b5011e405494982bf1e0e025c1648ff1059a3a440bc82b10b3e407c20c82630eba517407b80111c71023e7f88e9102f216bc04785a30c36415cac0408f9e0e3a441dc83b11abe51740478ffc8b3b558c35b84c90006525c359956e8a3f0da42d084851035132619b92ed070e132434982cd29b913269768387066e000cab186b30b5e147c2d184c90d661adc17482d5224e12742ce44c9899216722fec2fd0e62437228fc3370a3e16bc2fe92ec8a3f4bb419b81e300061acc9ba86b708ee020c074819129050cde00195630d6e0cdca4b852d031e4e1a22cc6b328be0b6a19bc5af26ea4bb41c385a7225e191428f808308ee0e1c2d7929280074bb435993750b5e000c0f0c4630c860e14aad80878bfa168a001c00326ea021cac286b725da1acc2d782e90d7a207c3de81e10c7a34ac19b82a705921d0a0f0c0872b0a1adc35e881f0f7a0ba400192ed0b5e078419b82a7059211643a1d3fd133d0cde2d7833708b3167c94943378d6616bc9ba85fd0d2a121480a901b0726195415885a30cf20da419b82cf0b023a4478384590f5a44ec3fe8e390de7004431dc01f079517f62cc929283c31adc04382e90006405480d937525da0e4c35985770caa0ac42d78f870bfa16943229403054e46bc7d681e10e861ebc22c8f0727620b440c08ae68bfb1acc34894910b2f443416b44c39ad2299c1448fd0897b005c12641778642563a001d2ed26ea11dc23480872b0a558c35b86b30b5e0ba435e881f0f7a000c2ad875b0c7a34ac307941d0b4642741d88ffd02ee12f434982c927364ff473844bd9abe1acc2d785a306d205a40f182b10d2a121484b8ecf066e0b3c9d88e911e0e517420ec0b5011d0cdeac286b305aa4ff406b84c313c105de153813706460bfa001d375010e5614ab186b70d7a20843d982e920364bb423b846907261acc32a958702ee000c0f18ae501063eb419b859f200a10741668e91097a560a20ec6b705d2406c34a8485212e3b3ca9d8a8b259a23dc8068a6b09be23e462e43378b5e407c2d19297201a17f413fd18b1541000e23b846907261acc2bb85af0b4a3db47c386450cde0ee494b80831f8e357c793900d02d20244129841d0005) (ReplayFast.packedGroup 6 0x45c0718183011e1acc0ba82c32aa905d62d785a50b4e1a3c1d88ea0822f05d435985af0656025c33c8087022e168c1e083c90ab60d4c9a9873f0eb905d635985af03c655ca0b4c5af02ea19e4359816882eb11cc292849b29cd0016976800300da4dd42d780050cd60b5c071817525250b5e9ba92ed000601b4002866b007f190c32285af010600fc1ad83ca85ab1ea464541e1807a0d6c1e341758b3e51c434994e6800b4bb400185af011e01b400186b30b5e55dc976937500da000c00286d701c601dc1dc83b101a2046497a8ea11f321a4c17f957e800b021c35985af000a19e40b4d577022f078c1c280d10e62281c9a981d106b6008a043c6b30b5e169434794e6800b1acc2d7809703c616942d39515000a1a3c16d8107022d01b697685af03c24a4c9ba86b325da000c35b80870c86191403682e90b3e165416a93f702ea05a416b42d5854e51b2149c00f081d07869ba866b010d05a6aac957e810f4dd49768003256e1acc2d7816903c201b40c886d70526021c2d34293870a14b20f0c47325be14920b4d2ed26ea1adc1748003256e1acc2d78169010201fc23183850f421d0ca409273065603b416a416982d216bc976808f0005064e67888f682d301b49ba92ed00061adc95b82e903260b3c0f186b3056216bc2398477012e05dc0b48183031242d40f085a32aea55fa0f0c3b90762517447b8e931ac23ffc768841d1e11064e35985af2a2a165a08bc3b1096101b697680030d661adc95b82e900da550cabf408f86b60f2c00884b480db556416a8e6d01da060456740058d6652fa001c06d26ea4bb4001808f000a064408b81498c86064a08bd37525da05240f1806d000a0b3c16180030322025c2d7808f0d6640b40c9807b070a1b5c2d185250d1e529c0d9803d078a007c08b400580da13ec9ba92ed0006023c2bb82b10526186c36b95850d7a560c82b81e11042207c41484c913c61ecc3de87db0a6a121c7af90d1098200142994331ab0a10ec239905715ae278a149d37525da000c047806d0d6616bc149807b08c60e1421786d70f4219e42d185251a261a3c27b8331027a561435e88212b061ecc2d7803d078a0cf419b413d80ca04f2198c68f0b5e3e640ac94a71f72004caaf4293a5da000c0369375011e064c0c2818b159e01b46ed957e829301b40a481910b5e4dd4976955b0006023c0c941498b5e4dd4976955b00da13ec001808f0292186c0c9818f28e244bc1b481e1a0ae560c81284c883271b5c2964149aab6545436b8458812f118c23b808280db025c036957f26ea01d631e855b0e4a4972036d37525da052404b957f24e61d0c9ba80030292025c036807505861acc916924b062616bc848861b2aca19e204bc06d00ea0b3c16181e325da000c35985af012e1e8401e9568812f052403a806d03c64dd4976809700fe1d0c939832a812f05249ba92ed00061b5c03680750586078c3598777012e3bcc567414980064dd4976806d00ea0b3c16181e308c611dc0bb955681bb39e441b4097a45a167203ad3750006025c03681e30d6616bc06e807502921e843ad863d043e19e439881932afd05269ba80dd25da000c04795850dae1af440f87bd01ea0ac40f091c3133e560c0a484870cde0f3c0bc84c083c303740368ae5012e000c97693750b5e078432183850cf2344c01e8065078a008412541e1800601d40c9806d26ea4bb404b81e30b5e1ddc041803f03c2167c1e441e18b5e19e4503813c8327038c25f413d819a059a03ac0dd26ea4bb404b806d03c61acc2d780750eb618f4307821f0cf208fc8d24075812e4bb49ba85af00ea190c3a186792b1a344a03ad37525da000c04b86d703c201d406e806d03c6023c14980830326186c4cf813d057e4ff209ed37525da000c047809701ba078403681e300ea0a4c04180e30d6604f416a4193ab0a1af441487db103e1ef441087c70f66560c19884c913c63d7ca058af712c504f636b95850d7a20843d985af027a064c08a899f07960f2419e851f0b42418447c4337a1a2470a149d5850dae1af441087b30b5e00fc149861b0b3e560c19883c509920cf486842938cf2027c56c41e181ba01b4572809726ea16bc0f086430cf2419468941e180ea4dd406e806d15ca4bb4001808f2b0a025c36b86bd10421ecc0f181e10526186cac184c309923d7c19b80b9279d130e2619056852716bc33c9065052507860308ad880eb03740368ae526ea4bb400180970dae023c2d781e11bbe1d74398851d00ea267c198861b0f5a0da4a4047adab06130c900407581c61acc16a813d0326045403a83c88ebb0fac3a1451da6ea1b5c06e81e100da2b9483240dd812e01b40f1937525da000c04786b3054e03743c7851d0b5e156c31e94670b46168427782fe8a3b561435e88210f6616bc93982ff0e8604dc041803f0a3a167c1e2833d09e212142fec4a3238514762d785fd0cf10376153809700da4dd49768003011e1acc2d7875d01ba156c31e80750b450376ac286d70d7a20843d9927301ba102419e87ad0a3a27823d6d58308120cf477791c288331064635475da6ea4bb40018097054e023cac286d70d7a20843e387b305fe048c3ae89e10992278c8c98c43253a324a3aed2ed0b5e0a9c001808f2b0a1af40368075007a0f1419e95831dde27bc5db459d8b3a002a3a1c643070a))) (q (ReplayFast.packedGroup 6 0x16040b1406f8b5e19e4261828f00060792004c4c306fe19dc47c847300120784001843b0986001457e86bd10521f6c29c8195140e23f2004c677098623e42318477000a01bc30d8645010600240ba8a8d09f60cc2004c8f908ee118c261800500de1914041861b0012031c120c9312b15031e35b800305c211cc2d78131015e0cc46ef8241002600740af81a50302484447b40098d6e000c17084c3000a091ca268f7911f201bc0048c42806f00dc6aa4009a66a23e423b84630c8a020c30d84730d6e000c17080050b5e04c4057932906621af4545881f001242347a18eb315b2137c4f340af870e27ac26c406f8caa000c35b82e100de310c231847708e602167d28a071bbe50848f7406f8452000c2d78247289a169c1c382888013000c994806f0d7a158441087c714ee002448e406f80064ca435e881f211a56245fc4027860a2d7a002c8f9000a306c26188f91922001403d84c311f211dc03b86b7000616bc1708079052219e4329861b065a1b5c04282290caa0e4c02d803b03ca0f9c057824d1e4e06c40df802101ea1d3cac080f32122415c664817d004e031c0378d3b062e211ca7b89b307a21d5a063c0030c6a242c063897886ff324447c400591f2130c64885af11f2001400183b501020b960f2955a85ab04dc16a84f50d2605ea16ac13709ed01b6398823d2741001626188f919220ed436b84c32afe00143988083042e377a002c2e52b0223e4261957f00064ca435b86bd103e423417089e306fe186c3668eed062613ec0369273000a4c6427c82d486ff08a432a85af114219e4144c37f0772407c7e38ffd1abe095c144406d9dda13ec635806c93c70b94abf800326521adc35e881f0f7a0b842d7866d11420da463989e3000a31b4a79949703122a0416a4c7380061adc170924b18da0c4c376958298db28b40c593fc98d749cc27cc137252a13e2540d27309e928b62d791812a2a0bfa172c8f90986324426188f915020ed400185af070e28b436b82e509b32db4358817b211213640c68c8305fd2286a4085a7289a4e82172c1b100061adc17280d512620c9c7818e331de217344504a81898623e40018a810769310e001893129912a062d78387145a42246214a2d8b5e1cc40418645145927ae1c38c430d2627aa516c5a7289a377a4f5c0e502f6134248ecd9b177d242634e8a808197032c9a944c38dae130a1e7d465079e241e636850118e9130e261937d13d5130e36b84c2876b0f141da44c389861704516890706162422261c91d098527ae48e904d0b82130a0f0c9eb03c131760058c5a98af0c1c5ad4b438d620e1c24c833a951b025c099953a923b1b5c48e800b11f22d0c62b4a1583220634268406d8a0a01b2509ca15151a0c1c5094c5b9c4a1bd45044c579c4a1bd482685cd1425310e3588387239524c6ac0800327861734726490b8006242c2e6893098471ac41c38d510b512de61a78bb2818f031c59c8b351f462caa5bad10517a9247647c891d16870d7496d4af78d62325a48ecaf7123a17344b549dd88d20d4c8ba8ed513b92bde185891d061e4a6231ac00324de2d0a261c4c30c6920ce419903a95cb155c71f4ad99dda4c7c4d64aab803612b21cfcd591aba0e7c8014a67a00a0e7c6af4a298d6e28a247cca6711f12a3e521830716c529de156905a94cf4bb435b8125145e175ca9f4a2f92f60c344864a2d861e25aa514c12524b92856182830b14591d0e38a8742940f006487649f18eee059a47cc9f10ba223e24dfc0a104911eb64df87ac93e323e42eb89b493c3187c80f49df8a8a48f2494c2a714c5247e0e69297257118d650a8307061e2a3c005892889870c2c182830d145e002c48f4003898618d400189be93bb432c1e049db8aae276a001c0030aae16bc4edcded1e71274e35e88210f661d7c91782ae8c6b130c31a87ac9063039c418853d023118d631a84c311f227062e889b48f5b27044da40ed8d121a44a6580ed00fa06343d649c18b7226c23a1c74303cd26fe2e985c117f9258e03c808108fd257e1b2856c91f3268c2e98b9a9037078c32747fd9efa5412261c6d709851ebe38a94ae8ebb0d6497a44c98c7e0f92261c0030992324400184c90f5e130c3ae800b209a389495e47af8b5e528a3d6c1e729211ea61ae85748ebb000c2648c9124b91d0e13382468cdf044c71646358b42000a2dfd395152d16861ae8d1c8b3b299493944c989861adc26480028b2f357c71c80fd1e0d147e00980150ae914761af8edb25011326092953f0bae16fc4d844c3a552000a25fcbf917e253d45f944b181a23a5a22cc4870a0a18d47878f170172035c760441d8436365220cc2a729c64d0a001c003076a000c1e2c5b30b9a26c21dacbf10b8226ba19bcaab06120c3c51441e183c227a216bd251191507862e08c9a82eb12749f2416993e227044f88c23137d046e08d8011023d052634784f0822f25bc4c140e380ee29da043c01b02cd01b6a358418807f126c34a400593be1734639400380064bb49ba92b700da001401f8191029206440b48086807f4bb4001806d0b5e0784976800300da001401f818301c60ed406893cc81c7000c0368005007e0c8c08b403f82ea4dd4976806d0006001401f80e282eb4bb4001806d0b5e07849ba92ed000601b400280e30c8611dc0bb83b1022f4bd4abf40e38b5e) (q (ReplayFast.packedGroup 6 0x12fc0e38a93195a2a541b88757152d12fe34e86b910421f8c703833d0a9225ec25f931b10052e0e5c1824a99e33bc47834a7797823a245d7495d8082003c008935c9067234c46c9239116d0a2e53b8bba81b333c406c80051a260a2a19fd0b924e50a2e36b925d067e004c0df82290d3a1ae4410875f0d6e0b9c5178833193a0a2c451d20b238520ce0d88923153622dc54881991d050a2e32a869d0d7220843af8c9d060a0c34a9f80b9113e20cc0188e351ac61764145433f83621a7435c88270fda1adc17392ab067e035471c8f0711463bc40eb91fb288520ce0d8875712ba3c1a19fc6b705ce40748e486b705ce1a7435c8a2f255608a432a88290fb60bac19f828b12462a6c45b8a911e662a4a19fd2ab1fce004433981e91cf50a2e34e86b910521f6c41387ed0e8e0c34a7b824123ca54fc44f81d723f6431c9f08031106605c40cd828b067d34ee44f830d116d344e00280d90bce1adc173901c9a1332440924cf181b21adc00282e719d70494664c5e7203933060fa8efc992f178480e40d98d6e0b9c06c8c9699372a540618e38992f001434e86b910421f8c0af8cdb0dae06c43188923116e2a6c645c1991e0d259649188b712ca2a520edc69d0d7220843f18cdb0f66076a318c30d253d0366002869d0d7220843f1849101b218c453b8bbb192e322c5d44c97893246c2645c6310d3a1ae436b8be511a626bc413879906e20cf41ad8b9518eb00c49eb46318d3a1ae441087e309221fe42a48cdb1c0e06fc19e89e7098b381c19e85490d3a0dc425f91cf15263a2454a44bf934e3a244d24491a522336c241d1792916071450440d98dae0362210c1db03bf2a5c549929d1529076e0e382ad134e3d7c4d440d9800a036446688b711a6076c45541978c622f2a06cc6b705ce001407780d90aee4dfc5e58bc90d3a1ae440f87bd211a20843fc87e30b36336c7038c1b03be2a5c5538a9301b614148b7917327220d1426282632116066c0cb842083bf15243b4869d053e200c8e7944103be26a206cc00501b226c45e68bf1153e076e0e38da881b3001434e86b910521f6c41387ed0a9e0dec14f84bf0922120c29c80d903b62f2c2828bf883b71a7435c88290e3e076c6e58093020512fe4d691cf17c9124634e80050336065c0ed8bcb17f2141425f437b92f6390c9ac41db90421f8c66d87f90b36209c3f681db0a9e207c0e38e37038221144d4849309220dec8964c73a9d65222636cd89048d294e30f931d23fe4c1c9b4865e9257113c52948f597420f4c5db48a5914a24ac47a4c6b889e36fa62ec8d9222a2f7a013c027153d310e1508a8694ef001434e86b910421fe43d9875f11a62a740af829f018a0abc8798a770ac206fc5ec8a6b067a0b6424e938b0d02279c53242b5890e1a7415a4c1b867215249688af9837e0cf44f342b58a9e1c241b98589056a36e2318cbbb22a62a7216bc2d7178118be54b8585861a250a1bdc54f0c5e0dec2c241db8a9e18c40ed495da88a257257bd1b917c92b6662e925c938b155c85944e98d6e13a20b4c16913891aa634d86a8951f1a84a794a518d3e2942546c5cb1bfd1d362ee874c88ab011422a42cb8596107a11cc25304712a262e4923694a31724a5542518b820942516cbbf11ae50ec5e74a0d941a4a42515c30b143d28361168c5a93cf54b49c492ba86830d042a5856293c7248c45b8199153525e651a830f128124c6034891d803e49ea485d0471fb2196c82848f98e5e058247bd17d2a72209a474c34d069623a2450cf4f2a291eb607c8eaa83bf124c0ef464583560dfa002c645000a23e42d087ac88af115c4bd465d8cba5462183c8a1141a0c1c54448a1861628aa41ad2e9153d20b638282fc85c703bc171475781de4dfa39dc33d2a5d194e0328e5287cf0f9c5ae4645800a4dd231ad131154515865ae84f9860a2a7226cc00b151d130e5e58f5f177511de0058a1288e72f047af8bd087cf0c244a443d18c3e45ba1dcc3692801077e3b480db19820af40dc825f03be1cec36f855309221d621bfd501066340040b042e5826a2c52171c6b705c623649bf8bd085af2a8c8a98bd08513187c4164241953e0c344a5423fa89a0bf20f0c3870aae294457b41938b8a418a0afd2031291031e215864e815f2b5c8f34005898623e46488005076902160c4883480130d4c20740058012001447c85af011d00de0f29514801319dc001800909860c9c00288f9260224c435b82e1072616bc0428fc1045219546ef944d00263c9c01b4085800600242618327000a23e498089310d6e0b847e0865507263d040fe8fc10452377c126944d001e00de01b8f82801323e4231847708e6130c0048677010a19dc47e4009898623e400280030d6e0b8433b846308ee11cc2d78ddf289a085c04b80af018e004c00e92d91e4e0022063c4771bbe51342318473049a3de400d8017001e39cc004c52500123bc40d880ef03263c22004caf90241001600488f9000a130c23483571d9101be67582d68013130c47c8c91076a130c47c8c91001100ee00e815e80130024336806e801301bc32286430c36130c004800511f200ec0638240807716bc041805f049a00ec01083ca818f04c40328fa5049901be26186b7000616bc00482e1000a23e433c828f05ca16bc261867900061cc4037951518864e84098823f145a) (ReplayFast.packedGroup 6 0x1434e86b910421ecc56c8a2d01922a5c14f830516ae194c9a884a30e120cf468e8bcc81931a7435c88210f664344243833d1a3a032414f8a6f0e122eaa064c4870282032454f84fd0e122a64329815294df347434e86b910521f6c14f830510061c242a28b5f1cd2194c5fe952717b528b641087c7176a2a541828b550ca62edc27e8d9a88431de421080050d3a1ae441087f90fc62ee45e48be51d12121c2a48e0719b62e9ca62833d037e2d6c506c9e70459108634e87790842001456c86b910421fe460d806b17762f2c24388bc90b72a547af8a96884310843bc80050d3a1ae441087c7141a28b45e58ba90ac2194c42d4a2d8d3a1ae441087b30fc6152466d81df055a0c144018a2b176a2d542478653176d130e0ef8a9c884302e4002869d0ef21ae441087b30fc6130c2108cda94571ae441087b31d123d7c5d149e1893629bc85a475da3b24bd419e8df90fc61f1c703875c8ef3030406784b506ca030434e80050d7220843e380cf1d2e12d419e92d10eba1de45f2475da6ae1d744b2cba917ca2f2c42dccf717b11de635b949901821a7400286b910521f6c067885b12ca1de45e5847717f214147b94965800a1ae441087f924da2e5460d822c90b71a7400286b910521f6c41087c7019e216c3bc8bcb17f253645d4485b971e2e2c5cf85051d2e334c5c848599ce6544c56c48338886113c88b865f0cca14e4283883290a3216442d8b9b1716438c70b8d2722ba19940b884231067188c88c47798d3a001435c88210fc6033c2a492d127220cf42568e73090a2834401951315251c7e1858a968a972a5c248c30b146d0a2e2f38ad482a70a7c62140c181822ce406088d702a603049134153851603042488bf31542001434e86b910421adc8c58153177e28b488a8bdd26821b620a9c0050d3a1ae440f87bd243a4adc0a98c07179e307c5ee449181822a84060828b180621d443989b3000a1a7435c881f0f7a1da441087b30ebe1f8c14f8cd5038e462c18292ad0d02152c2a68c9d067a29ac05c80bb177e1b7c2598e730ef21a4c24c8bdd27262f3c15e82bb098227bc12f817d06390a2e06080050d6e0b9c1458ceb17e50a2e06080050d3a1ae455089b310421d7c34e8005053e473c0e3918b055e4ab434080b9018a0cf45df86d7096639cc5f48c070d263a645ee40d9945629ea060c0d90182065e8fa8a7a82a7126c8a689c70a364c22080c12508d22b4a06cc0c1000a264406c86bf103e423441386e71676214c4288a7b167e47fc30f931d260e09540be865f050a105ca0740d981821adc173800501b233ac59a40d9932229ec2a481c70461030606081011a750306080925d051604040cb80d9000a1a7435c88270fda124434e86b910521c7c41387ed10421ecc3af86b705ce28bc06a935b04820304419830d152a2a440618031020633640a9800f1b3920ce4a08d131245030606a86b705ce17740f08e3d0c5e03044b24491945e4d6c572824085170364831810182020a2c188c8b1061622da145c1010516001434e86b9104e1fb4455935b11aa065c37386b705ce237430f931d0cbe09ec21d901d0bba231c57f88c9291215ac76442d78a722b5c0b8872c8517040406c88d882030a2c08080d905ae33e4188883302020a2c16b897b06231a741858a3522a6445462d8a37268228e216bc00505ae124411481410d3a1ae440f908d104e1b9c427897b109a2a9c8ff861f263a4c1c18a83170cbe0a143c0831089230b5c06c8aa285af1adc06c819705160404002869d0d72209c3f688210ebe0b9c16b849126b631744f08d13171a2f14018931d1abe09ec8a24d138d3a1adc062905b193a0cf40df8674993701ac876948893c30784600864b13c1317634e86b9103e1da414f94410a5e423441386e718ba1d5c5c78bb510ca2f54221911523fe4c74983817d062e0a1428b4c5d8d3a1ae441387ed26b64ecc5de91531799124634e86b9103e423441386e709210b5e34e8bc105ae31749a0863496870a0451b46e1931a0b8ea448e312a5907862ee81e0820303640cb82e30282001434e86b9103e423441386e70fda12449ad8101153e1b84419ca0928fe2a9a370c84d109e08a49808a91154e110c8ff931d062e0c6418a82850dc1040635b82e70616040495b8757146d04060cb86b705ce036417180050d3a1ae441387ed0dce207c846849126b620a438f876925124adc08081cf1e89040614f869d037e0ab408080db17aa2f345d1861f0ae22bfc5c74491908a211c4bd830b14a626e2171d2b705c50a2e06c921c820304040f882bc832f0a2c24880050d3a1ae441087e3032d124614580d9000a1a7435c88270fda2d0c5fa89af26b62fc2145c0d9000a1a744198491000a1a7435c88210fc6336c14580d90c62152435b82e728f6035464d4491800a0364248869d10671ae441087e310651246002828b0d3a1ae441087e31c0e0cf41b88490897f17d474a44918d6e0b9c3ab862e85170364002869d0d72209c3f688210fc612fc5fa89af26b62fc45a1819791a60014248828b032d2d0e46986b705ce2d0c3ab8bca96872d0c9c644bf81b2001434e86b910421f8c25f8833906622aa25fc005097d29de35c88210fc6381c19e8cdb037e15243fc8a7713ce290a25fc69d0d7220843f18e07067a336c0df85490ff21adc173849113ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1419c86b910421fe42a4881f04ba0c34184884d15320f4c0dd8497054a1d6212ec69d25a20d1419c86b910421fe42a4884112462514182880307a6125c0ddc59b2706119412e81ba85130b84664420f8d6e4f520e0c12508d247b2064c0cf10b102fe10584fe806b033c322400d806a003406480050382497435b82e10d3a1aec41387ed03da4ecc2ab80bf0d3a1aec41087b3061a2a545488a9714ae4404a7b40bf8d6e0b8434e86bb1042209c3f681ed27661b9c3d9893d1286210c42089411246253c48684871006110c2a985551ebe02fc9258b13263a145413e8285225907b61e7830d0e822a8a0e0c035001a03240608005038254fcabe869d0d76209c37394f703bf492c83181db8c3e34020e0c0d11c35054e2478b90806b1b5c01a40bd978254e45e2400d82a600d406480050d3a1aec41087e302be497400681db08422a52006c2290d3a1aec41087f90f66207c2a4859b25a20cf40e081ed12462a5c42681df152a02f42338487068e10241848759079a0a8c2329383001a097410741ed8d3a4dca0e0c7b30d3a130a0a9c0c101921a7400280d1096a0cf4057d2d102bd00d601a80c9018203d400280af02a62a6c54b8a911546113c1448aa682a71a7435c881f0ed20a7ca2086b910521f6c41386e72a7e0c348f28943108620cc4a740af800a02bc0a9869d0d72207c3de88270fda20843d981c1152e2a4454a90d1056a0cf496d8a9e83831a7414f86b910420c341fb91c3128617643bc4153815e001434e86b902a62a6c54b8a91124620a43ed881f211a20843e383090e222a1c54c873f09f6431c9258a9322de0d7c96d8e4282a7001434e86b910521f6c40f908d2a7e0c348f289371286054c49f835f25b6492c766824082a7001422290c721aa13ec39f8944815f001434e86b9104202bc2d5877115222a748da8a94815f001434e86b910521f6c41087c70fc602bc4918a9b152e2a74703833d0e222a640688e72815f001434e86b9103e1da414f9441211a20843f1953f061a47940af8943108615241a08cdb0382492c40191730a0a11042498319062e02bc228912c806b032434e80c1000a00d435d88270fda1b9c0f681530c424934311892315362a5c54a8aa3153e121c1878dbf09fe54a49ad87090612114c151902a8c470a7c1fbd1c304820c341fb87088c431a7435d88290fb6209c3f688210f6653dc8e1862112462a6c54b8aa31ebe054470b46218cde0c342ee83cf921a253c9ad894a82a70304064803503da0014abe83591d8a1adca7b930104820b842a7869d0d76209c37388210ff2054c7fe8971154507b634e80050d7620a43ed8821104e07b42d58ad90ee2248c54d8a97109e213454e8a95154650dc05e8549090e0d1c40a81510546490484585390dbe188c310850708a646620f6c0052afa1a7435d88290fb620843f194f702be1524703833d1d8a054c54d8a971546549c54c415390060c344a1848f128900d606480c1000a00d42f383cf0d3a1ae441086b70cde2a5c54a94370ef20cf414e815325b607b412082e11a8225ea337c69d053e46fc3bc8584879f179c1ac94a1260219bc80e403581921a74002803508d20f3c35c88210fc616ac3b8892315362a5c54e8e0706120cf40a88a87211613ec4a884088ee31f0c90345ab8f66057c2a484c390b60a7c186881523860fde2438942879f001476a877122ea277424290b90bc225440a98709079e300201ac0c90d3a001401a85ab0d7220843d984c310a20fdc0af48518d3a4dcc90347c38fc60ab466d45ab8d6e0b8474b869d0d7238e441088290f8e1f6c4b285ab053e248c54d8a9715320544a1c45ab8a921f8c40a8e07090a34f201ac0c90d3a001405c80350d7220843d9815f03be0fde51591be806b032456c822907261a7406080f5000a1ae43e188210222043c66580170fc640746af8de102be178401a88511c0e336c0f5897b07ee16aa428c69d0a9218c484d47c381921a7400286b70d7220843f1815f0a92336c2b1833d1d8a0b843188f0712462a6c54b8a99028e12523bcc7b3090e43444ef88148e8325ec9ad8a9e88433844548437f835601940b340c9819203040d586b7019a0dfa16bc0cf06ca12d2064c7790d3a030400286b910421ecc3e3842101920b5c5dc8bc91726295c5d384870d6e04948688f5f067a02e4516898d2a5e3b2495d81a917ae0f7424042d781921084002869d0ef21ae441487db103e1da441386e70282030407a86b70e821f0c09282d700d622f43428487288221945c78bd10886113c525865e89b3188c42842d7800a1ae441487db104e1b9c0a080c101ea002c26c90450886113c32f8665209a14e431180950502212442582d694971994311853910a3025416b47c38d3a1de400286b910421ecc06480c101ea209c37388290fb610843a08a6f017205043e18b8f17462a5c9f08a4b060a0654a3b47c38d3a1ae441087b3105203d424390d1067a21443e18a571765214634e86b910521f6c41386e710a22a4496d829f0e122e5a537cf5f1bf6416a3a0c1410d6e2ed44318861171a04944198bc0819310843bc80c917722f2424380050d3a1ae441087b321a20cf43a04a2d8016315c51d4741800a2a6c14f87091a3a2f9a064c4210192001434e86b910521f6c06080cd15b22b4c3a0898c819310843bc80c1019a) (ReplayFast.packedGroup 6 0x489a0a3c135286502f6006869d0182001405e8c03028e43dc5df81c10356095c4c68aa101721aec14f8821104e462c3af87b30dce4b3c1578bdd037e122490b8c7284af00340e081470182301c87b8bbf017a1a740028bad04ae2a8435d829f1042209c40f918b0f661f1c373934117ba12243ac8545180606ac8c692c7067a0d2427d856d173249942ee843b2452197a12bc00d0182051c87b8bbf175a2fcc1a7800d0d3a001455086bb10421f8c0f6d5332845070605e921c837711246938e1722ba1994211825702e244620a3c00d0d3a03040028bcf028e2fa40d581bb131a02e406786bb0dd22efa0ddc00d179e051c5f480c1000a1adc0dd82d7177e301c61880b90c8906ee0068bad179e051c5f4869d0182001435b8bf3006a3a245df4147801a02f4601887510e6050434e80c101ea001435c882710521b9c3ed8147175a01aca768bbf001a02f460180050d3a1ae441487db0182033c9ab898d1732065493541479c2e11248ae8d2702e219942818257223102f636b800d018202f487b8bbf0d3a001435b8be90d7220843f18147175a01ac080926117e61a042448bdd02ea1d543988d532911051e34e800d0d6e001406080bd21ee2efc744814717e502f60068bcf0dae003434e80c1000a2fa435c80bd175a01ac0dd94ed177d06ee34e80050d7220a43ed80cf131a301c0ca8e22817b00340028be910ea21cc0a080c101ea301c34e86b910521f6c40f908d0a0a45cc8b792d70a6a0c6418b842308961cb205bc48921e6463405c873a815f1aec0dd8820801b003492e800d015e03041928288801b003405b80af000a030405e94a90382487434e86bb104e1fb40f6869d000a1aec40f908d104e1b9c41087f90f66418c8e1924b0c3e2a0c77181dd0e72197c27d8319062e026421d841704ba0a8ca9f918d067a0e5420490cb1972401408684d083db49340f6425d8a5e12dc26d851710820c3442641c18182003405b80bd015e0014144806b0356059c05c94a90d3a1aec19c825d2682070212ec69d0d7620843d9837b04ba43cc5f1437ba1e62f7a19ccbc104ba2f12144c6b7015e1b6208dd287257502f60578005017a1a740af90630d76209ca9c924a817b02dc00680af0182001487b811b00d61a7435d8827017a0a245fa825d17f10a268da92d109d20cf464740bd817a2eea0e0c63504ba267a08dc0c1001a02dc002869d0d7620843fc87e3023607049678289056b15249688af919b50a265f28ca317b1070634e86bb10421fe460d8560823743dc1448bba815f02bc36b8ad8815f1b5c057800d016e1a7400294a90d6e07048f391c30d72208440f908d2392046c92582a31c261224a3593ff0bf2537a151d2231531046e24e924b0236423c27d895109e1046e30d862d04821ac496d85570bb2169400d944d23020922057c0af000a030400680b702361a7400286b702be470c2a491b50d720ce4a9f88270fda0b843188c97056902be00280c1001a02dc08d8499095a0cf434e80ae82371a7487b86d702361aec41081bb17ca2f646518bba83771fe460d411b82ea1d543989489037e1a7435d88210fc61d7c3d987f919b62a745dd85610f260a8a05bc0b724ba030408d80b703760c9634e800508fa33e412e86ba83bf153c316935883771b5c08d40b7837602dc006811b0d3a0014a7b832502be0deca9f86b9104e1b9c36b81de86f7078436b869d0d76209c3f681ec864b470c34e80050abd06ee08d80b7001a1a7406080050d6e0dec0dd81250d76001441087b30ff20734192825d17662f145f18817173d0c965e08b9b175e205c5ef425d903e423441386e7064907360e68519093a0fdc94b925683771a7436b81e10d76208440f81bb0ff242345498bb3175e2eac1fb8d9715060a7c5d284dd0e1106ee36b8821104e207c3fc86e7211a0fdc12e83ff03760c9630f8325150506ee5518bdf03762ff21ffcbe318162c6460043f7a682073431a9349004d0dee08d80b704521a74002837b17522a4c42f885d17661aec8f58827103e1b9c84686d714a629da1bdc11b018202dc002837a879f0d2c8f0437b8d3a1b5c1848bf917ea1aec30f8827211e1b9c192c4fb24b10c26192830886b3187c6d04309a39a0a2205bc11b001a0dc419e80c121ee1a7400294f724964de40af83592a7e1b5c83180b703b5097641087f921ee23d412e4289952a47ac4d341bb8a9e122471b41478512049208dcad90d3a001435c88290fb620843d987a5061208a406080f529ee06eca9f91e727c2046c8e1834906f612aa08dd4f72a7e479c22280c109620654a7b80c10d6e0b8480a811b266a48ec8068ecf07a6051c4a2437ba18e11149f083ff02a2289a0ddc3090d3a001435c88270fda00340dd86b703c20a240f6434795260c145a943418f0e2a62184c6b7054a06ea15ac37b153d0a9668486d884bb2ef47d78bc4804700f401141bb95b2003434e80c1000a06ec12e815f23863a24a7b425d81ea1a7435c88290fb6209c373814104ba2f94437886d17762ea454e8561054a2fd46938e170892518421184d8854b1a7435c88210ff21ecc3af82a30172194c5ec924317f10a8e64e84a521e606fc242868117b205d416c938b0a420f3439893810c09097634e86b910421f8c26241bb8452030400690f70d3a0014a7b815f25a20cf4762869d25a2)) (q (ReplayFast.packedGroup 6 0xa9c62d40238d6e008c36c805f19221adc01186d90046017c9708ad880bf1adc01194991289014e0328a708047289439f894508821adc029805f027a15cc34886890e86008c17489ed2805008e03280cd0045017e62d80538e7e251422088df0d6e014c537805f027a15cc17480ec827b0d74512405f835604f2029c94508820a9c51283930e7e14bc46f86b7123e292c11483eb00be0d742b9868f05d222cc3a1900d29220c8403284611bc24054046805280bf06ac0738f67083205dc02f8b050495289636b88df0d6e289436b86b70cea25140d5808694ef27fc2b94087819a021a537c2a7149711f435f881f211a20843fc934b14c620d239fd48d06ba1cfa516c4a326251cfe4a285590d6e238439f4a2b9a022b44513c61b281128962f982e92039284624c8ea08993156430b84c9283527b63a186b529f652440c69405231e091a4a2c441128a237c35f8821103e1fe484692272496472449482408827104c30849dd801e04824ddc0d312f9259635a93391c4d110600686b712ca11044ee86d8888326ec4b286b70dae11044c849bb93da25944dd800d22ce0c9c35b82e113724fa47f849ed801a27444f6948d067a237c34e86b910421ecc508830b1bee3e5a508ca99231a4c4a4f6c965291a316c09a89fe93bf3dc40f78fa893bb156447049bb937600324e8c365291926ee4dd86b712ca11061708723088252344e880151cf6477c7188297003e059a4e8c2e10e46110414a950293771adc2ac88e112c924ce186893292230c3448849259e8a357c0fd8fc69237246c185892492e30c3c1868a1092cb00344a2d48d24ba47244a0c01b1a6124be0c58082922b3d047c181ef1f81241e090811d030203ca480c58f11d7135c6b348e780360932134c2690531238e9e0816691c344e409248df8b5e1c8c00248bda0fa3d0245dc63d0eb6519ca2684d70b4d21ce0fc8f7e90b7017c92f485995f6103a1dec3bd081d21464b19232909b3fbc8c386149083156c7de483387be020a401d447100520466d28cda90074f4c30a47c3976230141e98be08f5b178433c47938c3a0f4c75c4779935e26944b089a68ee35134a37475d83ae2dea1fbc5dd07ed1d060f58d168e7f17cc39144c59022385a152cd4d098a0a9239dc95508151ce623083c28ca7194c60747339c16337a396c34f26e11c861f2861482b735ec0ad8d3088a3005c69844238846114221bc43729a101c632f843b00e11c4648a8bee8e1f18f4384c55b14491bfe909862d278a20da110c07d04424e8237bcc83162a063417f44d985fa4e84196420d841a26ec07c88ba892713642498ce28887110c66646e991c2551447246b196560c545a945f9a50610322d5c183289113ae0409274882b17e42d5439b882a13ac823839b208119762248dac8ca7194c32e8c608cdf4efc5e2465d86920d34625465386960d3461c4645a322324a310c5250c41188e21786148c43157c80d436b87c60daa2fcc907192a13f464045ab920e32822afcc551952326427e8c888aab187c84c455389121d62221c4431be9145672e87ad1b19140e0f88f9a89ff137c6bf44d99c4203f407d8e0e898b0e8c1ce8fd4841b36641068e448987130c222844f13a1130e4f68447139512c66a78fe3073a3f72076c55701d9125e1a68b2686ff0dfc24b83a10746363224bcd83074a41b2249d3dd19e911fe31e946716ce1d6a229c63d1e690c268278eb706123632228c8e711be1124471444b9ea23e3c0f88d6a88870e746f444238846240422388ea888351346b7941a84af05a480e408984ae0222211c445089e23ba210d0051f26357a0e5c6f703950ffe9d2861287ef42ec2c78d66873f3c946c680fb1d550dfe8279047074e35c21bdc37b1cea34840fa8f3a86f73dfc6168f2c867334847b1839d1ead009619c81f500490ce671580f91cf9040e1b38102864b34cc7ca839d1f350c5e7e28fc30732350a184c3a3228e41b216bcc151826306461042a59a8e0e546a44257985e095a0f0c39f03c1040e76181031dfe3572144c0a70081097632e90791fd6196c83641e19ac6405c1ce9006839b07340f040bd817a3ff212bcc2b1869078663b8ca70a1e1c3a0e6cadf191a1c3a081cebb072a355a064c0ab08fd03068048f8b0afa408a05ecd5f07324012057c5390e42040a044cc29186501c63f187f91c0e4b2c9c14055819e0dfa01acba7069e2ee2006c00d1672003406c800d032e02f4060852f01ea06ac01a806b07de050411486b705c23c1c6f0808900aa1bfc3998070806b003412b80af006a001406481e116521afc41386e716562cec0ed8b3e8193003412b80bd006a001457e86bb10421fe40e680c92659095e36b80bc81932cac1e98b30806b00d405e800d018200140cb86b726521aec41087b30c8a02e45968f5f165d02be002800d006a032459a819701b202bc34b8b3e81932cd45958b3f0d2e0c2201ac0c1001a02f40cb86b721ee00d205ec0c9017a0034060800515b22ccc53d8b2d060a0c34591892f259e328c59840c98182003405e825706be03240cb4257817a003400286bf10421fe43f18b3515b215247038cdb067a06fc4f38196817b00340cb80bd0d6e0a9456c40bd801a03040028b2b166a29ec8fa8961165a43dc994875d25a20d2c594400d817a00349a541c18d0212a205ec0bd001a) (q (ReplayFast.packedGroup 6 0x44dc9e483e107be3b241708a7324da00540f0838b21821832046c987291101461de800d0d6e15740288469011a16bc1e28168811b01d400683bd00a211b435b846908e2316c476843b08fe19dc335808d05ce01046b18fcb0d6e0b9c2ae81d11e920bc40fd89772ac2045a046c46d11da11c422f846914e202340ae81e907161a44107899920f2417c83b8fa10b06105223fc3bd0ce201421e2c55b08fd083e4768691133248c20aec61528421ddc508408d942206944194051801a0ef402885af00ea0f142ad89c308fd01461de86d718b61adc03a800d077a1574170805114e6083c2f8946707be1d6ca10944d011a019c20789ff003e00545258c83162e02a48f7408d8eb64e1421e8dd9159d01462ae81d10d6e0b8403a800d077a316c47686bf10521f6c1f7814114e229cc2f890171e920bc40ae8ff300ce033450881e91b4e378c4f881951f12010c0468051049e14d401487810df1057680b84eb270a447c0ae90210cf214c43a58f0a94e7270c03a4a718eb6519c508942107be1dda525c01f26c9261e03391fc8ba7261c18585d2944b007c4c649c380ce46921ded21d00ea1adc1de806b14960b9c4e18357191d270e35b855d0bea270c80e43bd8d6e292c1738295243a1574512901d0bea119c538800f077929c60e88f45124a522a537ce7b08ad292e90e807503562842030c40b0c22185c0309162886f10dc3084a2d80d60b8ca969489131a086491991c6944f274c06288b091db276434788ec89570d3c95184aa88d711ac8874a258b9a171435b855d1e32261a50cc55b201620ca508c0cd26c927661f0938a9067184c3089421106523b61f08edd1a6e04d416a90c48eab06fc1898cef0ac906ee41487db104e1b9c41087a50e2606ea0cbc135159d064e09a80d313fe39ca03ac197032647240068075032e16cc120419791da00343aa91c913b2065a4f6c0691a612766925869d0d76209c373925d20c6086c4b88e290cc20c4c13d871922fe0c024b8d25d0c361894a0b82408eab497436b875511da25c48e491e5001a2744189924b1eea140491149d184364bcc38c83010cda45fa4b8ca850d76207c84691c924962a6c0068a9911f229ea3aac00d11da497402e91c880c70f8424e87552312356c0c589710816018c041912329fd25c633594ff15d9256e10d84d892b313ec6554957879a4b224a9c06906ae36ba4a5c61b282d24e6a358a271b3d24d64b881511d3d01761f0949525c61a3c02e492d8436505c32484d892330d3c4ec49139ec239bc3f048eda9ee23b418691a711da0c3455388ed013e06fc006830d22fa398454f8821194a47243f19417043615a4324833d069e13649d391c291db254c34b809f037e23b4002917d213620842a487e30ebe2a8449a8569193a07b419e80b9096a2562476c09f037e398447685c50b9a244c4a5925d29764722476c09f037e398434b917d2136208441386830fc61d7c3738569067a0d3c49182af017212d418585451232255c49c821b0e4a52ec30d895b240a12a613d8dde86670d6c25a409f8046057ca7b88ed23920a9c92e8003013e18bc34d84a9125a470c228922713a2479c96886b92496207c84688210ff214144f7917325ae0ccc1898fab08c927469258003125a470c36b9063244e152434d861f12e60a8c762833d25a125ce2878e46925b1a6c74444a9a39249744768003069651f477a922708a2470a04fd1c924ba23b4001809f12c2470c228924b244e4724153800323ce25848e18e5f0a8a1adc34b909b25a218c419e8a11116e248c0d882e91915027e8e4925d11da000c04f922724961a5c968833d069e0dc48e14149869e12a204fc2a71a6235ec38c9069013e062409d95210a360f8c0a448ed91da53da478c62512d123b6006925d239241a410d845104f6470c1a78e63048251bca5d924b0c36418c34b93ee913b227449648e9869a3bd21a8c54706a1239647688f106922392374c8e90dd1248621d892092d316dc82c470f8bc21c3a354c4b70d511166350845880bb01746128c10928b00444c249418d424a2a490c4fb1fbd027e04f947888a3086c4a084511ce64e74348928f1af507b63f181ec923f071c956490f84361c949d0900b07fd23e68d0946b0626186c97945ff8c3e17fa46fc34918e92276185830d12410e06a8883808e7f189468045d38ba617149cb45d392e6174c5394381a18e11141a593910a0214141fc8381075117f60e38a1883db0d3c0f64133869e15a2076c969061a2c3202fc89d061e243a011c02300be155c71f80ed0046155c02f85730266106600d8b828267008c07685570ae6007c09995490bf904ce011855700be15cc20c801f25561adc2fe91df04321b6439f807f026623e239fc06502ce41ec126441980464aac2ab85730832503414c80a9010e17f607691c88833008c2ab805f11ce15ca076c0230aae017c2b984412556237c153902f003e006c125824d1c62121400d833d02ce1afc41087b30bf9017e076841918b61104011805f0d6e0ba44e886b32556237caa1831326964ddc67c44198046110402f855725ce316a076c05f01da497456c813d819e06ac04384b481db274402fc0230ae2008c95588df01da110402f934b262633e49a6847d08ae0d24a3f8a3281db5234011844111be0cf402fc6bf10421ecc5168485205e) (ReplayFast.packedGroup 6 0x2bec9e441c18ace1ee40e0492b8d42187c97f49138802428496e83668147028ca6d49078a1a1342470c6a70d3e2d3a406cf9b1fc607d46c147758a0a2982333c4291da5177e26d8524844b089447044b1879a186c6b38aa08887064437743f58d56436a1c7c61b15bd0dee247850f035d0d6635182b9277243fa192c62d12250bc618993d885af1a0c66a4269800a478a11dc005263908869c2826880af015c1fa91c880af1b5402b86d31862126424d86930d160bc416e86c71966251440684b5044208ec1b08479084242b46da423b83a20a5429282d71f923d1c11d835a8443002c11042f180ae1b5424c849b0d261a3c17883251626048c0bf813b25ea0e3cabe837b01021b4c5b3835886f71a3c34583850bc6168a1acc6d31862126c345833d0daa12643478485128a00840f2844322f60dec5c58a9106b22e421bdc4790a4a0dec261906b1ec6395c1568a8a88870dec4fc89cd13e627d44f48e8713c90e3e3bb90e128425332192c2f10d1e1c94abd832509361a3c2f1922b09ae0dba192c6d50da630c44a28479269a126424d89d903a20a542928fe908ae199c4958d8503f63d92178cc3100ae0bc4199957d172a1b4c24d8693090a2e6c9a6953f162624b497a8b8b17222e64091833d18590bc602b957d00ae0e4c192811509324c3c36a86d30aee11e43c68cb90b22467401082f086731ddc92e43258932251448342f1867212c422181b90649015e02b86d50361015e25a80570bbe1a4c1788b671c62160417e954a85e31264618805700420cf424d8485049a0bc21acc38f038e26e44d9835913690e3e2b493710fc2316460342f18bbe16bc178435b97ea26bc1408a3c85e34a4422b847d19f2059417881230ad21f843e28f3b05022d0c3ba8a3880af30c42bb849909361b549db81b1216212d43698a6d07ea05940988123036a533c0558c3525ca310c30d92ef07ca00841ad838916be0b5c1c7823b184e307402b8c16871f3dbc7ac8d231eba0e3c79e4c4389361a3c915836f0df2135a61ad1e9001530c625a8021289d27f610d91ba84731ac456541f7a7d607dc10081f91ef507de6a281f71a5906e60dc823903de51ca32cc6590af607dc4fe4a5b8022059a4b6c2f129162a740e18a3c92b71354268849d2185253e4a7819917d522ee2e4861f207d1c1614a8c110e0a092a307c1170b5e001400188bb25be013c30748bb81a61a2c25744198042106208bc0d3022e1afc41087e311760cf425a48bb8ad2381c2a8caa1038e26ca111c00b044508ee4ad896c822f1d6c52d855b11761acc153869501a6121410d8225007e1b5c973852528ce0f3431e84b521a6048c7e786bf10421f1c27381170476154252dc8bb14b61acc2ad8c312ab200fc3224c31a2c21acc24d849902d20ef252dc55b0c7a1d6c76e8c3102d2460c8d885e114b530c62ad863d1dba05a44ba48bb8ab618f4a3388bb0eb5296e3458499108122eea26804f25be135c2d6868b22c119162f0860f0d6622ea037c64500de31fa112c1d10dae089452d85e7185f00846c0437f86fe0dd475b42258016089252dc6d3024a07424ecca8b0616296a29dcd7b0d225252030c3e113b234dc16a868f0a760182616c54908ea0f543e487cb0fba1e9c2b18657269d30ae2e3834b1a02352c2b44c29869e17242534c258a0a121c69a4c218b6e151c2c44c1b9042207c3e3908d1271306606a8e18982b0bdc09f464580de1912609cc131161304603e8c1098270a0446c4c1180ee0a62607c21904952e0e9e189b896f726a45a1cb4317a12d9e04091b294e7059c539816496bf1e3400d86d5160a059a58cd4cf00fa42a2012c515004a34cc58bc1f71a9d2c4e74782fe960b4edc9124221844204ec8674aff9c3a344407c8e6a95fb0e248024a6d82ce29560b2817f289124ae4958445088e29b2495c92b14a92be6215865095bf000c194467d8cfa43ea56bc68929f52b4e1258e3104991e760a28eaf028a1e7470a431f863e0932568c71521260bf255fc68f1c7d2a1628090fd21e529ce0bf94ce944b289476442a5a7da0a923cbc79710151cfe2dd873e94e315641ff4a4b95da102a507c5050a66282e789923e937718948e24957826a0c0c4ab9188931752c426a497789121b8a4bac6b30eb6460c695496f9d924f2419e83cd21dd256e0e381c5141522be253949d1d71229ea969489067a09949198ec8901b1b4c25a802100360054126824b1c6204822fecbd11e1e302a0e4c1c90bfa25d20e4c1c50392262a08bc11712de071450745f98bf211e2168c1e705a111b623688a7038e22ba285c5b1101a186223fc5c708fd097e2d88f610c4a455c7ad87e10fc6097c8468809247e197c330850b223522a606989ff0965019e1ab80671b5d20ce1a68abe8f0347dc5b746f986c235d2306c44f1281037606e916e8907314c1a78c6888ff113ca17446d839222a2229d00b0b4910569ff8a98878b1a5c95743bda8ce42ec22942f18aba120a107d00b0c25078633d8f1c814f029c207416980ca26ea0aec34d06962e82038c61f00e101461ad92f4809f003403a83bd00a201ac02792e5051e19b44ad86910e49013e03a805100d608a41de865502821adc193815d08d249b42e586710cee52246ca8013289a0b847938de31fe63e247e5825f009d057603a800d077a014435b808d0ce6)))) (q (q (ReplayFast.packedGroup 6 0x157454a91cf0ef112ae34b83d9001a0d3c7319535220a208482d87e30f6612ac1568aa30e1e2a7a1ecc04f001a01d40e2855d17662e9c5198b2b23522e84882881f211a0ed45a986b116ee468427d8ba518622eac2d9882b0ef10ed65308ba50a022d34348840486db172c4744263a2fa20a43ed8505218e207c3de93051eea098c34b8a8f0f224f4488b836d07b107169f986f50eca071406981c51b8a0ed220ac5cd0b8a26d21dac30b076a17142d981c504522a8c3078834876b07140c9830b15163dd418983b505fe1a4c45443b5838a0c2c54d819302462a5c24a8a98861f2b4c73941c5845211f40e2830f06162a6c1148a9729264c4a0e2c1c500060c2c54d830f0452248c5538a95191a2b641da8c5b00c20a9c20a41c58f1a0714114847d26264d3434b85cb241e1ae23c6c2290f1a1714027830b076b4c4c4b08a92838b0034387804f0aba0ed42d98e61038a1de21dac55d177a2eac1da89608f1b26d42e6804f178225845d747658452497211cc2390d622dc2056c0ad0bf11cce3998afe8ec749543a4c07502bd1aa657b85c9129d0c1e1578307018a230a19dc227239107fe0108013078507e6349833a83e72d143548c8883e307c40f98cc303f2370a0f9c1ff03e504ee03c919e80f7127409d4041808201ec1c541c1838e0d3c15787630eca1f9c0e04627838e1eea102c38d0f1905e614f86a70ed21f3c71b82bd0b12121406b94c08003075c14f86a70a8e071c66a87e10fd61da43e787490ece0ae415e85871842080c1028c9d02f2098c313828501f20002654c1d71eb5210635988408b6b16c42da8b9a96270a0452041cb8396509a538c559162629c263bc13518ed329e550800519b50136162804c994b1a7c22789ba9947113c6dd8db299431f3c6104a0f87c255e46ad46399782269c2e4917d1042207c3f187c7211a2a545b591c319aa29842a2868112722eda31bc44f141d052e34d86b910521f6c40f908d1c464c14873850529ae18e431b814b0a65068e247850f28d248fc41b87e30f8e068c5b74c99861a25ea569c13521a5288656981668b3b1a74510433f867e1672580c061160108ee2fb823a8f231a6c3c84c978ab642ca635c5bb18d505ce158804e825705cc095406180c223b260ac18918293256323915a9927151c1a79124992304f41744a4d8bb62932646c00322f928ae2a78cd68f4f1b9c3d387e728c60d2c2a28a2a8cdb19b456d4c8182ee4f6205bc7b30f8e02da625c55b254d305e00186be93d30a3c4f44b0d850226e2502cc131155280e50189dd140920b60bb882c814f003c0208015014d2bd62e481c70ad233a41574ae9857a1da43f04adb96de1f8c40487e1211a18948f8942d247e4ea433049d7818a275c75145b98c4a16e498b4a759146248a3d6c0970f59288e30f87748bcf2bd457485e7159127e693b8b1a92d335f4011433f806e0cfa4afc5db0aae257a1a8c5c70c4a0d4456d865e915b17a4625467383a2027a336c9691e9a3af22f3ccd315410dd6268858f06e9148e2f285e683e707cc66241f19b92373c0f88cce89db0a9ca2a4471824a4952236ccd11e8d030635a80c0806f1b5c01b8c1724b90b5651189f914ea070c586425788da22b2060c2d326860ba201bc2d507ba320427683e10da6095c336828f0e6219cc0c8817b0a460f5c180803705c25134006944701823e1a12bcc8109da1b4c64581cf004201a46ef840f042e11a4338847115da19ac333817b07ae00dc1708256991701a41264c8180ba49cc16ac06905aa102c9fd89e915d931fe09a861f297a4e0c10583cd18ef47741814c75842e2792457c61f115d31cea0b8aa098c3148416c4ab1a016505a3cfcab10f3d0d561aa802298bb089c0e7802298b304d47d24b01844e2c040064c578a5e48725a6c48918352d2e550800525a12d261138cf89687075c7c349fb969a2d2430e8b4a93bb27ec50148b980ca092245acd6503ea3f322e9c3b3071906ee14a81d112da33e40dd830b1e7608c6140897a837725b467c92912642174c45c88b501ea398451f8a0915b2156c62d830d15e228ec42486bf046206ec3408a3311da28e460d847c916b25b40e888b4917325b40e888b511724c842e98cf9252225b422b8e61141219fc57880b918b620d498981ab1d0a059c51c848918b227745a18c5693bb0b844ee4c5992da174c0e885f51ed52d0e1538a4722fa27bc0aa91511685315e4b681d118ab0a5479d48b983a24c8467c929112da22d45048af125ea43dc19e83c5065d22d61748f44915b22d445c81c31159174e2e99320818303045ff48e18d322382060d425018127ee312861f13f52c5e6998b171b19312e3d486d506ba36040e78ad894d301e41358a6898870be4a024c3589b60fb2457c54900d6368c21d88ae9863127490d45e78bce0492613c2550cc12d7e0358daf07c23b7430a868f043250fc5af91e894c304d410d8a60983b000c7ba4c1791da002a453c5650ac606fc45345a98b4a16a421a91ac969f074414a8f3e929f253c46c4227844e073ca964227839e4dec8eb948904ca2d3caa6937b026a089a5afd3c9238213c25a7c101039e0b8a080c6d302012c4ea068dde94c3249c8b444c9a9a613224fad127133218524f9c677130d27a610b824893cb2bec4e143ff8e32086c34883fe93b31a8c28092f0939b) (q (ReplayFast.packedGroup 6 0x164c0098021017919b63598f6d1036168a31cce8d1e0118265578ab883830d3c0e381c10d061a142b391f90291180e7f68c0a8b3b2fe45bc8bc48b3713aca4b453b91e60d2c41943af8062173c1d7891f0f29149e9b7929c8a0f03144e944aba58228e222ac45503ea08047d0445590e63faa21ac2c10a1909c63698271086a2f02138c6d3093a1abc22a83870bc6486c0db8521058e169c88e827124422daa22ac6d317821274456849508522d5427d882f238510d624e88ad19ce380c27d842997762f145288bbc880346540eb8ae887f710a449743ed8892288a1eccead24710df6021866c86f316dc95241df9b2a27cca9641cd8dae002c2918e0c8387172445740ad8b7a2972024c1df0fde1fb43fc883b14c5011e05b896f0faa1e22022c21b14e1010e4279155008a070c43b80430092011c1bc8821103e1fe4846887b0c0621d41fd93d906262b7c8f880ac808b213c8aa8043001a011443781cd061a210a0e6d16722b1011602188530d3a00340e18877008a012403a85c50d7620843e383fb14c221a421f84e710c6123c11b886483871b5c1ec81c310de0df442741c3837e073442180430046213c11388470386212a1ecc04307b221d400283ed10de0fec02181cd1086317400543ed99b63ab42cd43d990d60734421804307b221bc01a81c51096213c1828857054e298438c887b10d20c4c2808c1c87b3213c0e68843060a215c8b3915486fb071c42343798086421435f800310a5010e0218843039b0c3442740ad929621c2021c8790daa010c8aa884e80870fec1bc8065039a02b4369837d008a010c023807f026236c410d83ec815b01941bc81cd008a010c02380ad1b62059410d8930815b01940218047015a0be46ea40ad80ca0de40e686d306fa02b403c94212a5a3654010826b02364bccac640ad80ca0de40e686d3015a3b244c3801f144102b64f286d306fa1004a9b80ad003a52221bec2270092010c02392bb0816374c22a833d06fa085c0988c43018e27346f28df3214a37bc364889b113221f444b859b0a92171c75a41cd80ca012402185270a76073416e8ddc839b019402180490a76011c6e9821b08aa04c41bc81cd09f61b4c29585070852217c6f5844910ed073629d8049008601946f780471ba6086c22a8c431bca04c429383790da616740e680cd10f6059c3648df3086a241c6ee41cd86f2073425583d910d514ee1bc853b04360faa29dc52706f2019429d860909d60f9229dc043008e0b746e845278a76149c1bc83e500ca18e2304c3eb25e618249ce453b80ca149c29d8639a76e059a29dc0650086012422a80471ba60be46f2813104360de4369859c8a4f0de403280490086011c2938dd308aa0be410d81311bca1b4c29d859d808601240238dd3235a14ac6f98def0d9212ac44d453b80ca115436983791e5e2d9c841452786f201941f5801d1a610de603283fb026a394c5308163019a4edc09a8455008a011c0218db1042e0de409a845514ca149a1bcc13502c6394c1ee8527030a0de4041801f221d149e09a816316fe394a28ac24b0492007453944ab808a012444a888f110a12ac38982370f462e1c44343d980920f6443f8dcd11050fee42b8305109d0f66022804900860fec1ec87a319e62232283c045110222444498895163a222a255c0450092010c44d888f11120fec38b919287f3030c45b43d98092010c0238d0f07f50f3e2c893e684b7004c28a403580ea00340278035079e05a4256833d1cc60f6412d8026879f071451d83cf038a00d410880d90d3a0fe45468a3087f313ec03a83f924da292452743f98b961aec410882710521f8c3d287990fb60e0423e43cf838a013c1e78a3287b3006c0108d30810b086c971853b010a18521e7c075001a013c01a831d82d2458212dc03500ea1adc12d41698d1e126c9ce816884b7183c36c40358422013c00681c5006a096c5d08b2d171a0f3c34e85cb088a398c35e8bbd1042209c3d287a707f254c45e0425b809e096c5c585cb02ba483212dc00d0aba0f3c4b08e630b9613a49368a3129762e5a01ac211009e00d45dc8b930b964832108c3d904221d9402781c52656208418e825b1466453c51a425b8f8e013c006807509560d1c530825b174912ae3e3800d00ea453c24a8b5514c2096c5db4495860a2a5218ec2110eca013c5d3914f177108461ec932b103e1da441087c70eca003403a81c5042228ec599805111a2036c54d859d060a0c4c5ad92e30326086c1e68bd70dea123c97e4211903e1ef403a8765038a18e4a728211143e28e424a95411636048c0ca90f91161084603a800d29ca20843e3881f0eca014412d8b310422233a12dc49509564202108c0750d6e003402882e707b203bc10d94e505d61ef43b48765265217dc0e286f501b62c6c73f8a99053e167415e831304b6084497192f30ea2149c30d877b1d264fc4283831c8c731d9431c8a87103e423453d9453133d18e603a876507b21adc182863916451d961ec800d00ea071451b8765178e29842df478d860a2a5a3b2c3d917922cbc0e28a37001a421454b881f060a42345ab88f917a91bd6aac83028c7301441738757118512ae09183cd0a750f6603a823707b200342558bc512c216cc2e28c010e1e302a255c00d038a12ac5dc8a350c7212ac34b800d0e1e2ef42a385b3009e) (ReplayFast.packedGroup 6 0x15742bb81f902f610a44d341f982022f0434f86250c322a244d3417b82022f0431285b102f607e432f417b82022f0431285b102f619840fcc8090fc62a541bc89a682f7105c0be80010562218412a80990b4a1df424a831a800303c45e186d502022f04596818b177a1a9c0008b8d1772113c5b5817b176a07e427d89bb178905ee0008b8d02022f045dc844f02f62eec0c58bbd06a22f120fcd1c300022e340808bc11772113c0bd8bbb03162ef416c8bb7178a1404a34417b83162ef4596817b03ae269a0bdc17b1742062c5de8001171a04045e08bc50e7e202c3f2876d165a1a9c22389bb09f618942dd94ad0b0e162c5da868306d22e0415e417ba626089c8e140f181e205ec5dd418b82022f040fc8bbb00022e340c58bc30ba22cb434e804f17421aec41387a7001907e60c5817b1785062e98994e117761b545dc8bc503162efc59686a300022e340808bc1089e171c14581f908f20d9c0ae8ffb0d8a412a145d4e117761b545dc8bc503162efc59686a300022e340808bc1089e171c5db850121b209a630d941716d507e602e950f0cde51620c5cb2d0d4600045c681011782113c2e3854923a6187c4ec8eb909f614145db83cd06862ed2000c18b178622b4000418b800205ee0068a95060a2d5433a931280032eec0008bc301e300345e280f1177a156c03a804f152a0c2c51a830516aa29849ce40f182022f042e28b2d0d3a1aec41387ed11e2269a000cb2d178a1a8c5dd81011782269c2e48001177a1b545dc85e30d5603c454a8495038e2d5498991c302f60e1c4f58b6d256a0b9449682fd176e2efc63a88f51b9905ee5e28101178217245dc8bb50a0a2aec5df855b0f421c9453086490eee186c2928fdf08764362078cbc50daa2ee42f18b2d119605ec5da850501b641dc0788eaa82f7178c36a8387031605ec193903c82f71aac0fc86f729ba3544268849d245605ec8b5418b8d560c4c33781f90dee0bfc17e8d5109a2256c0c59163245500065dd8393165a04045e08a95134e0a7c2d886a703ae00040e383791e3610043f084bb194105d6a0b8bbe82034c4c08081bf0ce6073c5dd41018dae2ee45e285c10a0a2ed42808bb709f61b4c5e1826902ea0bb40068bbb0d6a008c14580371dca04041778e0085db09a45e294f9177e1b4c5e186d7177a00d42d985fb1042207c3fc908d258a0ca4176892916a905d6031809f11fa05d41b587308b831b4c5e18bc504d22ef44d385c1211e3dd430d94f906264bcc5b5445588aa19ca3c2cb6b0ceb459c8e146738ce61b4c5e1467384d239845de4455838e2a52134ca9504d22efc5b594bb1f2d09a62fb8bc5152a4aa45dd85490da611541348bc288ab071c4d3435f88aa2c5a111d2c30045065e08e81971eee0d7a0cbc2a5023a1adc111835f03760c8419185e10c7a025c33c90eb032d0d7e3a880370ce5088e08e86b706be047435b867306420c8c09a91bd0446199636b81ba854b1adc08e82a506bf00dc0dd42a5823a305c41087b30cca305c410800325221f8c185853b0ad2341c4d182d513022c1c4bf411d823a0c2c1af85570d660a9c34a8675157e0a941af8675255217d492e80030d6e3244169901c8ceb17d4359835f0ef60a9408e92a90aae0a9c34a8485182e20843d986b7146a0c342518a6b122e0cf445886750356281a332ca33146a28dc52b8a308beb4aa490e42d38d6e17d4169436584365484a4a937b206e0f921afc4b1023a0c145a9811d06be0a9460b88210f660c145b58b5714ae2d421afcc5b0aae25a408e8c1710421d7c0df8abf0aae1acc1b286950d260a7469f84b2854b4c043bd85dd023a316c153902f093e3834867813515e1047608e93010aae04744b48c17104e1b9c00192a90f0a2b941af801314122a8c1148231052a1994548843b05491e169548aa30f0a2a445498447225625ea3c2ca0915ca0472258c33b18b50fde00980150ae504764ed811d0d6e529208ec5570d66305c41386e710421ecc00186b70dae12c41898aa313b6177408e878507ee1dec3c882c30be91e165518aa123fe1e1208ec6d709622a8c1898003023a089c9bd8aa123fe492a08ec4b106261b5c4ed85dd023a2a8c2ab86b3182e209c37380030f120fdc3c8c841212a186c4c7933714391e2655193331541047625882c30dae276c2ee86b70aae17d416182cf0dae548c08e8013001e512c126411d823a484445b44b18ef611f43bd84b124ba1e3c62d44b18dae2a8c60b881f211a20843e38a99152e143c98c892b096241fa3c2caeb15ba2b2c8688a57067a347455e477b8aae1c5a3b2d25d1602316a3a8c6b703751c5e0e791010045014e043805282971df42d240438086052a389c04315b5097e021825e8e1b010c3c2470b8086294a045c0430115145e02185168deb010c81946df80861b7a342c0430e151696021870c871f2da45ad43178bba4332169c6b3054e0b4c18980030aae0a5418b85dd1f9616941c786c8862f0a9c95f902f0aae1acc18b8ce50b4a3fdc9874317a69a1acc14a82a705a60c4c2ab92bf205e0c5c0118675002a39ec34284cb2ad91a164da8295212a1b247e28d43073a4be218bd34d0d660a5415382d306264afc81785570ad61a1484a86c900260c5a364cc0b161a291a342c56b0996451c00984108beb4d3434285f52642008c1b186748d0b))) (q (ReplayFast.packedGroup 6 0x505c1a0439387262f64259c2a315de459c1a043938aba06ec1c982a3037e28b418e8be1182e208400184b3038e2a62259c983139207b44ea4393953215740dd8be1182e207c84688210fc6000c3c3856504364f6476f8be281770cf405c839325ea12cc461816907de02ea2d9c06502d24b5469845a58ab22b1a112c5590449162e153817705fa0bfc10e925a88b7116c8b24447888e02222c3c34d0111148e2ac849928b5142e31b8be289d32cc44788bda895712ac5ef44a58b7a0122250c2b10e911086457822c87ff005c5be43ad8006305c79583ac8177031405d870c87b310840444193a266080a0c5c0a90365054e10c940d0491022625286d517262e7c0c58b912a7e02242c58b9b269a054c4d140478a02011a0a9c50b172a062c2e4858709d1022625286d32a7e14049a6808902a6186ca0b926c82a7142c5ca815324da2e6c291821b27b20194124831321ad062e252818b29c202220c5d53d172a268c548858b17362e7c49e934d24da29842d983d91731054ea9f8089094a054ca708b9482a749b404483ff03162ca4548829f173e1a8c5c984a50da62e6c0c98b990a92187c11b8b8f0a0a0f446eb8837079a20544e38152832702241ff818b15222ca45c9855b03262e449758237125a52545c78693079a43d44fc88c687ff2a445948b93173e0224936850b172a4bac14f86a307fe1d8425043ff8b4a1f243fd85b3172212241ff92150dfa1d6418983cd02461f8418092e324f2082c5cc8567197e0cf495d8b8a8b6712943698a61173631fc5cc44a18d464bac2d287dd256249e42508c9c8b4b15142a48b9914c2505ca4a8b910c360f349234587915e2e62285c08929c212921ffc5010b0d02265cb953f0b160ffc044850b1731022625286d50111165e3fd853b89124ac2274cb9917222e4c7438b8a8113162c23c8b9b0a7612941ff85770b16022432590190d8a41d42c584e91735142e5cd8b9f269a089c5ca85b5115d0ffe5cf858b173618949a683ff23e220dc936953f0fc6459c5ca91951a4a142a1ffc58b269a15dc189926d07fe4bcc135951c8b171b4c252458789121e2a29dcb8b08922e4a291c5c9134513a62de89a288db11b47a544a5973a129460b881f211a20843f1934d173e54fc2918b9d24da086c8b38b95094a4f6403283131a6233bc0df80030ac91296a9f8523269a49b48b38b9d094a13a2291c5230a7654fa291cb9d0a46003460b88210fc6001455e8c3324f2336a29dcb9d0a46003460b88210ff21f8c0028b990a92381c66d833d037e49b4506858b173a49b4291800d182e207c84688210ff22e641538a63156a1f8c0028e070d2e209c3738aa90a7650ac2c3458b8a462e745cc85490d2e473c4d14587822e2e6a2b9c6091535148e5488b9525d654fc62e8b9c89db187c26144c98436077a261c7fb10724b4a252cb95092b1b5c01a4471852a3cda214c5f31be110661828b228803000c587436b8ac2000c5b58961068d0d96035897c86871ec415684a48677130c4d143298d3a1a64499890885df00844734225844a1322176c18304250b962ac81cf083215d2145c59711550a0e0e781010aea0d8c01187a90da611c212cc2a715a104060e7810084ab33046864175806e266493941018bb21794080825504b200343a182e11f0e05d44db4269903e423441087f90482492c531922682030a0c2b982550202096419f8269006e1a242ec8743044e13b40bb845f08110a0e1b1810084d30a444814255867604020bacbff03ae2cf2080c5e50046148c92a4099839e29da000ca9502022f04000815d1786305c41386e700060ac4430830516d62f140ba93170cbe2b7c84782550132105c0be814a82eb4c4c05f8bbd02022f0430d861f02e905768e180012626269c05f8bbd02ba1b540808bc104d2493424a8b55177617242f18fb300d62f144578bbf04e3086c28a426997422f140808bc102ba1b545dc8449134e00041348bbf14463a1c5da8271176d09a605f8bbd02ba178c0db80012626156c1348bb5103a0afc16184950e322d52134cbc502022f0405f8bbd0daa2ee4224931304d21dd20aec9a7000204045e08b8d0baa057416e88cb0062470c4ae817b8d8a36320aec6d5017e2ef40008bc516d605740f19313054e040454a8bc1134e2e345dc817b1776071c23f91c3177e156ca9094950436298448783e52a5a38bc503417b817e0fd45de415d8daa000405f8bbd0d66452c1908313054e2e340808bc1177218345da911123860574a708bba82bb2e3446581011782113c54a89a72626071c1d7847f067a05745df9537003a28b205fd31302022f0405f861d177e05ec3c28bba817f2dac9898001054e02fc5e186af178a04040bd8bbb17820a0c30c883710721fe43f282ed177e0b9414542ed8ab20d92172c27b178a04042bb8bc10bee2964325820b0492269c2de91fb03ea003c6c7428380020a9c1898719177e0b9412a828285cb04045e08001054e2f14145c0ad134d0a0e00082b105d604045e08bc5054e0c4c38c8bbf0a9e0bf410586010fe620ec91f817d06361df43fc880910c207e432f85bd134d07e604c84170b4902fe5e28001056204045e08861182e2b7c41383130dce2dac17582a703f228d438c82fd017e2efa0fcd1f302fa16e498a82550506105c0a5c14b063505ee5e281011782) (q (ReplayFast.packedGroup 6 0x2e8a164d341064e1ac481342158d2e1a7459f40db811201542e5815d01b600049b087b9105245f410a8b3e81b7015403a80d300aa00d403a813d011201540ae8075001a013c06d8169095d036e2e58dc526521ae440f87bd062237142a580d9183e11f202ac2c9166a128402a82371795015659a869d011201545f286bd103e1ef441087c709420b2400680db11a6033c1a8815d061e15821a8c4fd091e42043529117079a2fc4a338bf481b712dc35b80f505ce1d5a02ad29105922cd425086b7011208dc02a86d7179603bc17388d317ea036c2e884be8593022435b800d17761d8c948856114c20b240ae8821016e1ecc40b8ba8869729840ae42c9a20a2d1a151c06102b90896533901c8337421c3b8415d844a0df4151815d0a5e066c11286d3059211e41138aee8593066c044822502ba1b4c5ef844f06962cc44d585d520da176c5ed81d703d23e6a0aec15d044a066c044849517be113c1be415d844a0b245ec83f702ba0cf454c835117b62f8c0cd80890b8e129c5ee855b0caa26ac1d781c7060a2e949af8c2b16b251d4255415d978e08945f1819b01120a8c20e92f502ba125c1be441d85460d2c5988bc7119e036c0cd80ef1356022401882df12ba33b21fbcbd906a22f6c1128be3033602242e3844d02ba0d342538bdd0ab619544d58a99038e0c141d7935f16b24e7425543af93562f8c0cd80890b8e129c5ee86550546071c182935f16b209ec20e84aa86a308945f1819b01120d441d7942d178e0cf41b8815c875f066c0448be3069a50b21a5c34b17b6066c54c8089044a26ac1d788cf0b6a2f5c22d815d0c4e2f641fb8be288b70ebc1a582a3046e26ac0cd8089119e00c45ed8bc706e625141c68d76889b08dc15143f7844a1b4c5ef819b0112170c151815d061628e41138ba50e7e1e5c46f43af844a1b545eb82dd06962f6c0cd80890da62f7c22783f7075e039c5f18ca50c4a405427d8375203d0ebe11286d517ae1b4c5ef834b17b6066c1d7808887ef066c0448225286a0ebe2858bc6869708941a58bd90bb63ecc11283af02ba0d2c5ec86d317be066c04489ab0baa155c2ed8a99119e00c406283f719c6007400f8a4c875f08941a58bd90da62f7c0cd8089135617542ed82a31fc21b547d984791882233c018895d1b0d0d2e11282c9044a0d2c1bec6d517ad0d2e0cd8089044a2f8c297844f06fa4c7c292834b05ba406a1a5c9ab03362a6404488cf00620ebc1a58ba5014e362a1bec9ab044a0df495b815c86fb066c0448be31532071c23f8bdd0b8e19541518ca3060a09ec2558b59062b0194972419b844a0a8c0cd86d317be17045ec8315135617241be8bdb0bc608dc7d98a9902ba233c0628417838e0ee672e801d1ed50df6112819b0da62f7c2e08bd9135617245f18867096e1a7c3128a511512186495b817d02ba0df45d2834f298e50b43f18417089a11244048c270a2d0df615182250b822f6418a89ab17c61b4c5ef8d391472189434f8a890c320c4c2e488af09862f7218ac2250da62f7c2e08bd917c6219c1518b310d462bbc11483b900d617945ed86250b620df4457833d17ba3b2422d843b19f60c4c18a8b5925ca429c97945e595de0a8c1dc806b044a066c2e08bd917c61b4c5ef85e3135617244578bdd0ab620740a981e4877308943698bdf0b822f641dc85c913550ee6112819b0da62f7c2e08bd90b6a2f5c5d2844917c60a8c11b815d069e50b45ed85e3094e2f742ad8709103a19240f2419b844a066c2f48ae117c62f1c0ae86a10b6a2f5c28285e522de03743ba8839067a10ec3df83b90781179611286d317be2f8c30d86250c3e2f6c5ee924d11d6259a0cdc5b503350b263698bde83372f645f1819b05922f1a0cdcbe30a4a08943698bdf1356172452890770bc62f6a045c31b03361df404545c1915a08922dcc21b27b201943aa824a8b6b1b54112456584360bf426c84eb04ee1c82259d1731e0a4a7224ac6d304490e4e22d858a86830194698422597c61254151839317c20d0400684b3045208945ec44b3892a2f642b284b307262f841a0800d0546459c2ac82e118962c944ce87af0eba3e1a2b2c49517c20d04006839317b22cc44d58c4b10562f6a259c49517c20d0400683930546089452f449597c20d0424a8392868331bc1a0839314720a0c25944e980d627a415393fb14963654098832322d912ce1538be1182e207c84688210ff212cc5318bdb17b212cc5f08c1710421fe43f180030d2e0e4c151860f056a2edc8e68ba4896712cc30382a309662f841c986d7044a28e40e28bd8896712cc5f08393054608dc5ee8bc70dae2f5c376831309872a649ec87868967130c5f08003182e0e4c15184b30dae2f645ee8b5900022f5c2648961076912ce1828a98872712cc1c984c397c23174151439397b22f845f1869709860e4c0068c17104e1b9c41087f9000a13a42b28af328562b0a2b2c4c307262a82274cbe117c61a5c26184b30726003460b88210ff21f8c00282a3056a2a82261cbdf17c22f8c34b8393001a305c411830517b22f745ac861f054e130a259cbe307262f7c5f08607000a12ac98e439389662f7c5ec85b509562f841c9804f0b8a52dc35d8be3104e1fb459889ab11e213a42b2855b0c3633749ce8b588b6b2f845ec85c517c252dc0ee861b03762f8c2dc856597b6) (ReplayFast.packedGroup 6 0x2b721e2c6b707c201ac20586d90cd62d7a038c04f1542045c0018071154623dc553407180e2013c60b88210fc6329c0df87f91542045c2a480031c0e0cf44f383c5006e47221e2ca9b182e05748e482a702ea492c9ff8501238605542068485155501c60278c1710421f8c65381bf0ff22a8408b85490006381c19e89e7104e01c436b8aa280e31b9c038924a8787045c10d922124e201744fe4381982e207c846800315be442c904861b07010e4e278815c868b42d40ae421f843e2b1a150c8ef16824dfc61e4117822e15740e2c6b70cc9045e08b847d24ba4c4c62d8035038a2c2c56c8003182e0a9c4b093ff02ba23b45194117a5be057423e8345072645f492e83450726157435b88210fc60a8419e8ebd106a045c0dd43938b8a0dc636b8cf8868b497462d80351616000c60b82a70a0220840aa87e3090a1a04a4d85628543316c1b8854b274e27ba05dc55d017505ce158866f069e0ac411c40bb856201d401a800d02e61a7435b86d7037602ec1828aa3054206fc197833d15260d3c5b5816909590a861588035001a1b5c35b830515460a8434e85cd0d76207c3b488270fda0b841938aa7273e337447882b90c362a7c0e9839328dd02ee15880350dae2d8c34e85cd05621adc03a8035001a1b5c35d88210fc606ec06d817316a62154543891f19aa07b40e383450a9a2dac05d867e8727245445e821921e10c7e0c18581063d0e064ac815c85b30b640ae4349869202221a5ce8502b90c3e0ba84e88593086ca4a86151172156c3c142a3a442551a116c6d308f108567ff8ff909be3b2a108ccff09be35b20eeccb907860222030c13d0da618bc54b830516ae08445e58215179e15245e88061174626a40ee85c9247220243f087d117aa187c63f85ff1b42057210ac54b027a1b545e4878d16ae086c54b821117962f442a58061174626a46ef81dd0b9209ec40495068423152c108862f22ce16fa108c62f179e2f440308ba3027a08445e485bf042a17a4116815d1d0e2f52116c147219908562df806117462f441088bc908922f3c09e808929c22f342a785bb18d618743c988091d7205743fc83cd0c02082c63b40618a9601845e582270c5d01864d48a9717aa04f4182830b061a07745ab8a371286202403586d50da62f245e885c9115e01845e7931f04364b94528827b179a198430d946e84231b5409eca970b0a2a5c09e82111796089c248421197a60f1409e830f10421fe43d987e30422022454b8215119a172c1858a3700d60c1415a8b57179e132415188e3019e000209ecba317aa2f4c108822d0592000c10a88cd061e20a43ed88270f3220843d287e301120d2c5e58381027a2f221a5cbd3042208b4164830f104e1b9c0448125023a2f4439f8bcc845b08440448a9717a600045ea8b0706162f2c51b822d13510c3e5ba8bd284232f4c10a88cd0c5e01443178bd3061e2f2c1088a9700022f541e2830b22fa28dc410881f0fc61fe40f6908d1746013c15a841d179d0c3e5ea89a90e3e28dc116ca9717a60c141868b5712860a0c8b38bd1179e0034128811d179907763f181dd06f22f3210ac62f042a0c3c5e5834b00022f541e285bf182e20840018cad17461ecc151808900c205748c6833d016e11ac1c9822c80c300dc0308bd108422f3a151d1b526c20a8c5e7434b861e0d2c5e5430f842a2a5c317830516ae04745e68a97182e207c84688210ff20c2c51b916707fe2f3a10ac21517960c3c54b421581ea0854994804f04222e8c1a58e8900010d2e35b834a861f03d410a800d0d6e0d544d481bf01ea0b9c597830f1a3a4c0419e89d700010c3e1878bcc86970d2c54b43ff92522f521a5cbd3069600340028bcf182e20843f183ff19b510762dc9394869718bc1858a3722c21be40b442118006171410886d717a107760ee8bd3069617243698bd0869710745e481c7060a2d5c3e387e319b60c2c5e78a372976086c2ad8bd10c2e2f5466a83cd0d020c346cf834b128510760ee86d517a507760e3830516ae1f8c2e68cdb06162f3c51b94bb0436505c5e883c50c3612a40ee43ff838e26a21fbc4a1166900261fb800924b90fde0698ee0875f0bfc62d435389c20f34206400986a6002476a8ee108d224c4256868f2a120ffa004c0091dc10df60bb90de8013005c004436da7b2086c64087530c450d360098328861f07a45a1421585920ca40df830f01120d3410a88ab12f61afc41080f1018a52cc4e9421586da022418780db065208541a6800d0d6e0b9c35f88270dce0df401888c326f6545c30d8d0111910df60098d5e86db0ca406d8215061e0b2400681bf15464e3c46c85070f090856187808919f2174416486bf104e1d1c19481bf0112000410a836d061622dc22b823126d50db65138a0886a3404c2139322869b175c4e0433781723272194c44101b50c3e00680db05060c3c06d85590d6e0b2409286d7069a16bc2ec83290d72208441487b30fb60cdc74d815d12f222748798b4d126a246a19bc0db05920d342ec86b7024a16bc19486b910421ecc19e833702ba46344bc433781b60c3c35b8125006e0cda1a6ce0d01b50c3e06d80230042036c6c0810114510b2606d800d059215644b4856b096a156473242c981b6383400640db81b64b7c044805500020d3401a80db042a01d42e5804f06ce3a245d982c906da))))) (q (q (q (ReplayFast.packedGroup 6 0x10c002917d104e1b9c0018251267610ec0068a3f023a177428f874e816f02a41b8800522fa209c3738003011203bc52081db146502a600180b7015203bea3f9362815302dc02182270152000c002917d103e42340779307269503be077800d0562057428985110fbe08ec4248a09050a09f4182814a81df00148be881f211a1a5c77187de816f010c36b8b4881531d94021c063006a2fe434b8043001a305c40f908d104e1b9c1588035000a000c5f9886d17ea08ec99d8ee3260e09f40be81f90efa0c6c01a84f880871b5c0214075806a4a42021c00d0152010c03a80b7182e0a9c40f908d01e203bc0ae878f026a0c4c6de8a8081e300d45fc40ef904600d428089ef24921014077823718760f4c63e40ef98be0f4c61b40b7801a0a9c18740a9806a11da03ac03517c9018e01a815e808700d42b0400388ae010c1418c570005013ea61815c800732644868035135e26b436b89b5009e115c11493a322ce305c40f908d104e1b9c001884513721c2c4d94051839a1b62027c00d0086115c4bd93a3061a459c4864043935e00d608b804f00c60144347849b006a010c03a8003182e20843f1804f006a027c0df80a8806b02dc0df8117006a02ee032824a806b082c05b803500ea305c03180510936057408b804f02d220843fc881f0932121405d85490aa102ee65f8aa10552018434d8758816f01440318117009e05a403a8c1710421f8c0018569194e0cf468f80b9096901d60318051009e045c006816900e90146031855d00a2036c3d5807480a3018c2578051009e027c069806280a3305c41087e30006018c0df88c50ad1010e9ce91c8806b0d9402780350086003460b82a7104601441798bb280a3013c5d68043809e018c95b80351746045c031804f0d36010c18e80748087045c031821b009e0a9c9388d7b0b66018c027809f13ee06fc462832e806b018c027811706ca00d403a809f0006305c95b81bf10421f8c66d8baf0dae2ecc5d18bad174e553c9ec4035809e2ebc031823706ca013c36b860f006a2e9c030805117662eac15393f100ce18b45d3885d02ba098c0214067893640d2028c04f00c6157435b92b70006036c01a80750dae014417380ef0541018e03180350dae105405b806700c601d408b800d009e2ecc8be88210f8e02ec530808502ba135c2b283cd161204b4287869309f6133c5d140bb80ce013c0318b2b01762692033c06301e2018c0338960816f018c0784067806a1b5c20a4063800600044b08063000202dc0338365809e0d1a033c117182e207c84688210f8e1f8c001804f054e4f6410d8d7b0626048c56f8cef0c3618541e6843f02ba29846a9809e80c7013c0318c170002019c4118347054e2eb45d780b705e71a5c2764067982e20843f18003297219ec03340b780c600040278c0b2a6a2eca033cc171042000c1a781ed1695018e0018c1710421f8c03181bf009e00040998003182e20843f18cdb103e423408b855d06d653dc05b85b91759018e36b8117009e027c60b8823000615741b582eb054e0d0405b806315362a84549896100ce285c0ae4067854e305c41087f90f1e255c18986ed1599018e34b8c1700061574000877900c6473c2a48066816f00040318bb280cf045c22a8ba7175a0ed45a9406380062582027c063009e019c0448c171042000c6db800080c7013c05b8063182e20843f1800305e60cf4703891f0df22442179c117016e01a45604225854e48849d0895515da1b6205bc063009e305c4108003022e02dc0df8d1f255a02e419e815b044a045c153821b24424e84a9b89fc844b045c03180b7009e000c60b8821037e4ab419e815b1a3e02e41b291c882b701a46d740b7816e045c516811713da472205bc11702b6089405b806b29123bec33b91c6844b1adc0ad82e900ce022408b92b70df2029c1e1828f078a0f641798224878b0e3485d946687871b5c0d8892519e1056e033804f022e056c14883c3239252ec10d8c8106da21341ef863f08be10e21e1c0cd1df5056e08b948920d247220a9c21b0545019e08b806900cd02a666d922680cf02a435b806700c6013c60b882100061b64647833d0c624ab2054c04f0006305c410806308d2103c19e92ad0c62019e033804f182e208400181170d6e01ac0548153037e238c2348ec9067a4ab20a9c06b1df6238a054c0cd00cf0024031804f182e20843d98003022e054c0358067054e02a405c8d1f037e056ca969489042e0e041eb954d0646160400089cd10b20f7419e919702b90e0609a891c81530a9c004806b182e20843e3898d02ca3954091813102ba0ad40548001105a06d421f845d27310ad60988c751b29019e0048063009e305c41080031186019c68f8071818a0002033c04f182e20843fc8003022e054c0048063060a1f8c1c08697056a230c0e3807113364454033815c8703018c0278c171042045c0a98305118600243fc87b30fc6000c5b980c5296643cc15a815d00ce2e220a9c009016f018c45180d50d6e0ba471c4071838e2682031c06300e2013c1e191c880c701c40278c1710421f8c001811700d6018c36b8a2d037e229c2b48545067a054c00e953680c7045c038806b009e305c41086b715360f141c086d9062640c49ec86f916d6100405b848502ba018c50743c5822e01c40278c1710420f140ae80b70df2) (ReplayFast.packedGroup 6 0x1be0018c0c80c7000c629405d800631a202ac0031641014600189b6806b000c632402385f23be2002c49b02b9000e011800300ba0012001c03500061582017c06b145a008400e815b12f9008e62d800380aa0014017800306aa008c2ac8c591f4a04c402885a5043a281c1ae8461002606b40ff909f2021014623391ec80471adc02a80050006459c028400380ea018c02a80050436000c18a828f09b2298426486912739000e35b8023006a17b403181e900060b845f88f8d1669018e02a8023000a018c36b806f14c2086c1a08065244201dc972406f8d6e1994031c005006a008c02a802f182e20843e38075054e298410d834100ca35ec0ae922124e24b9409180770e6218fca9086150d1e1eac1e6843f09ca318c02cc501177100be02a81410046001400180350d6e02242eb80630be2036c60b82a7104e1d1c02c822914c2086c1a0806527b248840df92e5109a09ec1018209005e01dc36b81df13ea01bc9ce868f1b5501de3c18b672466261c390406f8bee27d40378fbf033e37f202cc06301b60a9c35b80230be2000c04485d703a201643448ad100ee524406082db2aa204347dd407780c6036c153802300aa2b4435b81d10be2000c0548077000a0164347805500c6036c35b81bb0dae305c41087c7054e008c01a8615109a0c0c1e68123026a428c6d5815d00de139203bc0590d121a3c03180db054e186c3058313013d016602a800500c6036c35b81bb054e008c56880b70c36190431f809f0b160c4c03b805901822b9c06689f0816f018c06d82a70046015456880050d6e06ec36b81d1182e20843e385f1000600d43088613079a3fbc0548f7705fe03040ae899900de048c74e872b18f502a67e78acf2292053468b409f806a2b7c5fc406380aa008c00286b70ab204942144055800a0154031405d8ab21c5a02ac5590e2e497201fc3830e71008e011805d038a01740118035007e0154002809f0e1e1d4204fc05d00460744011803500ba02a401f8055000a027c05b875b0c7a19142f0944d1a5654543459035142502de02e80f0815300d401180a900ba284a054c0050152325402e8023006a00fc02a80030d6e074417081bb0eb618f42f08469289a19e40658d1a8153156c03c807d043a083a02ec005007e02dca0b864900ba008c01a89ed00420074a9b83f680bb001405b855b006a008c9ce8a6102bd010e2ad8219281a192413c403f807e0a9c05b403f804601743a8811700ba010c01180050dae1acc2ad869528ce0f342428c1710421f1c01a80ed007e02a2076c6b30ab61a542428c1701da04742f082a5077904760cb8974822f047402180050ab61acc34a8485182e20843e38023006a045c31e94672a1e0f34054c0a902b9047636b811780ba03c6011875080bb008c002805d022e04740784117800a156c35980b72a42525409683e4816f00d4011856080bb0014021855b0d661a542428c170046017407680b7025a045c9f1412da92a086c81b41178086008c01a81170a0a2b8a08bc023006a2e1205bc00500ba008c60b855b0d661a542428043006a03b405b84ef1af6158205bc8290fb6207c8468035016d03b641487db103e423441087c7006a057403784e1079a02dea33836f0c363bb464f8c4d22ba32ba054c06f09c1017600280430ab61acc34a8485182e20843e3802300ba00fc0ae8361015201a41a940a9804600d4037405d8ab61acc34a805d00d6127c64a83e11b5e254ca3394fd196e0bba02ec0350ab61acc34a8485182e02a402e83e6815300d4076815d00de05540544043800a010c05b811d192a156c727815d23461acc34a8485182e20843d98023006a045c0968077190202a4035897d01724f8c8798c1b18c504b60028043016e047408b8c950ab6393c0ae86b30d2a121460b8023010604b410d813f0152216c4ff910e8153207c84688210f8e00d4054412d800a1adc3ad86d8823b156c03c807d0432083a08bc005008602dc01180f1992a00d435b856102be505c9ec821b00ca1cbc28482250a8502de002855b0046393c3598695090a1adc05b8665006a4db205bc0050ab6057460b8023006a306c5fc40438086008c03a4043800a156c72791a3008502a6076893927c5010e002855b273a0dac011c0050ab61adc0548043023a1acc2d080b7004603c434a8e4f0042073c7048901025a0074009821f05a60ba492980e7280e07748ed811881e3010c002855b054e1c5c62d40b78086047400285f50b42156c001852306c61c5c1118019002600740df840f087602dc349829d054e22cc4aa812d06d220c40448c1710421d7c18388b700620eb205bc0b70d66156c34a811701e104b62ad864903c649f208bc46f0d66156c07484cb12aa083c805821d1e6903c62378c950b4203c4a3881e30b2652d44aa40f186fa506c3a98374816f156c6f840438d6e0b8400180b70112175c0028043033602a42ad901d0ad60d342089509261902de002855b062d02a66258004808715c4194400581520014021828315b102a690e8005815202dc002804301df089c92540b78086008c0e780a9800a11f2006c37f0111001600280a924b9001605491c9001a010c054800522fa0a9c3bd82688153010c0548023039e010c36b800306e202dc07791850c360034078874d023903c6a3f9229230903be52080b706e2)) (q (ReplayFast.packedGroup 6 0x62c221817d00dd0156154803781320144001811700ee015409a806f0db200dc18083d705fe082c10b86930d1a1a440cb815d079a4a5c27d928508ca078c3f9807514f220ec3518e4082fb0c4c03b813506061a4c3468691054e065c0ae83cd252e0a6c87292b304e616b40f1411780aa04d410d8301006e1b6202ac11702fa015410d8301006e03c202ac099022e01bc028800300ee073401b8055046e0f4c0604237813e0c0410583d70a92119403a859700010736078817d8caa1b6208ec2ad013d045e36c81230556030401b806f00a2000c08b817d00ee152408e87c90f961fcc65f820b05fa027c02a82a7038a14ec03a417d8a0200dca5d92e325e64f640f183cd0c3623848e88824823b0f4c412927f267e047411b8bb880bb018c02e81cd04d102f610d950704f622e204cc2ab0db1014604c828322ce01dc1138051017902ee078861f00dd014606080f100de014498180610b4202ec22382a1256e0d240e240bd81320a0c8b38077044e078c0be80c10a9e01bc4b980bd00c24adc000429b86060c040c8829a81330a0c09a8099249e1b6202cc3d3017a016494242d38912071204cc13502ba1a3c04c419b826a066a155c6d3006e274419f806b13d2292c95d8131003e0592154c06b026a0a960b2954d0a82007c764410182022392150d34f227e4cea148c14d07250a3e05b861f00c50a166c884ff1a0909f605c8279800a12ba137c193033509a62448c2c81130eac044426387520222128c395011108ee1cc8088844b0e7404442238746022210fc3a7011100c60188088843b170c04442198b9e0222107c3a1011108261cb8088840b0e9404441f9889e02220f0c3730111076e2ea80888377171c04441b589b6127a0d9c4db0a5506be26d83e88353136c1f5413f89b604fa0aec4f302b9066e27a815c832f13dc0ae419387c2057209bc13702b9062e28d815c82eb14840ae415b8a32057209ac13502b9053624e815c829701f45344147833607a2026c10b009904f61848088821f25c48e441098aee280a081cefb0dc104062ae86e881db10eca4f40db8892349c86c81e1101102fe96f815c817b153c34f8a2b07a612243fd9355248a4aca05dc5af0b7a276c0f140558dae0152054c4fb0a020b6204ec68f082502161e0839b0111019e1028088801b38b40064037806e021436b8066810b00dc95b86d7013a1d6c0f1808506460a9c181951b0246000c2a380a925ca34c414887310e0206fc1b691230c2a200c1e683e302ba065c2728e9d0f9216bc8a040a9806e02a403280bc810b1b5c01b80a909d6166c05d80bd14c20f9404240bd8032114205dc03709d6027405489e909b21a4417b8617216a0f92054c4c9024900de092809d006e02ea01dc445011100de01b809d0dae0c4c01d80a902023832054c06f0eb6078c0018547037e1a7c06080bf069e159c09287e114c242340a686ce8077049462c8037037e01dc141800302ba00ec09181c50182025e244872c8077049404b8065007500de01b809d0dae025c092954d1b2a305433b80da813b0be404b809d02c6049204bc183012e084c04f8183012e0a3c14881df010609ec18986d703160a0c00180bd00ee015405481090b5e13a4037811700a2000406084b30b9e16dc09e808903c6118c10440bd8436448c1a0861500261094010842d03b902a6141800300ee015408484e900de045c0288001018212cc0e38193027a0c940e98c6103c6052c32186da812f077c04b82e9012e027412482f9066a049204ec0650249025e0ef8125035e025c36b8183015206d49db809d063e4b9412482f5270a036c06080bd2186038c0a38e4e817b49cc01083f281530c5436b8097030606a4141877709d60a9c06d80bd062601dc02a8109020645c40ae810f02ea065c80783d302b603b4054845900c505d61c19252821f000c044819f06ce3fec7fc8d571ffe0e9c26e83d324ce03b2081c00309f61d4c21986790b5e043c0818088821f1eb40f186ff00dd042623d8950817b025c36b818328921ddc27582a7017a036e2648175279102f60c186d728920a0c0878985007a067c1b38ffc812f1b5c0c180ab0366036c05e8109035e025c5768667227a450c8b884d103b502f60c186d7015606cc05e81af84de22e205ec1830dae02ac0d980db050632f404b8aed227a02f402a821b0c2902f6055914301120d9c05e40db81b6060c19582730ce23c9c02840db8306204c009824680cf049402ac23700aa077c01b852524e60d8495d405583be08dc02a81f300ee0a0c001854900de027c03a8061053e019c0ae81bb06f5019e09a89e080ab077c1418077000615241078237054e019c0ae9345032e1494247805500de06ec35081af0556034c728405582ba01dc0fc805501b61f2c3e686a107a61fcc41e86cf1f621812107c237027908261c392928007000c5fb41ff8006236a0f9c00303e507e600185e683c7000c5ff41df80062d920edc0030c4107360018482838b000c5e141bb80061f0a0cfc0030ca5065e001855e82fb000c658415b800631c20aac0031435053600193bc8297000c47f412d80064c82092c00324a904760018c78822f000c5f640f180063022076c0031871036e0018ac88197000c61f40c180062ec205bc003189d02a60018c46813f000c55240778006301203ac0031679) (q (ReplayFast.packedGroup 6 0x4647f18ea51e3e395c8378695007a02540b680b1192e1bd43198aa0800f005c104800700e6000c297901505ba4e1445f89230f3a003c08c4073800e005c104852f036201ca05ac19901863872039c8b70e6614bc4f1800f1c3a3abc0a28a74800f0c4c00b82090a5e001c45b894100e6020c05a93af02b902d60a68a96810714bc28080c1010501ce9db80730e65020e72c8ea701ee03e479085ab1b09001e00181410626005c104852f202a03d416e832709d60bac003850101823a9c77489410251001e00182dd064e14bc9978161162a1a4c0ff800714f5005e00180ff202a038445b82dd064e0bac27593850222044c3838313017208244a081fb1d4a360c78f816d016a3b9c01181890106007400b8fb5042609cc7b18df504663f8c0e58f9a816b037c05a812e81c3405407f80f505be0ac41048313128203540a0870701723a940008a8501f63b9c070812a81ff02e410481fb020e08ec07d80f501aa0ac40a080b9041214bc81c8ee7048a06549db85390fae1c7407f80b502561c9c89d877f096e14149da906a848b03d456780d481f703d406a9015041214bc00b8157002243b46c18f631e3e03ec752897b058e140a11dc10701ea0b7c80a41fb950a0002083c003202a22dc16e8113020e40e44bd8d831d4a29ec15b8f9b003a46047b181fb1fc508de09a8300845b1b140014215a0723f8c7cd8e571b063a944068b10842303dc72b4209824a2a6a0ffc15d032e10bca4b41f397de11e495b81f30bbe034a0f9c1f3256e41ac06984fd17a907ce0fc93ba83c7000c0ed82190da632ba069c0d32495077e00186d30d9211c2069c0d304f107360e882d50d9231520e2d2b7071906d623c85731e3d062e452818a835f0d3c6978449026a4bec6d641ad89f6140403a4077936a067c2b686fb00ee412a0d5c20904a2396a0d4c1e90b4207420d3c1db04322412037d32508f1015603781a7035206ac10280551a0506ae82184df1dad06a610f820f0421069e0d3821f041e35ca0d3cd85040a4122037c2851db2088c037419f83f2111c4e5419b826a0bfa0c8c2d71b81062e0d8894f183105f64af8002821327740848a0082af055c0d841778da6000a0aac0030bc6308a0a4c4fd1e4504de23c906b007700ec0fc8bae8263000c570822c825b004403341258daa000a068c0d1066504766af8ffd0476401208bc07d220d03c6299867d1d1503b624386a10eb1036e704803e8197064c13781970d1e10da001c003024903060c881b2817713ec280804e816f121c649409fa176102404cc35108f101a6034926880ef076c0dd89ae80d3510c7788af70c3e1724408403f807e065a02dc21b25e64b8c218830100b601dc09b80692a5501de10d92f325c610c455890a71bbd01d609a815c80df3bac83884df20cd018e5c18ff080bb06140d940559af2137c6c240038006077a028c4c703b900fe532815c806f140406d4035886254aa001c12d006e1b5c01f813100aa008c0018077068200d4190806525ca42a45034035842622e2001c03f00aa008c18981350262048c0288003006a084c6ca806300ba4adc0f980c107a601bc30f8ee322424e0a02ec54900b9018e01b86d701e100d62fb803f00aa00dc011813502621b5c1908063256e027c03a80350912026204fc6d700d6365439d8b67186901d603192b700a2000c2a4803f026a048c02ec05d0c3e03041e993550389018e0308055062600fc09a812326ce01ba02ac055256e00fc09a815500aa4adc01f813502460144001806305fa1a4c14e82a703e601d404f807725aa0d0204fc5490fe21f2423a80c080eb0d842564063806e4adc01f81350262048c36b80510006082c10d80770a9201d408b87ff0fe61f3441d84750196018c49580b680eb085c035895524c5015601f813500aa1c6417e8077042e01d404cc0510006152401f81350262048c01b86d7038a02ec1ea935501820f344aa93c880eb12240004055807e04d41698037007e0bec09a81230dae01543e4807500ee0b241e6843f000101d640587c908ea03046ca827b01e202ec27380ed0cc50156028809f054e000c03a80770a92015203ac7dd0ec200dc028809f053a00fc09886d700060d040df82af0172071407880c5232a07fc0f181ab22122ac202ac06f256201d201fc0370dae01440018055007e0c041eb82ff0416086c14e80770a92047408b87fb0f6a05dc95b8149013205820bbc1f30fe2055624780608293069c0d580eb053a14fca18815503e61fc204cc0b9038a12240a480c0807f00dc01f819100ca3e94567914913fe05f40d6853d162a05dc21981dc807f00fc454809882fb0a9c17a82130489026601b8099023b01ac1524099813207140288003069e030204cc03700a2015436b800301320a9c1818d7b041601dc2a481170ff61f743da8235023a465c0004099806e2b3c0d581ad0132015458a84eb05ce1a4417a874b0c2606bc4ff8214822f180465f828e8133026401b403f806e00fc04cc1a7159d00fe02a86931af600dc04c81a900a20c0c10b806502c605940d681ab1bb2034c008801f036a00fc0cf82e9042902663498303042e01ac4aa89ff081d015602a806502ca02640cd801f003a004469892a1252e077204cc03700ca058c08b81ad0131045e18082ff042e1a4c397818b02b9026601b8055124e) (ReplayFast.packedGroup 6 0x405414a8b67256e521c58c818b03fe0894512814706cd013605880a5013202047c381d7028605dc09292b7002e2fd459d800115460de403987e11632062c56786350f8a0132058c0a502ee02a60928bea814b02040bb81390f06005c312901e8133020413d812b0b5e05dc0928017136a18943308807211a4e8c51789ad015248fa040c1391362050c09c8bf102ee04e45fe8139153e05dc09c8783052a049400b81c7004e090480f8f450c3e08f41218bfb0a2a4bcc03982ed140d01ce9e38fdb231d005e08b801700e605dc6088b670102405466381390f0604ac1db89bd180102060398177002e04e43c1901f052a08a44dc843b00f2195c80e80b1024a09147c38261180218744de81d517de0eec1d9844927be357c11e82431f5a37842078ec7051901e60bb8c0a80e7005c4dc8117256e05dc092952517de40540fc8b1f18ce01cc0a38caf038e161c7a280211ff901ce0928bef02ee005ca92901503f22d9c3c181ff196a0e2ca2589bc802f26e40398177028e03fc0598125002e2fbc95b808103f22fe400090150b0e514403c408180e603fc0598125002e4adc0a38177137232bc63380a50b0e01e60718ffc80e701cc092812b002d01ce04c817702e21c540408079024a01cc2408fc7202a1b240ff80130e8501ce0588ddf00e505c60f380998132003c009824d08f9045e092801681334c344dc406f8a5201ba039c1d105aa077a015c19f08f2405200bc07302ee03fc059801700563f1c0659015160611e4a2880990456047480d840701c626d44dc91e904a1038e0108924819703fc059814702ee33f44da80a504224c342c99004814b3f1c00780131e8a09340e4835a805701cc07f80b302ee2d9ca929015005602460528013001e1c12015c21115f9005e03980ff0166163c80280170dba19a480a80a50421005e03980ff0b1e401401585911f0e02cc0a381770aee3f1c12980cb1abe4c3408e8211012226d44dc901508562c0c23c9225122608ac1f784071e0e403480d8de102e2106c00b82508197003c0098de103723d12039c17700e6406c071811704660a6480f80cb1a52302c039901b01c6045c14c8233203e032c69485df17fa18b46018cf90c6a418c10d81350535032e07181170bbe08ac1ed866707f6063c06582d103d650649ed89fa80e701cc5e68be70a0a3002039c073203a08141e78783049e01cc80e82050f063f1c11f80610a0a26b2128cb7b0a0a2b12127d30d0026540a11fc3cf0f0626e436491452619081627d823f200a26f4102909327f9081638a901f00e64074122941b016207841028c86848b1c540e687011bbd08fe039901d288e174c1c88ffd201a2d9c2138d29202a10241f88c45187a14146284073847e01cc80f857907224012039c5af00e6038413a93d3282508fe2d7807301c202045b381eb1f8e3e1c32c857d203e4f4c802406f884e3fbc037423b81be256c85784d08467045c75f42259ffa088c6af4211844a357a02ec0df09aa134402e814c840b187464241ff9abe08941c5900483f74e1408241cba73e2a9a0dec9b50df6067c6f38fd71f2206e47a941b7a0d6362c112905c833313f497b4051886601441c44189a08e0c9c81c866f0b0e39320bdc58706922ea2016d015045a395c01680111b0641b4102801f208d05b695b8390805b395c008802d1b05000e946800282d705ec0014151915a000a02bc0570005051e1fa8002828b2b84001414386ee000a09cccb3000504bea278002825750d40014129a46a000a083cfa7000503fe0db800281f70b7400140f98d86000a07bc6c100050386357800281bf1ab400140c18d56000a05ac5eb000502ce2f18002816317a400140738d8e000a016ce57003e00b403983ca812b1aa477840178452203a003c0010006405400382dd116e005c72b80c3012a1b4c456897b15462a742e486c520d90256001901505ba22dc4bd8923006225746c1407b854e0bfc026c1230dfa04d2003c007009a01ec05880b30fae1f643f286e700064e7c53d80b50da62a8c456897b012a2a744788a9e816b000c53d86d3154625ec75281db056e4cec7cd8147154102ce00180b10d5a0824026853309f614040a684d28163000c104807b000229f453d80610a0a1dd424385330c361f543eb87b30f7e128ca0084c106d20acc3f885450afe2a7c4b3922b153a178c2c34095800605541c385e316da08fa041caa3153e50b454e407b800e40e2039c0030d8a4052026d0150a1a01340038017041240540008e810a5e01cc81c939f0696405445b810d20d6444c2ef84cd067a0772039c4fb0a020d2c9cf8f10809b005c1048923202a14bca858f1f02a2395a003c0170412405400382c5031a19341098273009a320c086880d12f5013680a82c5270a013419382eb0c9a09dc139824f09d60634377821301ae0c4c039808300f613ec58a829d0dca29ea041c2cb060501ee0a6815c80e714bc28081b31dd23c8472c8fe51f3a3edc839816b012a050c39e80b3005206f439491350c661a12003c209002e001c03980010006048c189901500f60b741938135148a29ea03dc52f116e01ec9db8aad010604d203dc8b71e3e08447524073800e0c4c00b82090a5e2a544a08073116e06c405a892280e7000c09c81890a5e405407a82dd270a0cb410988bf049e09dc54b86ad00f6)))) (q (q (ReplayFast.packedGroup 6 0xa44265805502ae05fc0ac813f049a4b94327825b041a09740588219189101761b388ab0202108c0d3904a80af005c09280fb02ee2c14026800b163206c40468367010a00ac381835f00ed013600b812501f64edc0d881771632002c0268b05011a05dcaba9161256e05a41c4866c809b005c0bb812501f600249a3808e801704940bb800b003606c40518009268e1bcc02b402584f2055c1a2400ba6260494051800b004a013418880d903f64edc0d8847d18b6005c0ca807d05fe1a4c21a81ad00ba4ed4754806080fb048c4bb8134809b0494585400b824a2c2c00b8177024a0454051800b0e9e0f241b483cb067a01f41c293b5004a013203ec6c916f61a8428290e9000101360bb8295009a26e40bb8295039a0d7c0d4812e809b01842828fe8801705dc09280ab009a01f466589630016316a02ec38700b9002e50c800a809b028c012804d070a0ce2026c1770182079402640a3804a04940bb80a3244a04ec215842703ca169a051c177002e0a5405180b70166049406189b5018e083c10f81fd1ae2008469040c7802e05ac1118f290042413a061c1f9158902ce14a80b720da360c1008456804b005c092817701f60a540d8802b004a2c1405b8a050166115a05bcd4f1fc6087c7f54025802e049407d81b100564edc01283870e9e01740558126804b005c09280fb036200ac0bb802507920f1c1ab9346804b005c09280fb0362009400b812501f64edc0d8802b156e0f2c055810523de005c68e812501f600ac05b8693075d02de00b81d102ee0a543818d1708ad009600b835d03a205dc14a80fb004a22ac60982571e75009600b80fb024a007c99383b1005605dc14a8457004a167c12e817719f102ce00b80fb024a05dc58c80311b1a353c10c89db06b5015e25a84af21a6056402b40b186ce26d437d890a814b005c07d80a1818629d204cc449068d01ce0398a9281230b7c00b40879246000449f8949121a02040438125128d01fe03f9226810f25241a7890d048201fc4a682350fc620240bb90630b924cf2040c29f0d4616dc1bc854703ae02dc3f0806101be05e203fd1c924ba086c0bb941720c6186c6ef85c904f642f200dc1251616497495b852f21ea00142ef80cf25ea261437c80d10036021c0f9847900ae14040e281b680e71124551406980c23e14000403f826a00fa031c0ef08f9017e65b89bf09010066a268018809b169c88e8647018d00ae007801114d9008e4518a7507f2000200bc117004600aca268017003346046ef4017804605dc14a802b289a005c117801927e9005e0958023005635bc80f8177052a3f1ca26801712d6290c312861f147e51bc589402b8046018c015813903cd00ae015805f028e0744026405f80c6079c011404d80560134011812b024a05dc95b8017028e16442c68069202a514423c823b023a0b3c07382cd003e2c144b2936508da017c71d4069852a032a015c063004604ac0bb81e7016600ac8789144805705dc026802b004601a45b38cc707b101a6026811d256e008c0108743028e322c1b340638046099c1368ddf004609b49108c5a809b008c0958017079e013416784cd27f9013609580230b261c5484982d104ce377c011812b0b262b5c3d780728057008c095807d0fee013401580df142a262a026c07d03ca008a015c07d004603a40f24023825605dc092802300fa01fc6088069009a514401581390ca234a2015c12b009a00540bb812528a201a40318293005501360348177004630440958125010202cc5819015009a0892040c063004601fc0bb807d0ca2024404c80a105a202040c2817f28620bfc5c18ff4814304940728181030e22ac5678d191e19026603480170c4a26c2048c183031a0206a2e811f115501a60bb89b500c705dc0118c11049d008e95b8177024a01a40118081007a018a040d449001e296c0c540238102008ca8181250256018c03483bf202a26b422b8449134a53c45174081802601a6011930d00d101be5f881d7166901a60318139136205dc4da80690452018c0a18023025616bc0928017135e01bc4d681bf1eb600a412f406f848e189495b93a3145e086ca44808100de26b2040c7e3278a2dbc48c89ce80df18944048d27134901a6031814300460242031c02302ee04940318081044a4054034806f012307445374069844a405409292b7025605dc00b80910bde0474213858f09024894050824d049206fc1058a07003a04840c58f870516095445a810f00d102460928177044a4054037c14700de0472040c0630046003c7c08013256e05dc092812b28a2003c2078073291a17bc2bb9503037901ce0928ad880c700540928023004239ec0bb89b5009a00ac80a8407049a115a026c12b042240148568cfc804704940bb92b716ce0134a929015012208940ff8021028e0d9c031808103f2008a031c177052a018c171808680c704940bb8801003e0482011c02302ee04940269525202a024411292b716ce07fc0a38367052a2c640758a25291e2342011c06302ee04940269525202a024411292b716ce07fc0a3836700420a5406f80730546452c58c8081003e289414b802303f21cd44a3406382ee04940269525202a024411292b716ce07fc0a38367052a463c03180731632020451281f91275018e112802127be018a048cb67012102060bb81252a4a) (q (ReplayFast.packedGroup 6 0x24053805d0a3a4adc00289b903c600cc09e4005803e009402e851d024a4adc01984ad000a00342ef81d112da29fa019c3610049007eabd8024801b05dc0928025001202cc053805d010a4adc347801f001a027c2d181dd003a0a1c25e4025816601740928177256e015c01989b500ee009401c829518222d9c343852d00f202fc2878aa317ea2fac0e38fdf02923da409b80950026090c31d8166807301dc0128945007101de0198177256e2f4201cc03302ee302c0478039017e05dc01989b5024a143c5f5807701a5023e01982b1013900e60bb8033136a02cc02e8125256e177c00292d5007218e41cf81fd1ccd00960598125276e0092019c0c9018a04940bb808f134a26b44bd850508920c3451180d7121a115c4d98033026d023e02e80b50876036404781f881b302d421d805d024a2e9c0478446816b02d406bc12502ee4adc1ed85df04fa00b205ac0b50b92031406486a100ae017409280d315362e9c0e3942f17d202fc28781a321b23dbc5f393e30c36505c0e840d380ba141483b40c9818a02d402e812502ee4adc4dc85c917de2ecc224906d07b6034c27e9076818b4adc03040b580ae4adc5e58bf9024a2f945d4844907da2504948856105e22fca02bc05d024a4adc0a2851f026205f4033402580ba04940bb92b700164ed406481b102da009400783c900ad02260bb8089083229ea044c61b1676187c06c8b390053086c01492f2802f017400b40418a02064a019c0090639005e00b862501c5005e00b8625013a0224019857701ea01040198031043a3632044c089000200cc10e80170c4a05dc59d8aa3012602cc0628031016a363400a8011051206ac72440b59aee0044725409d82ee024e59d80b311b1022601992b700c2078410e8577038a417a019c62d0c4a186c019812502ee300c5518beb01124adc0a2800900c22fd428285b7038e41dc7b5809d25a9022605988d9000203140a88bf50b6e105a036c7c500f500ce00b862502ee2cea00bc0170c4a05dc55140298442377a00bc01701ce157431285770052381405a85ef01ce00a4702830b056218b430d89b312d601b49d14029802e0c2c07382b10c5a189430d84850052000495b8061095a0cf401980e501d100a6242801701ee16bc18580e70a8e0a7c31686250d3e186c243848900c200a41b48583099e13540bc815b01ae1f8415e86eb107e00cc0bb80eb01fd00ce2d78ebc805316bc2a3829f0d3e03e42d7848b091a00a40eb81d9016a161c75e87e90f361ee413180891d46024c01986df0de102d605a89b4802f0c2c31686250c3603bc00b857b0616039c31686250c3603ec3b5883701d903fe95b8001069e05dc5d78c0317d602ec87f40ed8d3e0a7c15d80d70a8e0ac487f84fb01fe0004076806101be040424284d282031a7c0728f1a81db151c14f869f090e03b41a18f1a81ff43fc15d92b700c212e42879125000a231207dc0e70fc6005c2bd830b0c5a189430d82b11ec203960df81771806290c072863481f316243fa86eb01de0ae200bc30b01ce151c14f862d0c4a186c07c80ef05621a7c15c876b0ede20543f684850b120da407d80610976123c24380011d56005c13c40fb825213ec1ac40f981ce18942db80e281df05dc075c3131806290c979860281d31f843f588fb0ece0cdc13c40e7861618b4312861b0aee039c0bb8c031486011489840e785622fd45f98a3d0ac201b6979872504360394275869100da377a072d06925e61c9410d82130d224e82071c1771369033e15880f50121005ea1e801681970b1c00b40c7821a005a061c10b002d03060898016816f045400b40b381f6005a058c2c3002d028e15f801681370b0400b408581f2005a02fc2c5002d0176116801680af04940cc81b68017005c116800a801f003c0088a54809b187c685404384360c02005c017024a015c026800b02ee00640218801022a0d7c5174043802e002c060817700ae04440858115009a026c0d2805d04f62d9c11090a9236e09940a5826b00861a44ab885570b4e0bf404281591442008402f8b831c9a072c4cf830516462d8430192390c3e172485b405f85fa05dc02f8aa112f62a9c55188bb1539017e09293e302ee0c14051838700be046c1c7818881470e241e5843b00c225044cf408580ca059202ec00b00ca017203bcd8b04023fa202ec01700ae0694060810b0222026c0058177009a0924a26805d0b52155c00b8057009a002c124944d049a06940bb8115024a008403b8085078e169c09d929a80ef005c060800b049a015c0108125009a0924a2681770216044404d81a500ba16a42a2868f02ca04540ca807719ce0f2c1c2843b01920ad49f180a300c214141af89b8814714dc3ea85610c6a4e8c3f185c9114d01de00b800b049a015c010804d049251340bb810b0222026c0b2843d022a049408d85f9042a0d7c19d405d8182156c2294057802e013416f4055803a0b8a026c017001604940bb80fb163206c455b804d00aa0b8c035808d003a05940bf8afa80ab005c026812501f606c4015817700164d1c1e58021003e0194510404d80160134028c1cf025d013600b800b01f604940bb8b1903622c14046804d00560d9c04280510b3216541af80b080a3005c026812502ee03ec582800b163206c4046805d06ce021401593b7156e015c028871b0712) (ReplayFast.packedGroup 6 0x26b4743813501b500ae002800908ae08a400680b300022644422802b136216c43898031069e2692015c009145e115c0058125135a00cc01581ba806700144bd8001274628bc22b800d006226941a781ed0892202425380bd136500c622b8a2f001a22bc51689b2805f002c015c03d00a5009630d861f18e5008e0048387007a0f1c9498d1706ae214200fc0b3025e15bc0a889c503d2031c7dd400f801202cc0058801199602dc3a0400d954e00140008c0b000a04944dc8025133e487c5f7800f0b92008c00f8c010016003414f80270b3a2ecc57a80b9035d009e5088008804b003c5fc40239372003c012401f801e00344dc85bd003e008c012c1c717f1008e4dc81d70b7a008c3a287ef04064d6c13d8c072a3a267a011c7e3232a2fe200fc6c90049003e1fe89b900a2003c9d58c0a801f0ff400480b300a207a400689b91802075c7d0400d801202cc59f4009801a003c003800911b2230c46e88c111560a9ca8d88d70c3e276c0a8825911aa192c0ed851f1f5202b40fa8d92801f001c1884009800e0c4400f800900d60494003800f003a0154516954d0702230a00fc005000e007c00488b71156000446e88d3119217240f6880911860c44011812511a1008e99e80bd11ad007e00388d8801f01ac4c6810302ca2adc9db8e2f23dd002600388b7061a227c003c005000e01c4004400781ea024400281251536002405c80f5005e003c0ca80fd15462a9c00f81f9000e11e4144898d0055007e4bd812502a2015c2e48a9c801f0014000800f12f62a8c018801f0046002c792803b03b5008e550861f0c9641e42de8026803f25ec55180310046049454d80090172007c04d80a3008e00cc54f4047800a03d4005815503f2076c00382890925007e0078023024a2a6c01780df001202e4018801f029a1a542ad8027006716f400b84c5006602ec5494033941614d200fc125153612242808e9f0dc61f4c091908d247e007c0b04031933e003e0928a9b005e003c18982a705fe01f4553402f800a00240528a9480470014000812515360024011806101c22a8c553897b0a0a3094350861b002e187c54f8aa12852156c0e985a306d243a4a00833d0f821efc6c087470fae2a7429a85330b9203f432d82068047001407a8023005a2a8c53d80611536121c5538505100a10ec0fc89c300e500ae14a802e801f2a8c002800901ea003c0508a94801f003c4bd8031001e0a54504823102a23fac2e49290801f2a9c0028009024a2a6c05c80f5001e011c01591771d16001c0a684fb02ba0e4c2018167156e507a015c125008e2a6c07a843b03f20544015874f07962a7419e8781006613ec28082d9004d011e54d80f5008e10ec0398a2516320232023c94100c1003e35080610d3e00cc34f8125153603d427d8501029a0a4403a804700162c6455b8aad001e079c0fb8988808f00140048125153602e44c68167080602640034033800a00240928a9b0172011c0ca898d000201cc54980f106920d3c0194047953614d43e9908d0da2186c30f8aa1153e002c384898d036900c614a80f512ba00ba016c0050001007e0058a9e801300b400480f5024a024400f897b0062011c72e8057005600747948fbb1fd6032c58c839e80af00ac6c6404792f600ee2e4803382a22a72018c00501ea03540d889e31c3d00b6004801f006625ec018812501ea2a6c0fc802d015e11e4a928b051936278a019ccf900664a4401d85c908ad00ee0198e5d003a00e64b68f6a8067007c0a88125052a002407a8a9b03f200b4144802f941225ec140803a803f2a8c004c125000a018c02b8001006603d4048802f20c618d4153803900ce0c4c02f80b1003e43cc7828008803f04d400f8d7b00f100260028001008e2a14a86800902aa2ff2033c2a70336206403d4039800a00042fe8473062601b43d8402f800a0c1402b80010066033c017806100d21a842828f0f0c5618a4881879f02de022a017c00500c6015c000803300ce00e403b802f239101de07a8091054e086c6bd922124e201dc027819302ea46aa03bc04728ad00e607a80910072086c9ec81530026017c00e8ddf1632338201cc005060a000401c93a280cf0014182830d00ae0004019806700ee0214047807900732d4c0e0844900721582047c005061a000449f81c1089200e40af4085800a00048798a850f6e07e422487e702a206445d44079829a00fa03bc9b3121a26949d18e870892053409a802d2542065a033c005061a03d4048806300ae00040198067121a4e8c153801e80cf018c182803300ee001407a8091054e018c00080570066007c06a80671cba05440ed401f81ea011c0358135003e01549984077a39212c45b081c316b9019e00280d502be172472e406399f2115c56c8e0d12da4a440e885c91ed5015e585800500020c145ad89ad17d600cc07a91e500ae2f940e085c9174e22bc035827117d1015e8f2822702a2002423c802c807700c46a74033800a04940008c0b17de26e40198bb3038211245fc8039805a054423c40339372018c5fc81c70b920ee2012c2d5169d007e09a81628037122411b400d85620242004c03b174e111c5f54005800a0244068800500ba02140bb92b70122006c004957100324c42004c009256e0174033812d130900260bb800501220494abe8478800b4adc03080250166))) (q (ReplayFast.packedGroup 6 0x49400c800d0022192c00a824100022cdc5f386a3003d005600280b30b7a1a7c7d481d700022ccc00f91f48027002c0018009001e07440038011001a02cc30d80170c3e00a45fd400b800a001c0018009001e07440928011037e0034059800b0002004c30d861f282e2fa45f992270b923e9401381350246005400d86fc802700140928019000606fc0068011003a000414f86a30016001c00781d100262f942e491e71f4a009c09a8123174e00842448097069e44945f490550a8a00d4a4a4013800a006400181bf001a004400e80010d46002c0078007003e057c2e4830d010e004c27d85050a0201840279227124250ba009c005003a000c007800d0022001c35180190002007c0af85c90d96436441b81f9123e0cf4009401f9f4a04d4091850123a21bf200ec00b001202cc006800f0112001c0018125003200440df8b35166617248fa8fa5004e04d401b8b2a801f00240078295003e000a003c019000638940e78009001a000c008801901660c9c0df801d060a2c8c9d18e4d000e32a4a324007800a00249d18011001a000c00c80b3064e049400e8e4d0b920c14591831916d60c2c003800b004608e40108173038200bc0a78f148047002c0048019142224da00ec305274638940e7802b16b90066011820880270024001801d03a202cc005801900260f1c08c83872002107c07982ff00862282011c011000606fc00680090166008c92e91c9145e29ec3518031005a090401286cd106e1f8c007815f0b9233ec2b4843b03f20cf4a4240318046497400181cf0626003400480b3004629ec3518a2f239249742978011000606fc0af85c9006200cc21d803b244e187c55d88111242082c01c403b8a5e371c10d8fdf007320046ef4033a3924974a179227021e4b8c02090d8806300140118a2f0022057c2e4800d2386000c0df94f700e60d3ca17807f0105008e2978003004607446178ad8805b068453d40238006073c00480b30046072c19393a300221584015c5c92079008e0068011001202cc0168023024604d437e85010f9a20f491f8a9f004a1b2c3518a7a80473e940014011954600145e080a90012000c059852f0056037c011801116ce3044110873720c618d417e8237140e1a4c0d980c309a500460048cf90a5e000c831863500222ebc0468d95004e02ac0108217034a279408d4011a0c600344da8cf90022000c0408bfd0016281a015c00d000633e40088229136a06fc011806120c6121c7028bfd0016009c5d7834f0966149c06e861b01d5008e0038092803f0744059801306be008408381e880232fd4007c1cf0007000c67c9063001e00441138bf480230014007800320c633e431a8341001a2fd4097856f024a300c5d78bfd0d1e005c02c803e801f0014001906319f218d41a08009136a2f0400680b3001e071c59d8c030d460a7c2a48011175e02040e08eb117fa02e43f0800b0aa60d2a008c2e31421003e55180038056000c2ae85c9007200240078011019a040a008c005001e000c000802b001a00240598011002a007c13f8125185211249f1401f800a0004001800901660034015800f002200541a785c90aba007c105944d0062155459c8aa1038e07047aa8f3101020d9c15b80b917f604940118e7700160cc2018c01f042e0024059944d000600ac00785c900623d447c7844b03de43c47e94031801202cca269385044213ac21e8dd91a2e03040b0401f80060024059800d0056003c0088015003e0884123401f800a00041a785c9046e0c042448123185a04945508be9038e1404271801ba43204ca00ac0050b920004549834716562eb40e392390d460a7c30f854910221f9c559877304160c4c00d4011801202cc008801f068d0046002800f024a00ac00185c900020024059834f002241a4123824d064e51340258d17005e0054814402f8b92072c38881c70cb900460a08229001202cc003822100ca46041258c0f1c6243c468a844b03e205bc0ce400f800a000c000802b001a002405991c9001e53dc0089227003f34c4834822100b500461a785c90c3e473484c87e304162024636400fa39200ac00185c9001a0024059812513da003c91395391076004400f81c723ea479477b942f0a622a0a00fc64b244e003400480b314f62a6c54183d100c213ec2808fdf029a486c3fe40118c3e02cc7b8863114f61a8c54186cd09f632ea001c02b001a00240598003003e00c4008815f29ee1c8c097856f15aa489c0f482410c961a440ed861f005d00c62b084b1068d0046001801f0056003400480b300622ea40819489145a54b400c801116ce2fcc8d6804c80631c8c09782270ade2eb45d58b2b0d221292001d29118b649743918002803f00ac00680090166007c0af91c90e4604bc2b7864b244e07a412086910c3e16f4017c9df0159007e00f856105ca15ba00fc02b003e00bc2de812517ce04bc5f2402f8056003400480b3024a2f945998723025e15bc5f48be70d22012200fc00507de0004015800d001214bc224801f005e00c40bd836720a500c6004800d0056007c29780b3006200640118bf100de005c7d48f9f12c62be2018c52f001a0184282907707b641b2017c009001a00ac00f81db0b7a00bc5f8401f800a00042ba833d164e01840a881db003d00ae0068a2f08ae4e8c01589af0e46089c09289b3134a) (q (ReplayFast.packedGroup 2 0x26004800b01662642002c0050016001c092800d00060024059800f021228bc0008995132e264c34f801e800300143518001003e26b2007c00b000e003c0228456801f001c0018009016600540e8400b800e000c00480b3001e07440058013002b00a43c1951e8027001400980090166000c00581e9000e) (ReplayFast.packedGroup 1 0x17700ba002c51780050016001c092800d0022000c00484570002186c30f94171365)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37553 : (runProg 6 (evenMask 217) (s37553,get4 s37553 0) p37553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h84 h90 h96 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s37553 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7748 u28 28),(R u1 Z12 1)⟩,⟨Z989,(R (R Z5186 u84 84) u127 127),Z989,Z989⟩,⟨Z1951,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),Z7040,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4527,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,(R Z5322 u90 90),Z1195,Z1195⟩,⟨Z2081,(R Z5810 u127 127),Z2081,Z2081⟩,⟨(R u57 Z2945 57),Z7232,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4886,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5401 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2404,Z6773,Z2404,Z2404⟩,⟨Z3378,(R (R Z7440 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5078 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z5573,Z1791,Z1791⟩,⟨Z2626,Z6873,Z2626,Z2626⟩,⟨Z3620,Z7586,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3859,(R Z7766 u28 28),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5210,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u7 Z1996 7),(R Z5692 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z7080,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z364 71),Z4745,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5846 u127 127),Z2145,Z2145⟩,⟨(R u57 Z3030 57),Z7278,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4936 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1590,(R (R Z5417 u90 90) u127 127),Z1590,Z1590⟩,⟨Z2438,(R (R Z6802 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3439,Z7480,Z3439,Z3439⟩⟩,⟨⟨(R Z781 u32 32),(R Z5111 u84 84),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1830,(R (R Z5598 u32 32) u96 96),Z1830,Z1830⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,⟨Z3668,(R (R Z7628 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4069 u32 32) u96 96),(R (R Z7799 u44 44) u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨Z1108,(R (R Z5243 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2035,Z5725,Z2035,Z2035⟩,⟨Z2855,Z7139,Z2855,Z2855⟩⟩,⟨⟨Z452,(R (R Z4800 u32 32) u96 96),Z452,Z452⟩,⟨Z1370,(R Z5364 u90 90),Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z6715,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3102 128),Z7338,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z652,(R (R Z4981 u32 32) u96 96),Z652,Z652⟩,⟨Z1715,Z5461,Z1715,Z1715⟩,⟨(R u128 Z2500 128),Z6828,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z873,(R Z5133 u84 84),Z873,Z873⟩,⟨(R Z1865 u108 108),(R (R Z5614 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2675,(R (R Z6942 u44 44) u108 108),Z2675,Z2675⟩,⟨Z3721,(R Z7688 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4429 u32 32) u96 96),Z7830,Z288⟩,⟨(R u7 Z1148 7),Z5288,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,Z5777,Z2061,Z2061⟩,⟨(R (R Z2900 u54 54) u64 64),Z7182,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4839,Z519,Z519⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5383 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6744 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5033,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u66 Z1756 66),(R (R Z5517 u32 32) u96 96),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2576,(R Z6845 u28 28),Z2576,Z2576⟩,⟨Z3566,Z7556,Z3566,Z3566⟩⟩,⟨⟨Z943,(R (R Z5164 u84 84) u127 127),Z943,Z943⟩,⟨Z1905,(R (R Z5630 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2698,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2698,Z2698⟩,⟨Z3775,(R (R Z7719 u44 44) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5650 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2757,Z7047,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R Z4619 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R Z5330 u90 90),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z5816 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7242,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z577,(R (R Z4905 u84 84) u90 90),Z577,Z577⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2409,Z6779,Z2409,Z2409⟩,⟨Z3385,(R Z7450 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5083 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5583 u127 127),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2637,Z6877,Z2637,Z2637⟩,⟨Z3642,(R Z7595 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7774,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5222 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z5698,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2833,Z7102,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4752 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1293 30),(R Z5352 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5852 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z7287 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z4947 u90 90),Z620,Z620⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5431 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2450 u127 127),Z6807,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z795,(R (R (R Z5118 u32 32) u84 84) u96 96),Z795,Z795⟩,⟨(R Z1839 u44 44),(R (R Z5602 u32 32) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2663,Z6911,Z2663,Z2663⟩,⟨Z3677,Z7632,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4201 u32 32) u96 96),Z7809,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5250,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨Z2864,Z7150,Z2864,Z2864⟩⟩,⟨⟨(R Z461 u2 2),(R (R Z4827 u32 32) u96 96),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1378,(R Z5371 u90 90),Z1378,Z1378⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨Z3231,(R (R Z7349 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z657,(R (R Z4985 u32 32) u96 96),Z657,Z657⟩,⟨Z1723,(R Z5502 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,(R Z7529 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z882,(R Z5140 u84 84),Z882,Z882⟩,⟨(R Z1869 u108 108),(R (R Z5618 u32 32) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2679,Z6957,Z2679,Z2679⟩,⟨Z3737,(R Z7694 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z4439 u32 32) u96 96),Z7841,(R u66 Z292 66)⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2068,(R Z5788 u127 127),Z2068,Z2068⟩,⟨Z2911,Z7196,Z2911,Z2911⟩⟩,⟨⟨Z538,Z4849,Z538,Z538⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5388 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2321 u61 61),Z6750,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7389,Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z5046 u127 127),Z705,Z705⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6852 u44 44) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3572,(R (R Z7561 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5172 u84 84),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R Z1921 u69 69),(R (R Z5634 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2706,(R (R Z7018 u44 44) u108 108),Z2706,Z2706⟩,⟨Z3782,(R (R Z7727 u44 44) u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3831,(R Z7757 u28 28),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1046,(R Z5201 u90 90),Z1046,Z1046⟩,⟨Z1977,Z5670,Z1977,Z1977⟩,⟨(R (R Z2766 u118 118) u125 125),Z7052,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4659,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z5821,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2962 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z584,(R Z4917 u84 84),Z584,Z584⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5409 u90 90),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2415,Z6788,Z2415,Z2415⟩,⟨Z3415,(R (R Z7457 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z5590 u32 32) u96 96),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2646,Z6881,Z2646,Z2646⟩,⟨Z3649,Z7607,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R (R Z7783 u44 44) u108 108),Z161⟩,⟨(R u30 Z1081 30),(R (R Z5235 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),Z5702,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,(R (R Z7124 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4771 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5356 u90 90),Z1341,Z1341⟩,⟨(R (R Z2186 u108 108) u122 122),Z5864,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3058 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z628,Z4960,Z628,Z628⟩,⟨(R u1 Z1663 1),(R (R Z5435 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6813,Z2463,Z2463⟩,⟨Z3471,Z7499,Z3471,Z3471⟩⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1845,(R (R Z5606 u32 32) u96 96),Z1845,Z1845⟩,⟨Z2667,Z6920,Z2667,Z2667⟩,⟨Z3707,Z7654,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z4317 u32 32) u96 96),(R (R Z7814 u44 44) u108 108),(R Z269 u2 2)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R Z5751 u127 127),Z2048,Z2048⟩,⟨(R Z2876 u127 127),Z7160,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u66 Z481 66),(R (R Z4831 u32 32) u96 96),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1388,(R Z5375 u90 90),Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z6730,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7359 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4989 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1734 u2 2),(R (R Z5509 u32 32) u96 96),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u57 Z2521 57),Z6837,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3522,Z7537,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R Z5145 u84 84),(R (R (R Z912 u81 81) u84 84) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,⟨Z1874,(R (R Z5622 u32 32) u96 96),Z1874,Z1874⟩,⟨Z2683,(R Z6972 u28 28),Z2683,Z2683⟩,⟨Z3756,(R (R Z7701 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4451 u32 32) u96 96),Z7846,(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5297 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z5794,Z2072,Z2072⟩,⟨(R u128 Z2921 128),Z7202,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R Z544 u67 67),Z4862,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1461,(R Z5393 u90 90),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6759,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3352,Z7398,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z5066 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z5541 u127 127),Z1771,Z1771⟩,⟨(R Z2610 u122 122),(R (R Z6859 u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3579,Z7566,Z3579,Z3579⟩⟩,⟨⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨Z1925,(R (R Z5638 u32 32) u96 96),Z1925,Z1925⟩,⟨(R Z2716 u84 84),Z7025,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3787,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3839,(R Z7762 u28 28),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1053,(R Z5205 u90 90),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5679 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2771 u125 125),(R Z7072 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4719 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),(R Z5837 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4927,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1572,(R Z5413 u90 90),Z1572,Z1572⟩,⟨Z2428,Z6795,Z2428,Z2428⟩,⟨Z3427,Z7474,Z3427,Z3427⟩⟩,⟨⟨Z771,(R (R (R Z5102 u32 32) u84 84) u96 96),Z771,Z771⟩,⟨Z1822,(R (R Z5594 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,⟨Z3656,(R (R Z7619 u44 44) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3883,(R (R Z7787 u44 44) u108 108),(R Z165 u2 2)⟩,⟨Z1088,(R (R Z5239 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2024,Z5715,Z2024,Z2024⟩,⟨Z2843,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z440,(R Z4793 u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5360 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2202,Z5869,Z2202,Z2202⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7326,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4969,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u1 Z1677 1),(R (R Z5439 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6817,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,(R (R Z5610 u32 32) u96 96),Z1851,Z1851⟩,⟨Z2671,(R (R Z6928 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3713,(R (R Z7682 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R Z4421 u32 32) u96 96),(R (R Z7823 u44 44) u108 108),(R u66 Z284 66)⟩,⟨(R u7 Z1141 7),Z5277,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z5759,Z2055,Z2055⟩,⟨Z2885,Z7164,Z2885,Z2885⟩⟩,⟨⟨Z499,(R (R Z4835 u32 32) u96 96),Z499,Z499⟩,⟨Z1392,(R Z5379 u90 90),Z1392,Z1392⟩,⟨Z2241,(R Z6738 u28 28),Z2241,Z2241⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7375,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z680,Z5017,Z680,Z680⟩,⟨Z1752,(R (R Z5513 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u121 Z2538 121),(R Z6841 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,Z7549,Z3546,Z3546⟩⟩,⟨⟨Z932,(R Z5153 u84 84),Z932,Z932⟩,⟨Z1894,(R (R Z5626 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2693,(R (R Z6988 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3761,(R (R Z7708 u44 44) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4463 u32 32) u96 96),(R (R Z7851 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1177,(R Z5309 u127 127),Z1177,Z1177⟩,⟨Z2077,Z5800,Z2077,Z2077⟩,⟨(R Z2927 u118 118),Z7221,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z548,Z4869,Z548,Z548⟩,⟨Z1487,(R Z5397 u90 90),Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z6766,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7417,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5073 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z5559,Z1779,Z1779⟩,⟨Z2619,Z6869,Z2619,Z2619⟩,⟨Z3608,(R Z7578 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z980,(R (R Z5182 u84 84) u127 127),Z980,Z980⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2731,(R (R Z7032 u44 44) u108 108),Z2731,Z2731⟩,⟨Z3803,(R Z7742 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨(R Z992 u28 28),(R Z5187 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1954,(R (R Z5647 u32 32) u96 96),Z1954,Z1954⟩,⟨(R (R Z2743 u54 54) u61 61),Z7041,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4539,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1198,(R Z5323 u90 90),Z1198,Z1198⟩,⟨Z2082,Z5812,Z2082,Z2082⟩,⟨(R u57 Z2946 57),Z7233,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4888 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5402 u90 90) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2406,Z6774,Z2406,Z2406⟩,⟨Z3380,(R Z7444 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5080 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1796,Z5575,Z1796,Z1796⟩,⟨Z2632,(R (R Z6874 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3627,(R Z7588 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z3860,(R Z7768 u28 28),(R u66 Z87 66)⟩,⟨(R Z1073 u69 69),Z5214,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z7089,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),Z4746,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5848,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z7279 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,(R (R (R Z4939 u32 32) u90 90) u96 96),Z599,Z599⟩,⟨Z1591,(R (R Z5418 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2440,Z6803,Z2440,Z2440⟩,⟨Z3441,(R (R Z7483 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5115 u32 32) u84 84) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1831,(R (R Z5599 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2660,Z6906,Z2660,Z2660⟩,⟨Z3671,(R (R Z7629 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4071 u32 32) u96 96),Z7803,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5244 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2036,(R Z5731 u127 127),Z2036,Z2036⟩,⟨Z2857,(R (R Z7141 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z453,(R (R Z4813 u32 32) u96 96),Z453,Z453⟩,⟨Z1372,(R Z5365 u90 90),Z1372,Z1372⟩,⟨(R Z2213 u44 44),Z6717,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z3104 128),(R (R Z7339 u44 44) u108 108),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z653,(R (R Z4982 u32 32) u96 96),Z653,Z653⟩,⟨Z1717,Z5467,Z1717,Z1717⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6829 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3506,(R Z7525 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z875,(R Z5135 u84 84),Z875,Z875⟩,⟨(R Z1866 u108 108),(R (R Z5615 u32 32) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2676,Z6946,Z2676,Z2676⟩,⟨Z3722,(R Z7689 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4431 u32 32) u96 96),Z7831,Z289⟩,⟨(R u7 Z1149 7),Z5289,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2062,(R Z5778 u127 127),Z2062,Z2062⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7184 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z525,Z4842,Z525,Z525⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5384 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6746,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z7386,Z3326,Z3326⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5035 u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u66 Z1757 66),(R (R Z5518 u32 32) u96 96),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6846 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,(R (R Z7557 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z961,(R Z5165 u84 84),Z961,Z961⟩,⟨Z1911,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1911,Z1911⟩,⟨Z2700,(R Z6999 u28 28),Z2700,Z2700⟩,⟨Z3776,(R (R Z7723 u44 44) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7754 u28 28),(R u1 Z17 1)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5651 u32 32) u96 96) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),(R Z5333 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2091 57),Z5817,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z7243,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z578,(R Z4906 u84 84),Z578,Z578⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2411,Z6780,Z2411,Z2411⟩,⟨Z3386,(R Z7451 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5085 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z5587 u32 32) u96 96),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2638,(R (R Z6878 u44 44) u108 108),Z2638,Z2638⟩,⟨Z3644,(R Z7596 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,Z7776,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5225,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5699,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2834,(R (R Z7103 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1294 30),(R Z5353 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5855,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R (R Z7288 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R Z4949 u90 90),Z621,Z621⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5432 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6808 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z7496,Z3447,Z3447⟩⟩,⟨⟨Z797,(R (R (R Z5119 u32 32) u84 84) u96 96),Z797,Z797⟩,⟨(R Z1842 u44 44),(R (R Z5603 u32 32) u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2664,Z6912,Z2664,Z2664⟩,⟨Z3689,Z7637,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4203 u32 32) u96 96),Z7810,Z247⟩,⟨(R (R Z1127 u94 94) u118 118),Z5251,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2045,Z5741,Z2045,Z2045⟩,⟨(R Z2872 u127 127),Z7156,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z462 u2 2),(R (R Z4828 u32 32) u96 96),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨Z1379,(R (R Z5372 u90 90) u127 127),Z1379,Z1379⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7354 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4986 u32 32) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1724,(R Z5505 u127 127),Z1724,Z1724⟩,⟨(R u57 Z2515 57),Z6833,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7530 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z885 u2 2),(R Z5141 u84 84),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1870 u108 108),(R (R Z5619 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,Z6965,Z2680,Z2680⟩,⟨Z3738,(R Z7695 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4443 u32 32) u96 96),(R (R Z7843 u44 44) u108 108),Z293⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,Z5790,Z2069,Z2069⟩,⟨(R u128 Z2912 128),Z7197,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4852,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1447,(R (R Z5389 u90 90) u127 127),Z1447,Z1447⟩,⟨Z2332,Z6751,Z2332,Z2332⟩,⟨Z3339,Z7390,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1766,Z5526,Z1766,Z1766⟩,⟨Z2602,Z6854,Z2602,Z2602⟩,⟨Z3574,(R (R Z7562 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5173 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z5635 u32 32) u96 96),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2709,Z7022,Z2709,Z2709⟩,⟨Z3783,(R (R Z7728 u44 44) u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3833,(R Z7758 u28 28),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1047,(R Z5202 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7062,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4663,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2099 57),(R Z5827 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z586,(R Z4918 u84 84),Z586,Z586⟩,⟨Z1553,(R Z5410 u90 90),Z1553,Z1553⟩,⟨Z2417,(R (R Z6789 u44 44) u108 108),Z2417,Z2417⟩,⟨Z3422,Z7462,Z3422,Z3422⟩⟩,⟨⟨Z754,(R Z5092 u84 84),Z754,Z754⟩,⟨Z1818,(R (R Z5591 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2649,Z6883,Z2649,Z2649⟩,⟨Z3651,(R (R Z7608 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3880,Z7784,(R Z162 u2 2)⟩,⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5704 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2839,(R Z7128 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),Z4774,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,(R Z5357 u90 90),Z1353,Z1353⟩,⟨(R (R Z2187 u110 110) u122 122),Z5866,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7310 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R Z5436 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6814 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3472,Z7500,Z3472,Z3472⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5123 u32 32) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1847,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1847,Z1847⟩,⟨Z2668,Z6921,Z2668,Z2668⟩,⟨Z3708,(R (R Z7674 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4319 u32 32) u96 96),Z7815,(R Z270 u2 2)⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,(R Z5752 u127 127),Z2050,Z2050⟩,⟨(R Z2877 u127 127),Z7161,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u66 Z484 66),(R (R Z4832 u32 32) u96 96),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1389,(R Z5376 u90 90),Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z6731,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7364,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1749,(R (R Z5510 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u57 Z2524 57),Z6838,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩,⟨⟨Z917,(R Z5148 u84 84),Z917,Z917⟩,⟨Z1879,(R (R Z5623 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2684,Z6976,Z2684,Z2684⟩,⟨Z3758,Z7703,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4453 u32 32) u96 96),Z7847,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5300,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2073,Z5796,Z2073,Z2073⟩,⟨(R u128 Z2922 128),Z7209,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4863,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1464,(R Z5394 u90 90),Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6760 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5550 u127 127),Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),Z6860,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3598,Z7572,Z3598,Z3598⟩⟩,⟨⟨Z974,(R Z5179 u84 84),Z974,Z974⟩,⟨Z1928,(R (R Z5639 u32 32) u96 96),Z1928,Z1928⟩,⟨(R Z2717 u84 84),Z7026,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3789,(R Z7739 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3841,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1058,(R Z5206 u90 90),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7076,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4727 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5345 u32 32) u90 90) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7266,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4930,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1574 u32 32),(R (R Z5414 u90 90) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2429,(R Z6796 u28 28),Z2429,Z2429⟩,⟨Z3430,(R (R Z7475 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z776,(R Z5105 u84 84),Z776,Z776⟩,⟨Z1824,(R (R Z5595 u32 32) u96 96),Z1824,Z1824⟩,⟨Z2656,Z6896,Z2656,Z2656⟩,⟨Z3658,(R (R Z7623 u44 44) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3884,(R (R Z7791 u44 44) u108 108),(R u66 Z180 66)⟩,⟨(R u30 Z1090 30),(R (R Z5240 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨Z2848,(R Z7134 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z443,(R Z4794 u90 90),Z443,Z443⟩,⟨(R Z1364 u28 28),(R Z5361 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,(R Z5871 u127 127),Z2204,Z2204⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7327,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4972,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1680,(R (R Z5440 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u128 Z2488 128),Z6818,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3500,(R (R Z7518 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z5127 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,(R (R Z5611 u32 32) u96 96),Z1854,Z1854⟩,⟨Z2672,Z6931,Z2672,Z2672⟩,⟨Z3715,(R (R Z7683 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R Z4423 u32 32) u96 96),Z7826,(R u66 Z285 66)⟩,⟨(R u7 Z1143 7),(R Z5284 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,Z5761,Z2057,Z2057⟩,⟨Z2888,Z7165,Z2888,Z2888⟩⟩,⟨⟨Z503,(R (R Z4836 u32 32) u96 96),Z503,Z503⟩,⟨Z1393,(R Z5380 u90 90),Z1393,Z1393⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨Z3317,Z7377,Z3317,Z3317⟩⟩,⟨⟨Z683,Z5018,Z683,Z683⟩,⟨(R u66 Z1753 66),(R (R Z5514 u32 32) u96 96),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u121 Z2544 121),(R Z6842 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7552,Z3547,Z3547⟩⟩,⟨⟨Z935,(R (R Z5156 u84 84) u127 127),Z935,Z935⟩,⟨Z1897,(R (R Z5627 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2694,(R Z6993 u28 28),Z2694,Z2694⟩,⟨Z3762,Z7713,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z4467 u32 32) u96 96) u127 127),Z7852,(R u71 Z322 71)⟩,⟨Z1182,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1182,Z1182⟩,⟨Z2078,Z5802,Z2078,Z2078⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R Z4875 u127 127),Z551,Z551⟩,⟨Z1490,(R Z5398 u90 90),Z1490,Z1490⟩,⟨Z2401,Z6767,Z2401,Z2401⟩,⟨Z3373,Z7421,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,Z5561,Z1782,Z1782⟩,⟨Z2620,(R (R Z6870 u44 44) u108 108),Z2620,Z2620⟩,⟨Z3610,Z7579,Z3610,Z3610⟩⟩,⟨⟨Z982,(R Z5183 u84 84),Z982,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5643 u32 32) u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2732,(R (R Z7033 u44 44) u108 108),Z2732,Z2732⟩,⟨Z3805,(R Z7743 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R Z994 u28 28),(R (R Z5189 u84 84) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1957,(R (R Z5648 u32 32) u96 96),Z1957,Z1957⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7043 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4551 u127 127),Z334,Z334⟩,⟨Z1201,(R (R Z5326 u90 90) u127 127),Z1201,Z1201⟩,⟨Z2083,(R Z5813 u127 127),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z573,Z4891,Z573,Z573⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5403 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2407,Z6777,Z2407,Z2407⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5081 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z5576 u127 127),Z1797,Z1797⟩,⟨Z2634,Z6875,Z2634,Z2634⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7770,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5215,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u71 Z2007 71),Z5696,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2830,(R (R Z7091 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),Z4748,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5849 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R (R Z7283 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,(R Z4945 u90 90),Z602,Z602⟩,⟨(R Z1600 u96 96),Z5423,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2448 u127 127),Z6804,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3443,(R (R Z7484 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z785,(R (R (R Z5116 u32 32) u84 84) u96 96),Z785,Z785⟩,⟨Z1834,(R (R Z5600 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2661,(R Z6907 u28 28),Z2661,Z2661⟩,⟨Z3672,Z7630,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4137 u32 32) u84 84) u96 96),Z7806,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5245 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,Z5735,Z2041,Z2041⟩,⟨Z2858,Z7146,Z2858,Z2858⟩⟩,⟨⟨Z456,Z4822,Z456,Z456⟩,⟨Z1373,(R Z5366 u90 90),Z1373,Z1373⟩,⟨(R Z2214 u44 44),Z6718,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z3115 128),Z7347,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z654,(R (R Z4983 u32 32) u96 96),Z654,Z654⟩,⟨Z1718,Z5479,Z1718,Z1718⟩,⟨Z2507,Z6830,Z2507,Z2507⟩,⟨Z3509,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z877,(R Z5136 u84 84),Z877,Z877⟩,⟨Z1867,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1867,Z1867⟩,⟨Z2677,Z6953,Z2677,Z2677⟩,⟨Z3733,(R Z7690 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z4435 u32 32) u96 96),(R (R Z7833 u44 44) u108 108),(R u66 Z290 66)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z5786,Z2064,Z2064⟩,⟨(R (R Z2904 u54 54) u64 64),Z7187,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z526,Z4843,Z526,Z526⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5386 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6747,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,Z7387,Z3333,Z3333⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5041 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u66 Z1758 66),(R (R Z5519 u32 32) u96 96),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6847 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3569,Z7558,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5166 u84 84),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z5632 u32 32) u96 96),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2703,Z7003,Z2703,Z2703⟩,⟨Z3778,Z7724,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R u1 Z18 1) u2 2)⟩,⟨Z1032,(R Z5198 u90 90),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,(R (R Z7049 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z4635,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u32 32),(R Z5334 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),Z5818,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R (R Z7244 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z580,(R (R (R Z4908 u32 32) u84 84) u96 96),Z580,Z580⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5407 u90 90) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2412,(R Z6783 u28 28),Z2412,Z2412⟩,⟨Z3388,(R Z7452 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5086 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z5588 u32 32) u96 96),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2643,(R (R Z6879 u44 44) u108 108),Z2643,Z2643⟩,⟨Z3645,Z7599,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7778 u44 44) u108 108),Z141⟩,⟨(R u30 Z1078 30),Z5229,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2016 71),Z5700,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,(R (R Z7114 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R Z4762 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1305 30),(R Z5354 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5859 u127 127),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3047 121),Z7301,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z623,(R (R Z4951 u90 90) u127 127),Z623,Z623⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5433 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),Z6809,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3469,(R (R Z7497 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z799,(R (R (R Z5120 u32 32) u84 84) u96 96),Z799,Z799⟩,⟨(R Z1843 u44 44),(R (R Z5604 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2665,Z6916,Z2665,Z2665⟩,⟨Z3691,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R Z7812 u44 44) u108 108),Z263⟩,⟨(R (R Z1128 u94 94) u118 118),Z5256,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2046,(R Z5742 u127 127),Z2046,Z2046⟩,⟨(R Z2873 u127 127),Z7158,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u66 Z477 66),(R (R Z4829 u32 32) u96 96),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1381,(R Z5373 u90 90),Z1381,Z1381⟩,⟨Z2233,(R (R Z6727 u44 44) u108 108),Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7356 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4987 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1726,(R Z5507 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2516 57),Z6834,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,Z7533,Z3519,Z3519⟩⟩,⟨⟨(R Z887 u2 2),(R Z5142 u84 84),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1871,(R (R Z5620 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2681,(R (R Z6967 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3739,(R Z7696 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4445 u32 32) u96 96),(R (R Z7844 u44 44) u108 108),(R Z297 u69 69)⟩,⟨(R u71 Z1167 71),Z5295,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z5791,Z2070,Z2070⟩,⟨(R u128 Z2913 128),(R (R Z7198 u44 44) u108 108),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4853,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u30 Z1449 30),(R Z5390 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2336,(R Z6754 u28 28),Z2336,Z2336⟩,⟨Z3341,Z7391,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z5061 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,Z5529,Z1767,Z1767⟩,⟨(R (R Z2607 u118 118) u122 122),Z6857,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3575,(R (R Z7563 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z5175 u84 84),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5636 u32 32) u96 96),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2714 u84 84),(R (R Z7023 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3784,(R (R Z7729 u44 44) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3835,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1049,(R Z5203 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5673,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7063,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4671 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5342 u32 32) u90 90) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u57 Z2100 57),(R Z5831 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7255 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z589,(R Z4921 u90 90),Z589,Z589⟩,⟨Z1566,(R (R Z5411 u90 90) u127 127),Z1566,Z1566⟩,⟨Z2420,Z6791,Z2420,Z2420⟩,⟨Z3424,Z7466,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z5095 u84 84),Z758,Z758⟩,⟨Z1819,(R (R Z5592 u32 32) u96 96),Z1819,Z1819⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,⟨Z3653,(R (R Z7614 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3881,Z7785,(R Z163 u2 2)⟩,⟨(R u30 Z1084 30),(R (R Z5237 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2022 71),(R Z5706 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2840,(R Z7131 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),Z4778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5358 u90 90),Z1355,Z1355⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5867 u127 127),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z7314,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,Z4962,Z635,Z635⟩,⟨(R u1 Z1668 1),(R (R Z5437 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6815,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3491,(R (R Z7508 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1848,(R (R Z5608 u32 32) u96 96),Z1848,Z1848⟩,⟨Z2669,Z6926,Z2669,Z2669⟩,⟨Z3710,(R (R Z7678 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4369 u32 32) u96 96),Z7817,Z271⟩,⟨(R u7 Z1137 7),Z5265,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z5753,Z2052,Z2052⟩,⟨Z2878,Z7162,Z2878,Z2878⟩⟩,⟨⟨(R (R Z489 u73 73) u90 90),(R (R Z4833 u32 32) u96 96),(R (R Z489 u73 73) u90 90),(R (R Z489 u73 73) u90 90)⟩,⟨Z1390,(R Z5377 u90 90),Z1390,Z1390⟩,⟨(R Z2239 u108 108),Z6736,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7371,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u30 Z669 30),Z5015,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1750,(R (R Z5511 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u57 Z2525 57),(R Z6839 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3525,Z7544,Z3525,Z3525⟩⟩,⟨⟨Z921,(R Z5149 u84 84),Z921,Z921⟩,⟨Z1885,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1885,Z1885⟩,⟨Z2685,(R (R Z6978 u44 44) u108 108),Z2685,Z2685⟩,⟨Z3759,Z7705,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4455 u32 32) u96 96),Z7848,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5302 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,Z5797,Z2074,Z2074⟩,⟨Z2923,(R (R Z7211 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨Z546,Z4865,Z546,Z546⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),Z6762,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3355,(R (R Z7407 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z5070 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1776,Z5552,Z1776,Z1776⟩,⟨(R (R Z2612 u118 118) u122 122),Z6863,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3603,Z7573,Z3603,Z3603⟩⟩,⟨⟨Z976,(R Z5180 u84 84),Z976,Z976⟩,⟨Z1931,(R (R Z5640 u32 32) u96 96),Z1931,Z1931⟩,⟨(R Z2718 u84 84),(R (R Z7027 u44 44) u108 108),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3792,(R Z7740 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3854,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1064,(R (R Z5207 u90 90) u127 127),Z1064,Z1064⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z7077,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4734,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z7267,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4931,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1577 u32 32),(R Z5415 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2432,Z6800,Z2432,Z2432⟩,⟨Z3434,Z7477,Z3434,Z3434⟩⟩,⟨⟨(R Z779 u32 32),(R Z5107 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1825,(R (R Z5596 u32 32) u96 96),Z1825,Z1825⟩,⟨Z2657,(R (R Z6897 u44 44) u108 108),Z2657,Z2657⟩,⟨Z3663,Z7624,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3885,(R (R Z7792 u44 44) u108 108),(R u66 Z182 66)⟩,⟨Z1103,(R (R Z5241 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2031,Z5722,Z2031,Z2031⟩,⟨Z2852,(R Z7135 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z447,(R Z4795 u90 90),Z447,Z447⟩,⟨(R Z1365 u28 28),(R (R Z5362 u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z5872 u127 127),Z2207,Z2207⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7328 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z4979 u32 32) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1712,(R (R Z5441 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2489,Z6823,Z2489,Z2489⟩,⟨Z3501,Z7519,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z5128 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,(R (R Z5612 u32 32) u96 96),Z1860,Z1860⟩,⟨Z2673,Z6940,Z2673,Z2673⟩,⟨Z3716,(R (R Z7684 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z4425 u32 32) u96 96),(R (R Z7827 u44 44) u108 108),(R u66 Z286 66)⟩,⟨(R u7 Z1145 7),Z5285,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5767 u127 127),Z2058,Z2058⟩,⟨Z2897,(R (R Z7168 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z514,(R (R (R Z4837 u32 32) u96 96) u127 127),Z514,Z514⟩,⟨Z1430,(R (R Z5381 u90 90) u127 127),Z1430,Z1430⟩,⟨Z2306,Z6742,Z2306,Z2306⟩,⟨Z3318,Z7383,Z3318,Z3318⟩⟩,⟨⟨Z689,Z5022,Z689,Z689⟩,⟨(R u66 Z1754 66),(R (R Z5515 u32 32) u96 96),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩,⟨Z3550,Z7554,Z3550,Z3550⟩⟩,⟨⟨Z938,(R Z5157 u84 84),Z938,Z938⟩,⟨Z1899,(R (R Z5628 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2695,(R Z6995 u28 28),Z2695,Z2695⟩,⟨Z3763,(R (R Z7714 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4511 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R Z5318 u90 90),Z1189,Z1189⟩,⟨Z2079,Z5803,Z2079,Z2079⟩,⟨(R u57 Z2940 57),(R (R Z7223 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,Z4876,Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5399 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2402,Z6768,Z2402,Z2402⟩,⟨Z3375,(R Z7434 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5076 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z5566,Z1787,Z1787⟩,⟨Z2623,Z6871,Z2623,Z2623⟩,⟨Z3611,Z7582,Z3611,Z3611⟩⟩,⟨⟨Z983,(R Z5184 u84 84),Z983,Z983⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5644 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z7034,Z2735,Z2735⟩,⟨Z3806,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R Z7752 u28 28),(R u1 Z15 1)⟩,⟨(R Z995 u28 28),(R (R Z5191 u84 84) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1963,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1963,Z1963⟩,⟨(R Z2745 u61 61),Z7045,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4587 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u32 32),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5815 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7238 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z575,(R Z4904 u84 84),Z575,Z575⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5404 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2408,Z6778,Z2408,Z2408⟩,⟨Z3384,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5082 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1799,Z5582,Z1799,Z1799⟩,⟨Z2635,Z6876,Z2635,Z2635⟩,⟨Z3635,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R (R Z7772 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5218,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u71 Z2010 71),(R Z5697 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2831,Z7101,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z367 71),(R Z4751 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5851 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3033 57),Z7284,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z611,(R Z4946 u90 90),Z611,Z611⟩,⟨(R (R Z1601 u96 96) u127 127),Z5427,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2449,Z6805,Z2449,Z2449⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨Z788,(R (R (R Z5117 u32 32) u84 84) u96 96),Z788,Z788⟩,⟨Z1837,(R (R Z5601 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2662,Z6909,Z2662,Z2662⟩,⟨Z3675,Z7631,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R Z7808 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2042,Z5736,Z2042,Z2042⟩,⟨Z2863,Z7147,Z2863,Z2863⟩⟩,⟨⟨Z459,(R (R Z4826 u32 32) u96 96),Z459,Z459⟩,⟨Z1375,(R Z5370 u90 90),Z1375,Z1375⟩,⟨Z2226,Z6723,Z2226,Z2226⟩,⟨(R (R Z3121 u108 108) u122 122),Z7348,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4984 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1720,(R Z5498 u127 127),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R Z7528 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z879,(R Z5138 u84 84),Z879,Z879⟩,⟨(R Z1868 u108 108),(R (R Z5617 u32 32) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2678,(R (R Z6955 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3735,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z4437 u32 32) u96 96),Z7835,(R u66 Z291 66)⟩,⟨(R u71 Z1161 71),(R Z5291 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R Z5787 u127 127),Z2067,Z2067⟩,⟨(R u128 Z2909 128),(R Z7192 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z529,Z4846,Z529,Z529⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5387 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6748,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3335,(R (R Z7388 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5044,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1759 u97 97),(R (R (R Z5520 u32 32) u96 96) u127 127),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,Z7559,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5171 u84 84) u127 127),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5633 u32 32) u96 96),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2704,Z7011,Z2704,Z2704⟩,⟨Z3780,Z7726,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3830,(R Z7756 u28 28),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1044,(R Z5200 u90 90),Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),Z5661,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,Z7051,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),(R Z4647 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R Z5335 u90 90),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z5820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7251 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,(R Z4915 u84 84),Z583,Z583⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5408 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2413,Z6787,Z2413,Z2413⟩,⟨Z3413,Z7455,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u67 67),(R (R Z5589 u32 32) u96 96),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2645,(R (R Z6880 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3647,Z7603,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z7782,Z160⟩,⟨Z1079,Z5230,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5701 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z7122,Z2837,Z2837⟩⟩,⟨⟨Z386,(R Z4768 u90 90),Z386,Z386⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5355 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5861 u127 127),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7302,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R (R Z4953 u32 32) u96 96),Z625,Z625⟩,⟨(R Z1605 u127 127),(R (R Z5434 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,⟨Z3470,Z7498,Z3470,Z3470⟩⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1844 u44 44),(R (R Z5605 u32 32) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨Z3696,(R Z7649 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R (R Z4263 u32 32) u90 90) u96 96),(R (R Z7813 u44 44) u108 108),(R Z268 u2 2)⟩,⟨Z1129,(R Z5257 u127 127),Z1129,Z1129⟩,⟨Z2047,Z5750,Z2047,Z2047⟩,⟨(R Z2875 u127 127),(R (R Z7159 u44 44) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z479,(R (R Z4830 u32 32) u96 96),Z479,Z479⟩,⟨Z1384,(R Z5374 u90 90),Z1384,Z1384⟩,⟨(R Z2236 u108 108),Z6729,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4988 u32 32) u96 96),Z663,Z663⟩,⟨Z1729,(R Z5508 u127 127),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R (R Z6835 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R (R Z7535 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u66 Z909 66),(R Z5144 u84 84),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1873,(R (R Z5621 u32 32) u96 96),Z1873,Z1873⟩,⟨Z2682,Z6969,Z2682,Z2682⟩,⟨Z3754,Z7699,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4447 u32 32) u96 96),(R (R Z7845 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z5793,Z2071,Z2071⟩,⟨Z2914,Z7200,Z2914,Z2914⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4856,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u30 Z1455 30),(R Z5391 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2339,Z6758,Z2339,Z2339⟩,⟨Z3351,(R (R Z7394 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z5065 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,Z5539,Z1768,Z1768⟩,⟨(R (R Z2608 u118 118) u122 122),Z6858,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3577,Z7564,Z3577,Z3577⟩⟩,⟨⟨Z971,(R (R Z5177 u84 84) u127 127),Z971,Z971⟩,⟨Z1924,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1924,Z1924⟩,⟨(R Z2715 u84 84),Z7024,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3786,(R Z7735 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3837,(R Z7761 u28 28),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1051,(R Z5204 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z5674,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7064 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4691 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2102 57),(R Z5836 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z7259,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z593,(R (R Z4924 u32 32) u96 96),Z593,Z593⟩,⟨Z1571,(R Z5412 u90 90),Z1571,Z1571⟩,⟨Z2423,Z6793,Z2423,Z2423⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩,⟨⟨Z765,(R Z5097 u84 84),Z765,Z765⟩,⟨Z1821,(R (R Z5593 u32 32) u96 96),Z1821,Z1821⟩,⟨Z2652,Z6893,Z2652,Z2652⟩,⟨Z3654,Z7615,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3882,Z7786,(R Z164 u2 2)⟩,⟨(R u30 Z1087 30),(R (R Z5238 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2023 71),Z5711,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,(R Z7132 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z5359 u90 90),Z1358,Z1358⟩,⟨Z2189,(R Z5868 u127 127),Z2189,Z2189⟩,⟨Z3071,(R (R Z7316 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z641,(R (R Z4966 u32 32) u96 96),Z641,Z641⟩,⟨(R u1 Z1672 1),(R (R Z5438 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6816,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3495,(R Z7512 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1850,(R (R Z5609 u32 32) u96 96),Z1850,Z1850⟩,⟨Z2670,Z6927,Z2670,Z2670⟩,⟨Z3712,Z7679,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4371 u32 32) u96 96),Z7822,(R Z272 u2 2)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z5754,Z2053,Z2053⟩,⟨Z2884,(R (R Z7163 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z493,(R (R Z4834 u32 32) u96 96),Z493,Z493⟩,⟨Z1391,(R Z5378 u90 90),Z1391,Z1391⟩,⟨(R Z2240 u108 108),Z6737,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7372,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨(R u66 Z1751 66),(R (R Z5512 u32 32) u96 96),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u121 Z2535 121),(R Z6840 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R (R Z7548 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨Z1893,(R (R Z5625 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2686,Z6986,Z2686,Z2686⟩,⟨Z3760,Z7707,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4459 u32 32) u96 96),(R (R Z7849 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5308,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2075,Z5799,Z2075,Z2075⟩,⟨(R u128 Z2924 128),Z7213,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z547,Z4868,Z547,Z547⟩,⟨Z1485,(R (R Z5396 u90 90) u127 127),Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z6763,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3357,Z7409,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5072 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1777,Z5553,Z1777,Z1777⟩,⟨Z2613,(R (R Z6865 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3606,(R (R Z7574 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨Z977,(R Z5181 u84 84),Z977,Z977⟩,⟨Z1937,(R (R Z5641 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2719,(R (R Z7031 u44 44) u108 108),Z2719,Z2719⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3858,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5209 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u7 Z1993 7),(R Z5686 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,(R (R Z7078 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4738 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5842 u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z3029 57),Z7272,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4932,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1579,(R (R Z5416 u90 90) u127 127),Z1579,Z1579⟩,⟨Z2434,Z6801,Z2434,Z2434⟩,⟨Z3437,(R (R Z7479 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z780,(R Z5109 u84 84),Z780,Z780⟩,⟨Z1828,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1828,Z1828⟩,⟨Z2658,Z6904,Z2658,Z2658⟩,⟨Z3665,Z7625,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z185,Z3886,Z7796,Z185⟩,⟨Z1105,(R (R Z5242 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2032,Z5723,Z2032,Z2032⟩,⟨Z2854,(R Z7136 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z450,(R Z4796 u90 90),Z450,Z450⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6714,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7337,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z4980 u32 32) u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1713,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1713,Z1713⟩,⟨(R u128 Z2490 128),Z6824,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3503,Z7520,Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z5132 u84 84),Z864,Z864⟩,⟨Z1863,(R (R Z5613 u32 32) u96 96),Z1863,Z1863⟩,⟨Z2674,Z6941,Z2674,Z2674⟩,⟨Z3719,Z7685,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4427 u32 32) u96 96),(R (R Z7828 u44 44) u108 108),Z287⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z5775,Z2059,Z2059⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7169 u44 44) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4838,Z515,Z515⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5382 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2310,Z6743,Z2310,Z2310⟩,⟨Z3319,(R (R Z7384 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z699 u94 94),Z5029,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R (R Z5516 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2570,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2570,Z2570⟩,⟨Z3564,Z7555,Z3564,Z3564⟩⟩,⟨⟨Z940,(R Z5158 u84 84),Z940,Z940⟩,⟨Z1900,(R (R Z5629 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2697,(R Z6996 u28 28),Z2697,Z2697⟩,⟨Z3764,Z7718,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1194,(R Z5320 u90 90),Z1194,Z1194⟩,⟨Z2080,(R Z5806 u127 127),Z2080,Z2080⟩,⟨(R u57 Z2941 57),(R Z7228 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4882 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5400 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2403,Z6771,Z2403,Z2403⟩,⟨Z3376,Z7438,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5077 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5568,Z1788,Z1788⟩,⟨Z2625,Z6872,Z2625,Z2625⟩,⟨Z3613,(R (R Z7584 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z986,(R Z5185 u84 84),Z986,Z986⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5645 u32 32) u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7037,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,(R Z7745 u28 28),Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37553 ok37553)

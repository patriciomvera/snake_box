import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s39068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 12953329817) (lf 10200907800) (lf 12953329817) (lf 12953329817)) (node (lf 127007486189767) (lf 981884780365316150) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 891813890416492552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351106279510458404) (lf 954846691000483864) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12249052438445024641036) (lf 9372062984415078187066) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040927441) (lf 7010438369321756573716) (lf 16040927441) (lf 16040927441))) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429617172) (lf 1035944469373550668) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14093884496544902529086) (lf 8560054952304818077732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094446217) (lf 1144019866924613643) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833759) (lf 1035933474257109036) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913153249393756454942) (lf 9150621011627589025888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 1044946176573243466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 83567984345112) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 981884781439172662) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 936823495189987336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887652990688889487364) (lf 10200743943) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 1116976278525526040) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 8486457142587358347328) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7453178242589612261398) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 7113900039) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 14227898452) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104726) (lf 7114358860) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 891802892078989348) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 6711509003) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 7114162220) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612367) (lf 936856482887630916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 936856480538820676) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 4630618117) (lf 4630618117)) (node (lf 11074289796) (lf 8486322012608304431128) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147913) (lf 1144014369366818870) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 7674512144379207122956) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 83572212662296) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 102266795671606) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 1117002666804346952) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 909809594007109654) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 981884783385329718) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 15435874404) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189267) (lf 1008922871877861460) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293453) (lf 792726998811541546) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 1144030862645379156) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 123152013983788) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 666607517547266056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 900803493458673688) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1008908577555447866) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 7453250294686092181516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 12886040640) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 8486511190180933402696) (lf 1728707) (lf 1728707)) (node (lf 206716307046488) (lf 855768597501820954) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945346069) (lf 981886982677020730) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 100062672109612) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060489244826) (lf 9150593986731289870426) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 1044936280431722544) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 123154631311456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 8486340043499488362550) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 10201169944) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 1116992771199696950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 7305766411889671651336) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719403) (lf 981868288764755992) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8265042170506912530496) (lf 6376005711) (lf 6376005711)) (node (lf 1908913) (lf 720657310145576980) (lf 1908913) (lf 1908913))) (node (node (lf 1543675923) (lf 109960491499564) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 1008926169741606988) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310257855) (lf 792723700276658212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 828750302635278472) (lf 954873077803057163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9371810785588751483038) (lf 109956263641132) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321435) (lf 9372063005305799114848) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 1071984267011932264) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 83569594957848) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 8486511180285328752694) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 83571943768088) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 12482723884) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 981890278594658368) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 720658409657204758) (lf 2023635) (lf 2023635))) (node (node (lf 10268876947) (lf 136347495268363) (lf 10268876947) (lf 10268876947)) (node (lf 136351858475160) (lf 139652204838996) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332425) (lf 1144040757645852748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 999889283538681892) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 981901273039798283) (lf 10403094669) (lf 10403094669)) (node (lf 106115624206496) (lf 1008922871206674476) (lf 106115624206496) (lf 106115624206496)) (node (lf 9371954918371161129118) (lf 6272523563778688778248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 1071964470836396100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 7379535382582227583000) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035209) (lf 8486367067296275890234) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076801099) (lf 8781316788803793485836) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433739) (lf 1116976279532273688) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 116560447045686) (lf 483379) (lf 483379)) (node (lf 15101206673) (lf 954873078876897352) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615582834835) (lf 1008906381418037302) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 15435907174) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398212635) (lf 116555346903124) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 101166478983210) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 119853479051275) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1144037459110920236) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 7231799291609604079624) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162431))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 8486403077401597247512) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860593516682) (lf 8265096210403906191418) (lf 119860593516682) (lf 119860593516682)) (node (lf 110621361574202983892762670) (lf 792710506137124876) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 136351925076026) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972369429) (lf 1035937872303915080) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712122552) (lf 891813892027105312) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143619751945) (lf 1116994971229945914) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117051) (lf 900822184887795756) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321755) (lf 1117012562409193562) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 891809489148756016) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293649) (lf 7114358795) (lf 53330676293649) (lf 53330676293649)) (node (lf 109964384813188) (lf 864791190724673590) (lf 109964384813188) (lf 109964384813188)) (node (lf 15504007331) (lf 738665111585325064) (lf 15504007331) (lf 15504007331)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 10201366552) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 954863183272247350) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 882780299661443080) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8486511163792654336024) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 954868679756578880) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 7305793440084505690132) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 116557561364524) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 15033172044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 1117012562409111628) (lf 14967005335) (lf 14967005335)) (node (lf 140204243140798) (lf 1044936279626416164) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10404368998033136959498) (lf 109957874253835) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 109957874253868) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 139646433312868) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 8191264200311683235902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 3020202019) (lf 1143997876691894296) (lf 3020202019) (lf 3020202019)) (node (lf 57729796874249) (lf 1035927976699265078) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 864774700399067160) (lf 385035) (lf 385035)) (node (lf 8781505959783715651750) (lf 14227767340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 105560230625344) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 891813891356016662) (lf 1728691) (lf 1728691))) (node (node (lf 14295441557) (lf 139647305891884) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 14630600794) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 8265123246295321624660) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7305793449980110340134) (lf 3211529) (lf 3211529))) (node (node (lf 10738679948) (lf 116554944118791) (lf 10738679948) (lf 10738679948)) (node (lf 4765294659) (lf 1117009263874179116) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 630578720528236552) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522869) (lf 8560226107782356140102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 837753100285984792) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044945627757707400) (lf 8043681238323460374586) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13355992209000575549482) (lf 828752500785184780) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1695879) (lf 1138732) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 9371900862525073948744) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 7305676349792728727578) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 100064618692662) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 17046683754) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961242) (lf 9150621005030519259220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 7674701312056231444522) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 1117012563415990362) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 1117019159478976556) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709957996704) (lf 8559964864919107715080) (lf 123709957996704) (lf 123709957996704)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 954846689524023320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 981886980462428218) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 7453340366678639755276) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940489) (lf 819211) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 119859653066816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076869) (lf 1035937872572366920) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 7305793446681575456800) (lf 1007723) (lf 1007723))) (node (node (lf 10330573015638421454868) (lf 1144016568389681163) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200686117039) (lf 102261695397932) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 1117012562409242714) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 936853188446388286) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919787536) (lf 139647037456484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 6494019600652427411464) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 891787498916200456) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1035911484024848408) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1116998268757835840) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7674755343157132083220) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 123154362794028) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 16643981388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 123152416637004) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 882795692824231972) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 116557561364556) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047604256) (lf 116553870311468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862815) (lf 1144050653250650218) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522861) (lf 8560181070686570725444) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 6778298373) (lf 7822239225953552613400) (lf 6778298373) (lf 6778298373)) (node (lf 128106595147973) (lf 1035927976967716918) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 954846693215076376) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 15435874348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 981894675969966152) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 8560172038198548529174) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 864791188308672523) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 126458870415456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769369) (lf 9150566961834990714964) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1117009263874179079) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1035947767908483116) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 7010429355525432049672) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473719) (lf 8560289158177139441734) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8043645190834743672856) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 9150485882748046737466) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 8191093036038052151308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 12482723851) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669939748) (lf 109963645616186) (lf 20669939748) (lf 20669939748)) (node (lf 14698586323) (lf 981894677043822664) (lf 14698586323) (lf 14698586323)) (node (lf 66528440295513) (lf 855785094605422618) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6715326495144419672198) (lf 1144014369366392843) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956063) (lf 954863182198259756) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 9372062998708729348180) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 8560172049193664806954) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 123152013983755) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1144050653250650156) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7010483398720960593928) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 8043735262827291246616) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1035930175990972474) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 7674755338759085572108) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715081) (lf 15435874315) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 139650862661696) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200349672429731908) (lf 9372062992111659581512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 25502367836) (lf 7231889378995314442276) (lf 25502367836) (lf 25502367836))) (node (node (lf 101715631349911) (lf 1035933476472012864) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866551) (lf 105558217064492) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701915) (lf 123152416669792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 1071964475802632260) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910169) (lf 136347495776267) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736542807803314182) (lf 900819988146356278) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 100065759117336) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 1008906378532192310) (lf 15503794375) (lf 15503794375)) (node (lf 61029808365607) (lf 936849886690279432) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351106279510458380) (lf 9150539907251877609496) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 900825483691229248) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 675621313871790100) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027202705) (lf 17046683659) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 13422592072) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 116555346772044) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902398014) (lf 828759099465662500) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715631349897) (lf 109956263641095) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084410014100092207262) (lf 105560230330412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913288357932669026334) (lf 9371981940512506298464) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3326247) (lf 114361558040656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 954846689523761176) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 9150566945342316298294) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 999873890375893000) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797105876965343236) (lf 10201653272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 1143997876692402200) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 954868681233039424) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 5704425491) (lf 7113900043) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897432) (lf 126458065109076) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254024700054) (lf 136347495727180) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326211) (lf 909817290588504100) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539877081226) (lf 126452897726540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 136347495530540) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612319) (lf 5460866824533992112136) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 8781587035567761784900) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (node (lf 11074289796) (lf 819738702179123224) (lf 11074289796) (lf 11074289796)) (node (lf 128107132035269) (lf 9372062982216054931510) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 666609716570521612) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 105565330604086) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101206729) (lf 1144024264971223112) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 936831191771381782) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632912558071889926) (lf 981884780365135883) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 104466155454634) (lf 868452) (lf 104466155454634) (lf 104466155454634)) (node (lf 52233044189211) (lf 9150593983432754987092) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 8560081977201117233194) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1144030862041055243) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1035951066443415596) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 5903633718300100444168) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473723))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 102261292892218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 765688908372852748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 13422878792) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 12483067962) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 1008916274808094792) (lf 1728659) (lf 1728659)) (node (lf 136905775456441) (lf 7453376403172240179226) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619768329) (lf 102261292744715) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 1116992771199516716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489179290) (lf 9371954915616207143002) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1117015860944044039) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 9150422830154240180278) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181459523) (lf 6493992579054663139336) (lf 7181459523) (lf 7181459523)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 106113677861009) (lf 116558433779736) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 1144014369366573110) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 855758701897170952) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 900803498022609030) (lf 3441021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719399) (lf 9150566928849641881624) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 900825485301841984) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 855785094202769428) (lf 1712305) (lf 1712305))) (node (node (lf 1812111379) (lf 5100634123) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 139651399532616) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112082825364) (lf 119853479051340) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203773386943) (lf 8560081973902582349860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828750302635262088) (lf 981894679258415176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9371810785588483047582) (lf 954873077803057196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195727) (lf 1117019159478976612) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 7305793463174249873470) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 1035911484024389656) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1008906379203444790) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 83572212203544) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 12885426220) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 981890278997311552) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 136348770959404) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116998273120780440) (lf 123159932829786) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769429) (lf 136347495776332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 1071946878650351652) (lf 3547567) (lf 3547567))) (node (node (lf 10805747853) (lf 981901276328181844) (lf 10805747853) (lf 10805747853)) (node (lf 869299194036617376) (lf 116554944118828) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 8781695121958818873412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 7822257240352062128152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044949476249747652) (lf 9150449853951027707962) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 1143997877296545816) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 8486457146985404858440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783975) (lf 6494019610548032061466) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 100064618643510) (lf 10268893331) (lf 10268893331)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 1117009263874310228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1044936280029069354) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 119856096378970) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 126450683117612) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 7305586267904576503816) (lf 123710025113761) (lf 123710025113761)) (lf 3244351))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 900803495471939608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860392116362) (lf 954865382295502906) (lf 119860392116362) (lf 119860392116362)) (node (lf 17114718439) (lf 8560081960708442816524) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 139650460008506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51132995625029) (lf 109958277136456) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708339384) (lf 101165807894560) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 48930482233365) (lf 1116994970222805003) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372719) (lf 102259682132012) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869909) (lf 1144034160576069722) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 882809992917844030) (lf 3244315) (lf 3244315))) (node (node (lf 10625612834976808763408) (lf 136348502524004) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 954873085387358340) (lf 8486367065097252634678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139264549) (lf 7231871349203642138632) (lf 57731139264549) (lf 57731139264549)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 126454038577176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 40136939708425) (lf 8486457137089800208438) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 8560172030501967134728) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1008889886529028120) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 981890277923455040) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 882786896731209748) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 119852807585799) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 819276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 1144034160575987788) (lf 14161600663) (lf 14161600663)) (node (lf 140203706269886) (lf 855774095059959844) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 109958276907052) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 1144050653250650212) (lf 17114603743) (lf 17114603743)) (node (lf 3440941) (lf 936853182003937342) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 7084369463003828371480) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745161) (lf 100062672486454) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841))) (node (node (lf 647179) (lf 864774700667502616) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 14630469676) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1144019866924908608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 101165136805910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108257235077) (lf 837769595309211702) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 136354072559706) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 981901273710936148) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 882796792335859750) (lf 3227913) (lf 3227913))) (node (node (lf 10335977612) (lf 116554944118795) (lf 10335977612) (lf 10335977612)) (node (lf 5033730115) (lf 1144030862041055276) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 999907975236354118) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 9150422813661565763608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747592) (lf 8265042167208377647162) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13355992207350703931434) (lf 7305649320498383061004) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1433759) (lf 12214919222) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 12214681654) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 8265123239698251857992) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 100064887128118) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211759) (lf 139654620758136) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357895706) (lf 9371981933915436531796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 8781505956480817807402) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 1144040757645852716) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 6272586614173472079880) (lf 123709957996704) (lf 123709957996704)) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668988559498) (lf 83569595219992) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132458688581) (lf 1008908577824047162) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114718383) (lf 855760900920426508) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 1138788) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 12885721152) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076821) (lf 9150620998433449492552) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 891800693055733792) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929301) (lf 954868683179196480) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117023) (lf 1116994970222805036) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1144034160576118874) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 104465953390654) (lf 3211553) (lf 3211553))) (node (node (lf 10805829785) (lf 139646433263627) (lf 10805829785) (lf 10805829785)) (node (lf 56630151028807) (lf 8043681236124437119030) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134550210374361710628) (lf 7231889363602151653384) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 837753097467297816) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 8265123229802647207990) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 8560181037701221892104) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 83569998069784) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8043735284817523802176) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 936830092259754004) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 123151745122315) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 17046683724) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577519767) (lf 1117015860944044108) (lf 16577519767) (lf 16577519767)) (node (lf 3252619) (lf 8191237164420267802660) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 119856096297036) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 119852807847980) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 666609718919331852) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 8781541999571487998020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 8043600154838469885976) (lf 11074289796) (lf 11074289796)) (node (lf 110514274869385) (lf 9150620988537844842550) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 7231790286609372577804) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 981868290979348504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 868396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 1008916274136842312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 900819985864507399) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104749883086422042) (lf 15033253984) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426767385) (lf 9371927890719907987540) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 936839987864404006) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1117009264881107028) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 119853881704492) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 7231790284410349322248) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522871) (lf 999913472794493008) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 8265006119719660945432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 9371846811632964010042) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 8560027917512914272268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 12483387450) (lf 1187857) (lf 1187857)) (node (lf 20669939732) (lf 12482871354) (lf 20669939732) (lf 20669939732)) (node (lf 14295916739) (lf 9150566955237920948296) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484952) (lf 909828290133966874) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1253401) (lf 864793392096739386) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 981884780365135916) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 1008926170010091610) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 891806190613872682) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 123154631262304) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 7379535399074901999670) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 7231844327605877866504) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 9371981919621785370682) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958121) (lf 909804096448970764) (lf 1958121) (lf 1958121))) (node (node (lf 11879456905) (lf 15436177510) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 13422395464) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200349672429731860) (lf 981901273039798348) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089087) (lf 7305676355290286866468) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 1116998269764829248) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866543) (lf 954868679756480556) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034719) (lf 1117015860944076896) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 936857586492899398) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954585) (lf 136348770959466) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106405347334) (lf 9150485880549023481910) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65428391796839) (lf 7305703361494888349704) (lf 65428391796839) (lf 65428391796839)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 102264782405656) (lf 12953329809) (lf 12953329809)) (node (lf 15503777987) (lf 100062269636662) (lf 15503777987) (lf 15503777987)) (node (lf 65428391780391) (lf 101164197281800) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 9371900836136794882072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 828750302298767380) (lf 16040730801) (lf 16040730801))) (node (node (lf 7674638256168252833928) (lf 100064618266668) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 126457259802696) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295908548) (lf 1117009263874179148) (lf 14295908548) (lf 14295908548)) (node (lf 14093884496544365527102) (lf 7305703376888051138596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 720660063086346376) (lf 109960491532360) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9371810785588751548590) (lf 1116998268757737516) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12913288357932668928030) (lf 1117015860944126048) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 127555697705048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 981868287690637336) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9371927874227233570870) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 1044909887320686600) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79174300680324) (lf 10200743947) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 9372062965723380514840) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 7010483406417541988374) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5704458261) (lf 9329000492) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261814) (lf 14227947604) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830006422) (lf 139646433263692) (lf 135254830006422) (lf 135254830006422)) (node (lf 3350935) (lf 936838888352776228) (lf 3350935) (lf 3350935))) (node (node (lf 10805797013) (lf 7114162187) (lf 10805797013) (lf 10805797013)) (node (lf 106115624272048) (lf 139646433067052) (lf 106115624272048) (lf 106115624272048)) (node (lf 17114587343) (lf 5903588682303826657288) (lf 17114587343) (lf 17114587343)) (node (lf 3326257) (lf 999906875724726340) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 1351812) (lf 9371765728147973521432) (lf 1351812) (lf 1351812)) (node (lf 114912455598217) (lf 7379562422871689527354) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 8191020978444014092300) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695889) (lf 83571944275992) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 8043735289215570313288) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 6272613645666841002010) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856673923078) (lf 981884783653765174) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466155454618) (lf 16643981412) (lf 104466155454618) (lf 104466155454618)) (node (lf 51133398278219) (lf 9371954912317672259668) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162383) (lf 882806693443436586) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 123152416636972) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600452128) (lf 828744803935240200) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506491))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8265042148516679974936) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1116994970222952506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538449985582) (lf 8560054939110678544396) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214731785) (lf 13422911560) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 126456320278586) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 16712122600) (lf 7305649331493499338784) (lf 16712122600) (lf 16712122600))) (node (node (lf 48930482233367) (lf 102261695397899) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405495) (lf 1144014369366392876) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 1035947767908565082) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408153) (lf 882802289893998640) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293663) (lf 1144037459715145824) (lf 53330676293663) (lf 53330676293663)) (node (lf 116561655931074) (lf 7379562420672666271798) (lf 116561655931074) (lf 116561655931074)) (node (lf 7181459491) (lf 7231862342004387381256) (lf 7181459491) (lf 7181459491)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 123705863905425) (lf 119856968712216) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 8043735279319965663286) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 7305793433487435923464) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 9371927857734559154200) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 9150485886046581620800) (lf 5302214727) (lf 5302214727)) (node (lf 15638077617) (lf 7453340371076686266388) (lf 15638077617) (lf 15638077617))) (node (node (lf 5570207763) (lf 116557292929068) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 14227767372) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295793812) (lf 1035947767908483148) (lf 14295793812) (lf 14295793812)) (node (lf 140204243271902) (lf 936849888569327652) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 981894675969933356) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202833862875) (lf 1144040757645852772) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 882809986475393086) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 83569997611032) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 9150593966940080570422) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 819738704125280280) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 13422362668) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7305703369191469744150) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 139647037456428) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261784) (lf 14630551642) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332377) (lf 139646433312844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 792724799788285990) (lf 3383707) (lf 3383707))) (node (node (lf 87971266199692) (lf 1008922873824018516) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115221553312) (lf 1035944469373550636) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690051161) (lf 7231754255613330292744) (lf 53332690051161) (lf 53332690051161)) (node (lf 3473717) (lf 936857580050448454) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8043618169236979400728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936859236700815496) (lf 900822185156345914) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 58830516477995) (lf 7453178237092054122508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302663) (lf 1105964) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 954873079279550536) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 828755800259641370) (lf 2089207) (lf 2089207))) (node (node (lf 100615985504407) (lf 100064887078966) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1144030862041186388) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7231979454286396899370) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035947770123173978) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 139646433263660) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101313232) (lf 7674521149379438624776) (lf 15101313232) (lf 15101313232)) (lf 3277119))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 8265123232001670463546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 855785093665898508) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 15033171979) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 109964048269376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51132995624981) (lf 1117002666804543560) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712007864) (lf 7453340377673756033056) (lf 16712007864) (lf 16712007864))) (node (node (lf 48929945329673) (lf 1116994971498381370) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 954865381221548076) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 1035947768177016922) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 891817192172601406) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164884619280) (lf 136347495727115) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 116561454579844) (lf 864791191127326774) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139018789) (lf 7305658325498614562824) (lf 57731139018789) (lf 57731139018789)) (lf 3408201)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 10201415704) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 954863183674900534) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288167) (lf 8781532959386884407304) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150593950447406153752) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1008911876090331200) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 7674737328758622568468) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 119855827861548) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 15435874380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 123152013983820) (lf 16577716423) (lf 16577716423)) (node (lf 1148553160883421374) (lf 7305793448880598712356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12550660251) (lf 116557292929100) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028256) (lf 1117002666804314156) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 1117019159479009382) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 7674737355146901635140) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 3020201989) (lf 7379517368183718068248) (lf 3020201989) (lf 3020201989)) (node (lf 99135754527527676485877828) (lf 1116992771199893558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 83571944030232) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 15033172012) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396576851988690042896) (lf 9371981922920320254016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 855766398478565398) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 837769595577647158) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 139652607492186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769417) (lf 8486484175180238897236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7674737338654227218470) (lf 3260681) (lf 3260681))) (node (node (lf 10738630796) (lf 116555346771979) (lf 10738630796) (lf 10738630796)) (node (lf 5570601027) (lf 1008926169741606956) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 5903624711100845686792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 1044943972181147718) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427555) (lf 7379562404179991855128) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044949476249731208) (lf 900822186766958650) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176132714901618730) (lf 7453223273088327909388) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695903) (lf 12214255627) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 139650191573046) (lf 12550824083) (lf 12550824083)) (node (lf 12470404363979179180050) (lf 981894676641169480) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023607) (lf 7674611231267590848538) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 1116992772206690358) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 900819985864507436) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584816600607743361050) (lf 1117009263874359380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 7305793452179133595690) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 1144034161180262490) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181701) (lf 136347495776300) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101198496) (lf 7305604282303086018568) (lf 15101198496) (lf 15101198496)) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266259726474) (lf 1035911484024651800) (lf 102266259726474) (lf 102266259726474)) (node (lf 42336231399437) (lf 102261695742010) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7453367388276404027404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 15435874311) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 126456722931776) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 1117002666804592712) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 747687704002871332) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462613) (lf 981890277923356683) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 1144016568389681196) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 909834889216999492) (lf 3244321) (lf 3244321))) (node (node (lf 12953329823) (lf 1144040758250029158) (lf 12953329823) (lf 12953329823)) (node (lf 12027628456416746422278) (lf 8265042165009354391606) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603336999258325028) (lf 7305676339897124077576) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 864774695634173976) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 981884781036519478) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 3539327) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1143997876692353048) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 8781695095570539806740) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 123154631229484) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 1144037459110920268) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 8560172045895129923620) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 123154631229516) (lf 14698373275) (lf 14698373275)) (node (lf 106115691389105) (lf 123151745384492) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 101166076616740) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 909834882774548548) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (node (lf 1351842) (lf 8264961083723387158552) (lf 1351842) (lf 1351842)) (node (lf 128107132035271) (lf 9371981917422762115126) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 7305577262904345001996) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187979) (lf 1008889888475185176) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 16643981356) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573321) (lf 109957874286664) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800679) (lf 891795195497594902) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 954863185621057590) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276715) (lf 136354475212896) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900403601361141784) (lf 1008922871475208276) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195149) (lf 1071947978161979430) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 1117009263874179083) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1117012562409111596) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 7305577260705321746440) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 1044949469739286608) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 864774698452910104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 954865381221695546) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 828755799320117260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 169328146415636) (lf 116560715481146) (lf 169328146415636) (lf 169328146415636)) (node (lf 14295916691) (lf 9371927884122838220872) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 101165405241370) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768341) (lf 864793387331960843) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705567) (lf 1008906378532012076) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 8560199070791429079082) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 123154362876000) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 837769591349788726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 7305631303900850290696) (lf 6778806339) (lf 6778806339)) (lf 3195205))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 954846690597830680) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493458500) (lf 1116994970223198266) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1958097) (lf 5903633724897170210836) (lf 1958097) (lf 1958097))) (node (node (lf 14026940553) (lf 1138794) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 116561655005256) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544182333624451366932) (lf 1008922871206674508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 7453250307880231714852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954912905) (lf 1116998270033264704) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866527) (lf 981890277923356716) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701855) (lf 1144037459110953056) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 108863999901766) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 139646433312779) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 9371846809433940754486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 792708307113869320) (lf 61029942616135) (lf 61029942616135)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 109961363914776) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 100062672289846) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 1044936277747367944) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 981868288362102808) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8043681241621995257920) (lf 5436465223) (lf 5436465223)) (node (lf 1908945) (lf 7305631310497920057364) (lf 1908945) (lf 1908945))) (node (node (lf 1204243) (lf 100064886702124) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 13422641224) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295908500) (lf 1144030862041055308) (lf 14295908500) (lf 14295908500)) (node (lf 140204310388959) (lf 7453277329477995986980) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828750302635278484) (lf 954873081225707592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9371810785588751548574) (lf 1144019866924613676) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12913288357382577569822) (lf 1144037459111002208) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 130854232637528) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3293535) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1008889885857513496) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1008906378800791606) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394310) (lf 1071931485487562760) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 10201686040) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 12214255660) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 9371900858127027437632) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 136348502523948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120780440) (lf 136353669906516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 1117019159478976588) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3449251) (lf 8191291207615796346916) (lf 3449251) (lf 3449251))) (node (node (lf 10805797005) (lf 136348502523980) (lf 10805797005) (lf 10805797005)) (node (lf 106115624272032) (lf 981901273039798316) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114587295) (lf 6051162634893771505672) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 1044942872669519940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7084387477402337886232) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 864793389747929146) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 8559955859918876213260) (lf 16712016073) (lf 16712016073))) (node (node (lf 1302667) (lf 83572212711448) (lf 1302667) (lf 1302667)) (node (lf 450611) (lf 12214435894) (lf 450611) (lf 450611)) (node (lf 14027399313) (lf 8265096218100487585864) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 6272640667264605274138) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856606773254) (lf 1008906378532012043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 17046683748) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133398278171) (lf 1035944469373681748) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 909828291207708714) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 119853479051271) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1117015860944044076) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 7010438362724686807048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 900803495069286424) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 8043735281518988918842) (lf 113263322349706) (lf 113263322349706)) (node (lf 13503584176538181550126) (lf 828759097855049740) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 1138764) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 12483117114) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 136905708339384) (lf 7305658338692754096160) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 48929945346057) (lf 102263910383674) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 864793387331960876) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 119853881786458) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7674737344151785357360) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 1144037459110920203) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 864791189114060854) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 7305649318299359805448) (lf 15504007363) (lf 15504007363)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 123155503644696) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964805) (lf 8265096208204882935862) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 7674728314962298044424) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 106507) (lf 3506557) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1008889886126374936) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 9371846814931498893376) (lf 6375989323) (lf 6375989323)) (node (lf 130857454665904) (lf 855765298966937620) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1812127763) (lf 116553870049291) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 14630469708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 119853881704524) (lf 14967005383) (lf 14967005383)) (node (lf 140204243271870) (lf 101166076330020) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10404224882845061103626) (lf 109957874253831) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 1008916274136809516) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 136347495776356) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 7674737351848366751806) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1116976278525018136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 819738704393715736) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 622636) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 9150593972437638709312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 855785094336987158) (lf 1859763) (lf 1859763))) (node (node (lf 10268876933) (lf 139646432804875) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1144050653250650188) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 101166210547750) (lf 3178761) (lf 3178761))) (node (node (lf 10738679956) (lf 1008922874092453972) (lf 10738679956) (lf 10738679956)) (node (lf 1597507) (lf 116555346772012) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 7305541231908302716936) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506485) (lf 8191291226307494019142) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 8264979098121896673304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560226109437932765320) (lf 7822320309438543102010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355992209000575549514) (lf 7305631306099873546252) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1433735) (lf 360459) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 12214632502) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 7231889373497756303386) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671562903) (lf 1035927978913873974) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 16643981418) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961290) (lf 1035944469642133588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 7453340383171314171946) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1035947770391609434) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 126450951569452) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101313184) (lf 675614716802023432) (lf 15101313184) (lf 15101313184)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 9371846792941266337816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 981886980059775034) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 101164465717260) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1106020) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 1144024264971419720) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 855771896036704288) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233353) (lf 1144016568994218042) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117047) (lf 981886979388424236) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 9150621008329054142554) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 909831590682116158) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516225552) (lf 136348770959460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561655931012) (lf 900819986133090358) (lf 116561655931012) (lf 116561655931012)) (node (lf 1603338648727339076) (lf 747672310840082440) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 9150539923744552026166) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 7674737322161552801800) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9371954879332323426328) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 105559827775552) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 891794095985967124) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 119856096297004) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 868428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 1035951066443415628) (lf 14966907031) (lf 14966907031)) (node (lf 3187075) (lf 7674728330355460833316) (lf 3187075) (lf 3187075))) (node (node (lf 14698143899) (lf 116553870311435) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 1144024264971190316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 1144040757645885542) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506477) (lf 891820484265033796) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 6778363941) (lf 819738700165857304) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614661) (lf 1144014369366769718) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498697) (lf 828743704692031500) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 954846692946640920) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 819244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 954873077803089992) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 7674728322658879438870) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 864791193073483830) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 15033204832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287234073) (lf 981901274113589332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 891803991590617126) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 116557561544788) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 119853479051308) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 828743704423596040) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 1071965570348023878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 7822284261949826400280) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 900822187169611834) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 12214951990) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 105565599039546) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 8486484168583169130568) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 8191120065332397817882) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 1144014369970962486) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956079) (lf 100060658843692) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 1144030862041235540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 882798991359115306) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 123154362826848) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 139646433312812) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (lf 3440961))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102266058326154) (lf 1116976278525280280) (lf 102266058326154) (lf 102266058326154)) (node (lf 51132727140421) (lf 1144016568390025274) (lf 51132727140421) (lf 51132727140421)) (node (lf 140203773452463) (lf 882782498684698636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 1144024264971468872) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007709) (lf 828755800930730020) (lf 1007709) (lf 1007709))) (node (node (lf 88520954929289) (lf 1008911876090232843) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309471) (lf 900825483422728236) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 1035951066443448416) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 107764488273988) (lf 3277089) (lf 3277089))) (node (node (lf 15100813471) (lf 136348502524010) (lf 15100813471) (lf 15100813471)) (node (lf 98531217785703672605851654) (lf 900819987743703094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727093284) (lf 765686709349597192) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 900803493190008856) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8486484158687564480566) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941383) (lf 909801897425715208) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 83571943604235) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9371981900930087698456) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 954868680830386240) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 6272586621870053474326) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 9328951340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (node (lf 122059885166742) (lf 126450683117644) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 8781532974780047196196) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 9060515916) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 126450682921004) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 882795695173042212) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 8560199085085080240196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 11074289796) (lf 819738701776470040) (lf 11074289796) (lf 11074289796)) (node (lf 114912455614601) (lf 1116992771199942710) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598311496) (lf 7453151215494289850380) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1187975) (lf 83569594793995) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 17046683692) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 109958276939848) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 8560181045397803286550) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 954863185889493046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 828759099868315690) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1144030862041055239) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1144034160575987756) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 7674512142180183867400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 1071971067906162768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 9371810764144247308312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 981886979388571706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 7010528436916257636364) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 12885426187) (lf 2214731789) (lf 2214731789)) (node (lf 20669825044) (lf 119859250413626) (lf 20669825044) (lf 20669825044)) (node (lf 1794259) (lf 1008916274405441608) (lf 1794259) (lf 1794259)) (node (lf 206716307161176) (lf 7453340374375221149722) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13745439023113) (lf 102259682131979) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 100062269456428) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244874) (lf 1008926170412744794) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 101166881636400) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 123152416636939) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 837769592960401462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 720650713075810312) (lf 6778806307) (lf 6778806307)) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 8486457120597125791768) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458444) (lf 1144016568390074426) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958065) (lf 828744804740546580) (lf 1958065) (lf 1958065))) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 116554944118860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902529118) (lf 765702102512386084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349909) (lf 1144019867529101376) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551833775) (lf 1008911876090232876) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451359) (lf 1035951066711900256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 111063023157322) (lf 3260711) (lf 3260711))) (node (node (lf 10805780625) (lf 1144050653854679160) (lf 10805780625) (lf 10805780625)) (node (lf 13893181639) (lf 954863182198439990) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616103) (lf 855785093397463048) (lf 61029942616103) (lf 61029942616103)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p39068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4206840824c90cf222443386a4a27b0d44560513b80be00ec038513986620d7a89bd0e50f3d44d60b180e505161e02899c05f007a10ac039513187220af2897c5b70971423637e86668f03017c86288290f02092c00780052119431602f87370ec2431285bd0b704a144b602f8163028944ae37e83608f9b21743e65129a1761daa84dc0150176426c38c478b90521e2a3efc8710fbd449e08890ea8fd71f443f547478e8e02ea84ec0bb213a063a292c0bb0a4a12ca892c0bb097214962928744a1cf439c0f550ab843a42aa88dc1632235448e087813e84d70cc4135507980d641e2890c09304d5447e1a88392a23b225c3dfc8890f7d446e02f80e5037607ac09f90bb0ee9446640287d10e851d063c588290e81445e09081aea22b21dc3eb47218e422012889c29f04b5444636e910f8df221d44448886a21b0e940bf83a8a17f030406690bea21708041d34729899e14cc2b58728a0f30a7c83c502ba056170a884c6b70db920664448818a20f195c3145105a1761e2243bc87910ed440e3a680baa203130c2ea480b9112202a87fc2c905b543f631a8c74a1f708241d450f985920b6287bc1d7071943d631a8fdea1e70b2c1ad8336912722544499068810703e40bb8082a1e3127c06c50ef895616a2876c21d047543ae03481db05f6056286ec2c921b91e164408784a1d321c43be50e78eea43964388732a1b3018c86c50e380c20502870c16303d542ce03090b2a1bf03bc05d50dd85b2413c19b47bd912a1ef286dc2d92183419c36e47878f0e430415c50198096406286cc03900e11cf6441873ca0df41f415c4fe58d4a1be47f288648e0741bc38150d7a0de41a2396c72d1126414a86ac8830f0d42de85b877ca193018c86450b18176028c3a288810e751de6024804b03651c963f5872181761c943a747178ef21e0438b87210e5e1fa485850d38e9202ea38dc0bb0e8a1d2438b871b0e5e1f94858d0b100e943461d880bb07ee1d24867c8710fc943363c088290fd1432e3d182b8a193086c12650c7876e0ff2862c071000604fa861c04d20094306441879ca17f012c04150bd813a126406c50b9a17202ea85ad0b5017542ee438875ca1731d7485bc8710e9142d63a58613027d42ce05d87490e361d740a347a38e421e8a858c00707ed1d664408758a127018484950af80c200ec0728163215b01c483dc0bb20f61cba855c2ab00d60be412d476d90ba1db2844d0890ef142a60e0813ea14f22043bc50a580ce020a3b4c8830ed1428e44087e0a14302ec3a4871b0fca0fd284fc0bb213b1da484dc8830e8d42661d08388a12f1c5c84ac77103d9424e087909181761d2438d875d0281423e08881588ebf1d7c42e877ea11b04fc038908b8eb24226440872ea10f1dcc3a9c8830ea5091604d8244a01f027480750858e421e02841c897109b222442650818f0202ec390874c848b0a9c13a423d847a007412241a38132068a83fc21b0495068e08a81a2a0fb02ec3cd907b91021d1283cc21d04b502260338088a0ef3f4436d5075803e00c411d4ff9809e3fe2839c6bd20e31c04837c8930e5a221644286f89fa702640d143878d6e3f4a1c2c38701a60e12836c66b0e1d1eee36a831b02a20b3c189472b8e561eea827d04f0f7941ae11382290d651ca627d88110dbe1ca443e50698d6e414a822d0450f79419e43a87a991121ea2393c8770e4e1f5c1c9505985660e4a2e2c6f90b8a416444350658d920c743745063844200ca830c6bf0e05417e0f38394a0bb0e5417687d38fa61ece44a87b2a0b717044059059911220ba82bc4d720ab04c428350538dde1c0a3d5c7ab072a1c9c3eb50519126413e44a87a6a09b0b6c111c6f904461eaa434c8690d49203643c880ca0971b0c38750498b2e40d202bc057047d411e4048817912a205a822c89510e5410e32086e4a08303fc161503f8c8e1b9281ec2090ba940ee39387b705d940e61a2834705a609ca81bc8790f5540d616082bf01b140ce11682a904e540c61538270a05f0a94139502d8b8240ae43b8879106140a635f835505d5409e73b827f1ec940961a283490136087c1538272a047145c287811ea043019c07d8082a03f027425083c108d940763bc88810f351bae36386ea8f9322043e4501b80da1b44204501980ce03e40be8084a02f1f9c309c85d0ebd182e204860b0c261aca80ac0cb01a200ca809c5f720231be441e822390f2222a110c22104461aca807c4a308d9403636386e4a01712ac06c50098d4e1ab4290500781f2019c0c1808290432204410500580ce112404350038d861ba2800c06701f6021a7ffc067088e021a292c8810ff5147e29286a90a3d3ff6290851f0da23fea232c09d077611927fdc49b00da10dc1dc84089ff3019c07e8445010d3fde0e985cb1feb12742d44ff380ce126c21f84089fe3019c07e84450109119624c84649fdf1be41c9888711121f527f6c6bb0a721b7a7f5c511030d3fa62b686f308b6153c7f3c6f9102e3f9644a88849fc70aa413a4fe1844a09c27efc6dd0be23f7643a883b911220ea7edc6f30ada116c2aa4fd98c463f027ebc5690aa13f5625e84c501b13f4e36e87011fa321cc7e7c89511253f363548fcb863e1ba27e4c6ad0d5218b431382ad04b53f1e35d86de9f8b136c26e80329f871bd4165834f06693f0611282a504c5) (ReplayFast.packedGroup 6 0x47768ee83828eaf1d5c38e47418e8202828f6c023047547ae125826f05c247a61978382a3cf1e8c15e51e586663f928f1d0e500e9478639187a6a3bf013485251dd855e1c328edc3b107ed47661cf8322a3af1b3438651d583b604440ac51d38382043c87151d18fb21be28e7c2af239b12a406c51cb8c26438a8e4c70b055e0e2a3c3c2890f0d471e80885f4a38b205c2a751c38eb242a28e0c32f071e0e0a8dfc759028146f607b80a4a37742ec87151b9851208643c3c78704d946de37c87d9072946d61f483bd877e0ef4359519980e2422c854518787060e1415791858d9a164c386517980e2458e397915d8eb2438a8adc7b30f4d05f607c817d009642928abc887106617028a6c1010995452623e87f9110d44fe3bf8613028d44d60b190a8a25f1b5418c405380a6029218bd0bb028d0c3e18786ab062d433686683f6a1e7043c0a3474980d61d22846c497211943760e29092a103018c84050b780c642da381c6ef0e05182e036860aa1af02548ae50c78516455a38bc0650e2d42be0dd90aea12f018c84b426b812609aa830c489225d3f5e1469130912b02548a44891812a45e2447c4972299223614b91629117123c86348898dde435a1c3c6ef070d220e0369186910301b48c241418376050243cc1bb226921c6243915a90df1bd486e48698dea43ca431c6ef20c101d602f807480e3017c038407780be01da039c05f00e501e602f80788cab1bc432a46538de2194a328c6f10ca1193e378864e8aa71bcc2a9454f8de6153a0c7c091031d092e031824a84db024c1364191812206420c9c09103250fe603283f887ef01941fb40a1811e0282230c09508c10fd603283f487fb01941fe43fb80ca0fea127c063049d094e0318252849b018c126425180c609420a3c061028d050e0308142828b01840a2413f80c204fa22fc09508bd028e04780a284df024c1374463812a118a37fc6ef0dfd0cd637a83348aab1bcc2aa45518de61542430c6f31fad0cee37a833a86731bd419c43378dea0cda380c6ef0e011c16377870490bf05e48cc485d90f221a23dbc8790f6d20f643c883c90ab222443747f591121fd23c8c8890f211d564388754906b220489f47f1910221523edc8810fe11f663ed87d88f8f1f6c3e347b18fb61ec23ccc7db0f3120ce41a8832903f20d440f4811906a20423fcc8350ff121464318850908b218c42247f790c61fda3f7c8630fdd20fe431883e8e472254391484b912a212a3e8c7d110c121263e8884890571f4441548058fa22012414c82910bd211e414884689ab217426a482590ba20923bbc85d0eed1c6644187188fbb220c3ee46f991221be2443c88f0df121be44386f890db223437c486b91161be2352c86f0d49219643686a4900f21ac352472390ca1a9226ac80709a9005639180148e3f1c7c00a471d8e3a005238cc7190029439e072805f21cd46ce19881c305260d7a8bbc06322ed42a60878061215146260dc9188a36303c402490a4a22701ac889408380ce020a8d7c6c70dd140ce04d9032a05f026c8175031813640c27ecc06b1fb1096e035825a88cf0274233446b813a11aa131c06b04c5097e035825e84bb01ac12e426180d60982138c09b04e109ce04d827284eb026c13a4fe181363f8213bc09b04ed1026036840882b301a40ac408580ce0212045c0670115021e0338086a24f05d489350438d8a410a800c04d2001430e07e90c29f8301ac7e051ad855e43c28d5c069039e05e40ac50e7a1ce01c2847c1cf00d205cc847518981224622399c73310e21e7c15e479590c61e528d4c0510149436607390d8a34f03cc05251a580d2073c0bb8158a3470a340758391056d1d7603481cf02ee1d72891c1c300c60b9c89151a187720fa2052c0970149467e85d87caa27316a486fc4df0ac941fe86287cf90521f3a3bec29700c6070c89c877d20fd425e14b81c3066241fc1b1877d8efa21c43e55021809a40823b3c8810ecd1d16075809521be16fc84b8744a33b00bc1f6519b813207648c0519980d6073c17f8158a32f073c06c519580620fb28c9c14f0a451d2e2018522817702ec3a5885d104a16027f1c09b1fc53fc60278ff0a3231afc7f2518f80ce0134043454d8a9a15247f2518d8e9602ea86fc48521bd462e0269006a313042c0c751878882021a8c2c1032307126c06c51818206451e24e80d88ebb056400d80828eaf21743ab474980be02ec02f874910e21d748a3813ea2ff024c859517da1461cba8aac0bb22aa1d128bdc7690fc545e61db9148a16f42dc05d5177852241fa8bac10322e145ce3f187f391061fca8b8c09b053a0362234c09d08d145be02f80bb0e8a22043978075000a42023f2c0bb0e8a1d2444088710e5e1f94039800707e945b6184838ca2d703d48b4446d813a11b23f0c7e111021fec25c516980d60a7c06c5163838602448b1516781fe17528b2c2e70f01458e087916185ce42ca8afc6491fc91d3605d874d1052217c333515d81ce12348a15159890a017c1db9158a2b7017c8acc41907ed455e07384930c02450a8a7d14f0175455644087fb0969454e02f841907f54546340862ca29f1d2487280748e9f1d3c05d514d8dfa161a8a5c6fd06c5050602f8163028145263258462a28f0b8412d51458b6e44928a1c41f0e37017c38d51418e4a0fea89fc7450175)) (q (ReplayFast.packedGroup 6 0x6c24d7c56f0a56221c4358811257122e645c893f135e443c7f653ad840206c249ac32126ee082449a832126ee082404b809927524e8c0d98121058e0b6c3d89037275a1bcc9d786f8a763116c32753af8ada15a44ce53ad92c2271437a886b0ae2266a9d4c097004e006404c93a8a75714b49cfc4cf09f524d604b80270032026449a894905924e9c16d87b1273e4ea609b81b2a73f1bd44a2d3a3273e25129d3c09701324e9609081b2a747027404c9394a743116c77e539f8ad21be29cec5db04ce116c329539b89f64e6616d93978f62204a9cac4d90ac94e4e04b809903624e461008328a71f21443e1538d864246ba9c5c86d107e17ba9c4c8510ca14e1e01b9279891a49e29c2c6f510a94d9e37a9366a7071aec9c1503ba07622629c1c2ed0dbe1cac43f53818b26173a9bfc5790aa14df604e809921bd4dee35d82cb05b6456c1765379935614ac4e25377812e02640d8537590ba22629b9d2f109f14dc6152822504b94dbe21585ed16054db6899908b027d4dae14f9172a6d32c8458683d315f941ce377865920e54d9e13388850f7a0cd2115c22b045a1aca9b2c6b3045a0d229b1c0930512440a8b9c21d04b9118e24683b707fa45cc2315241877249029b0c0ff07460b0a9afc491076e181c1fe535d8c0e0fea9adc095091e20d29acc2970396434a6d2c0e101d636929abc16702894d562d98584a6a71af4380535181fe4d3e0e880d8a69b03fc0e980d8a6970a7410f8270a3bf03e48ef4893912621ca7eecfdd0db94cf6034933ca693176c2fa534788e211bc71d5345a21e3f1a9a1d26b07e94d0672181671c514cfe19186e8a67b01b428f533b820203cc7205339890e10648bed17d07f54cde32591b8a66b188c13153338382043c0c753319066221a8f9c04523e54cbe3258664a65b026c15380d8a65704240878e2aa653015405253278782119a848c06121214c9602d8240a6471da40c751bb838246ec3b5818ea643016c019531f843209f4890531d8bce1b4c359531b8512086413c826ca63312542fe83f6a62f035c062825d003a021a97cc4a125f142e60dd90b902894c560eb8341054e0e0a989c34120614c46328930f869a09941a1530d8d261bfa985d0370fad4c261b282cd06854c1e1ad8fc71fa2414a982c5d90be14c0e2e1883311354c060b48e0aa5ff0a9c1c552fd8b16119a97dc4d90a094be61e08408a5ef20f442743ef85ba1a842fa43e587ca007c1f752f5858e4bce3d882d8a5e3204444352ef83c6173a976c5790ad2170a975c4d90a0d4ba635085eea5cf202c41d85ef0d3e13e2972c4d90a154b8e1a88338a5c30ab433c52df8daa149a96ec6d506254b6e26b8508a5b30b1c1aa82eca5af21b44288652a5ab135c283478f90961e3a969c7c125a340dc87f52cf8daa054418952cd8aea1582965c34d06894b261e58504a58f1b540a88520a58b06742b052c38af2154a960c6b70dbd4afe1538388a57b21d436f52bb905e20c440592b990ee13ec95bc6950dbd4ad61e585eea56713642af52b1833a4abe26f8560a50b15ac94252ad8ce619c406c92a709921742955c67301b14aa688a8394a54f081c0fb80d8a54b21dc7e352a38f320a12950c34d07294a7e37c86910dbd4a7644282c90f7a0cea94dd10f0db54a663fb881ca52f0b2419d5295843e09ca949c09501264a1a948d10f0dbd4a3e3848344a51b206c945c8770dbd4a2624e84c901b14a1e2ed8652a50b133c2aa50f7854e0d0487b52838d9a1c52940c0630fd2433c84290d30016093293fc095092220d293ec09701e6036293dc33106c549e61db841f24ef0fdc8bed17d00e949d60e98101228d49ce030888b202e051a938c28d07220d7a937c03d01ce10ac03a526d807a104c1fb926ba2fa01ca934d2691ed210a47b15269882610747b251a5822a4692933c59b24cb137c2af52638bfa198a930c6cd0e1d1cf6050873d03d9497e07d8fff809e3ffa92ec17502b1496e0e382e7027d496626f85890abd432e8658760a37309e48dc5257839e0e84109461f8c32187c35952558b261732929c3c507861aca928c7eb07e94226844824ca49f0b9c891875f049549362018a7ea497126c204524989ae1412882d10504dd491e338870ca48b133c2a75243842e44ec844824aa48310e4204523f84460b7291ec06903b6036291dc6cd0b261c4291cc42f00e648de39c8805097148d60ee8158a3e303ec8f85233873a0e0a918c17b21d6006c85251f1809647c290cc38924320e2a8f5c2910436024c03190d3220643a43c591eaa45f42ec0a2522d8ad221aa915c17b2041465e0349196a45317642fa522781fe46b2912c0d70995488e29f8192a4430e74161521f83be0e0a90ec33105261d9c3c2921b001e09ba90dc3310386063a90cc2cd0691485e15081df2301402e0ef900aa35b0a84161477383b601a48d6473d8e7a1dca90ac3bd07d5484e2b986f8a423093400983f6a41f0b84128520d851617fc331500b855e402a905c75f04a148261648334a00b03f4802520785b21ea43ea8392a40b126c26552038e1619e2900c079237f46fc39751ff805a090a8fcc8350e9e1cbc3f591f8a3fb1cd43bb81eca3f710bc03c51f980ea001c1fa51f7849a47d63c187eb07f147ce27a8126a12b20d484a51f1830242928f7d0e3225206428aed15d0ea1) (q (ReplayFast.packedGroup 6 0x3cec0348ec3051621e412682e1130d51a641b88fea8cf3a5441b8fbd1d36515c03686871f593ec636894489d37515c20580d1017e01b474d8fb10866132c7d64fb188163ec27dec5350a5214dc4dd813111913ec6036943b1f613a6e20e841f28ae102c06880bf09963ef2317c7a905bd18ae31786a70c553a56a2b840b01a202fc0368e9b09963a5274dd45708161074a1d8e9aa8cb102ca1d54618eb204fa743c06d00d23a9c0af8e86a8bb1adc37f5457a8ba1094217945708165182a31c2e7052e42e2a30c06d28bf009400b83e91f2d5176258883728ba14d44d3545da8ae019c0368e18a8b7443c37047258e4a0ff2a1ec6cb287951661a89068a8af103420c841500ce5156708945388164fda849c1c1212551463669448a89f249c11b89eaa89b21d4a25c7a905b1511e11b85f6a7ef009400b83e89b6f033405f815b042636da936c013000a49da6dbc06900ce36da903c1e3117547862b487029f97009400b83ea91a70494280483791a620dc36394490dca23a44778fcb0c8e238a7e5c06d00ce009400b840b07ae0fac70884191f2d3e4e89d872f049220d279ec6c91f953cb616392069deb0fa47064ea3876249b241bc8d3106d39fe8f082d891a71b1c47588d3207e238a469c529289223a241bd1af106e0c7c0ad933d0d8e39fc81f88d29b8b4e9c16c48d38d8e1b940358067002e008c12088d31bde3cec77a868d0d0200ec9fb8f2d1e7a039c1478ea300e1234e36386e5208601b446988f70492261c3408fbf0d1a37147c98f689f7f01b40338e270c0e38627c9c0170046090403680e71b8a3c849fb913b1d4744dc15c4dc591c6009400b84130c0e3ea4a2483ea930f033403680691d863eb417386071f2647247df4837906e228a46ec0d1019a01b40348dc50b5120de73f91af0646033405f82130d8e019c4c38837288e377a41bc06b00d223ac46e94470b8e3aa4417883702be1ea43ec82db072a0b141a68318930f1b1c751903f130d3a8e36394489cff1b1c8d783211cfe3a8ca24c06d00d2263626b8522930f261c298852d1319261e4d68537130d3a8e45188eb0a5a23a273fd1af267a019c73f8e2100d2019c6e7832101a203340368021002e1b1c29186e509ae137c09b85a91b82228c0ae8ddf073e1a048254e7fa35e0c8403680690042005c73f8ec30d8e148c26b81371d363a160af88a29cff034405f84cb1baf191c8064dc589be148a6dbce7f1bae36dc034806702ba37126ebc0691cfe019c6eb4e7f9d0a058c0b48e7e9d0b3a140af8ea2a27f44fc129544791d6079c46e544586aa218c1c994438fb22272a20c19d035d50fe3d482daa87b01b4035866b0c5d50ee05f80d1099550e69cb90fea86f01ac0348379059a0c62774c06d00d2019c7588e0102c63ba2a1ad0812867004c1fe51ed802e47b2a18d0a5285f007412d542d8e6a1f9c20c942b87ea001c0395271837a49c2a14d08b0289509e14590808e2f1c5c126505d8382070c82e54258762103c1fa5423842e508614c824ca3c7478c3ff541f809203c4042541da02a1022a0dc4a90811506630b9172a2db0aac8b65203818a030c9015417877611b2a0ac6cf0e1d15662ac8fd2a8270da42ce8fd2a82341ac12d540f8a96064a8a5c1cb0536452a879c1c121e5503627083c90d65502e2ad901ea8130a44129540780b2114c1f45405838e051aa01c1c1021e05748f7540181e2021a136c26d0f1a1f4433153ff82263f4a4a4c4a50792119a182c593230a48ec96a938112921734847830509ae14742828ffb0c321aca9fec86d10a2193a9fdc18d066d4fe688083e8a7ef08dc47753f580d6097401480d89483290431a8a3ea7e721d441d85eea7e31b0c825867b0dc94fbe33593ed8d961c329f5c6b90db54fa626b93e78daa1aca9f2c04b01110fbe1eb83ef09fa1a7c35185f527c74e9c16d43ef901e204c41f87b107dd4f861eb93df8bb617ba9eec6950d2e4e6a9edc6cf06de1c429ecc3d30c7617ba9ebc1d126594f5632790830dfd4f4e35b86da89df1a7c27785f4a35306c48d481aea7a318dc2ec85ef08fa4f3e3fc8840a79b1b5428e52e9a06e20f497482daa79715a42bc854ea33b006c8ce53c986aa0e529e3c86b278b40dc16c5089a11201d245cc8b911b5259e3788966a7871b042f08fe4a77f0d34836c6cb20d94eb61a6870e926b15bc165835b26cd241e13f8e5c917322e44808935235d22ee99885c2917324d448388b91175252626b85930d9a1482432c865127f204427c48bba572006404d802913b6090c11b8ef704ce278245cc097013224fc45c93c327461bd404b80990366048445d85690df21ec487f48bba78a22ea45cc93f117215bc2b4937d135522e62d589490dea22e429586f52689252604b8099275924fe2d5893e920f241c9e389110d764ae448e93bf0a5615bc04b80990dbe21d44058948a78f241c04b8099278622ac04b8099257206cc48e8121278b3fb443a87a921fd4f0e09881b2a78304949de53bf813a026426684cf0aca245a9dec2db27771ec443f86dea77317c49d3c83f0f594e4e16382daa573025c04c92b892934e9427d49458da21d2a49fc6f512924e9c87f89af0f62251449f474d89221d3249ac935272523ee479863511f54ede11190f8a76b08dc47953b38bb617c29d7c09d013216342b152b98412) (ReplayFast.packedGroup 6 0x103c20a80670142514c70741eb84060612050c0df00ba00e438c81610242102c0348067030a4fdc20d840f024201ac0338ddb25b637ac45b852f1192190446186070d02385202ec0df00720484205806900ce07ac3a981850142121c1f9848d1c42230c70f8fb100ba22dc70883d1116902860f5806701be04840348753030a227c6ef8039081602844c38e25082236b2050c06701be048403481851bbe388405085d51179261e0dd806b00ce37bc084868d1bfa0a2c3aac0eb21211d4e01c871900ce3884206945483d7019c01c80df0816033405f815b02ba377ca298e11081a38843a981eb04251d4e104943a8ea306ec39fc10921c51cc60e490e28073514c01c405d804a005c23292eb07cd014e1978270807300e4029806d00ba1c66a3281eb8b964cf202ec05d085e10a47ca405d9f2e10947d6403980a6037c0f58039017e005c052403980da01a4753810900d63b9c0908e870072102c02e8025002e393c04780dd0ea21cfc05191ed1dca44ec10b87310e321d4c1e681271de2139c1f3475180da393c06e81211d0e00e4872807083d7014c03680690ea207ac3aa81bb1d7610bc75e475580a6037c0b4806d00d601a43aa8f351d763d9c08489ac8eab014c06f816901ca00e4205806d00d601a421280a103da1dd487287551b5e436475589871e6136be03680691ec63ab44c3cfcb0212139c09341eb80a6039406f803900da01a46de80a103d63ac40dd898683d7033c05f922103d502862d580a083d7102c06f80531b7a10942188dd51b9604240f5838f1b5d3756036806b0d123ce26e5c06d00d21a2475f41eb82d2039401c806d0376446c0f582e70eea3e2c3aa812709ce3f2a6dec75100a6037c036806b00d23dec79a8ebb021236bc1c7839d1b7a446a6d7c0cf017e0b0a4d6d1bf21b11d46a3380df024206d2029c06700da037c0298e00814316dca2b405380da019c70c840b00a6139c012801700da019c27a83e71c19014e033806d00d2372c0b08121135a02846d780531baa069c3a84053824226b4033806d00d2372c0b081090382438c3ad8753014236bc093804300a6379a3a8c18525aa22da029c0bf00a50286033806d00d2372c08480a11baa07048ae945e814300fc033806d00d2372c084806b1bda033c06680211fa6049c3a887550eb21cfc92d90e31c1202a40dd8341014237746fa827b26c237ea4d6c06d00d24bac28f85750b1220dc4d685351375517e01f81269b9b01b403586d10c59372603480671b9210346e64dd180d2019c6e4840d082237343438dd0a3fb0b840a250c985ce21e24c3c163130d3efe36885269f731b34465487b90f61b827dac58110561d8a7d9c2671f853ebe3d882de81bf037c7d3c57526793e6636e8f69a0ce0b6a77ac0e705163bce41a90910e5e000c0384e978836109c7064e1b88323e0a709c42f1ef50b961728f9708663e62172c42908563ed20bfc413083e10747d340df81be0b940bf4dbb843642024c3d1fd00e11fb69d385f685cb0b9420e841f0826102c9fb86871f4d0b9620e84130832102c9fb8fa082ff36ec74b80df00da01a417287ed085e3dec75d81670baa05fc45147ed80da102c7d6842528bd0b9606f840b00da384c1728fb50856517a39ec29121910b9606f806900da384c75e8e970e7a172c779816301ca261c1728f97007a01c4034806d1d7a172c77981bb02c603948fe42e58c6601a40368e131d7a3a5c06f873d0b963bcc0358f37095a0f2c21a87ed0f521a341728f689c27037c2198429081601b434393f71f311cf60368fb3086610bc7dc86871f5d037e205806d00ce037c39e8e191c2e10849fb8e0c8e7b019c205873d1c4210346d6d3f71c211cf6033840b082a103c9fb8e0e8e4b224c88440df9d2e36ec99e8987081601b40338025002e037c392841b084e3bd2392c0df081601b4033872527ee519c6d7840f1b591c9606f840b00da01ac0338025002e1c946f6840f07d237aa392c0df0816009400b83e90b9601b40338ddb0d1a1a0439e87251c1a181c70a472580da019c20787251bf5376e03680671b63386c2078e128e7b172c03680670d1a1a0439e8df91b4b103c6fd473d813e023c036806900ce01741458da50e4a38346e48ddb1c2a05940dd849521223c9400883fc8e4b019c04f8da500da01a4011840f0082372c6ee816503761cf413f80571bcd037e2e5806d00d601a4033805d1c32373c6f78ddf0376519c6d8808f01be514c70883b10822389434686811bfa3efc713828b092a1c92a33c017237950de874824ca7771b0c372539f82ca06ec0f850e7833a3ef616683449f771b3ca1b4f8f8ad64e7a79dd3bb21fd3a5e4c388ea9d2b1a5c16d4e918f524e4a6dec2e71f1d36ee033806d1b7636f42058e9708523a547484dbfa5aa0f9a6ddc40b1b76104c20e92d51f963a4a6ddc0671b7e103c6dd840b1d2b4b547e54dbf80ce37024c3c0670b56515c4c38e9528ca36fa792c7e7219e184c869800921c53a562d58987081650ec74a4e9b8d5a1a9c2914e95a8ae20dc0338fbd1c41261e74d86331d2a515c205802328ce1074a3486e110fa21fc41987d90b8e015c06880bf0996261a172c87905ca0b6a761c5d90bdd261e072806b00d23b0c79d8fbb1e4a058c0dd803b042e01c4873872f071e429c4c3839328d70a5c8b2498780d6)))) (q (q (ReplayFast.packedGroup 6 0x3adaa93c2372a4b0b1c16c552389ea4d22a90c3d9110e21aca2f87f9107a120413e8eb69f5f3ebc37c551f90da2144a8d551d846e0b7aa8dc5e10cb2193a97ad2f50df148fe37782c7247d546616683650689545e11b8eb6aa2b080c09b5513a74e0b72a88c52b28c94fae31a93eaa8cb4f74a32550f8d6e14aca29550d8cb253b2a85c6b7294d4f4625893d0aa13126423355078c6a1b72a82c7af0f62204437c869b09fd540e1ec88b4aa030de4a7fc6cf0e2152563209494a5e34bc428054fd859a4c72a7dc3c10942119aa7cc44b009e114a92ed25d0e2153de60683551a7553d60c68552a9e70d5444454f18de2176c80885f0a9df0b1ca2654ed8de2176c9fe54eb8da21aca88dd11b0a3d52be06180c5295d53a631c8b408c5f18bc36f54e7813a3f142828507077604b401954e5a9c6337c29d8a8ea9c714d429c8a66a9c31b3435954df834a173aa6ec34f28e9264e01c8992a9b70d54a3a54d9805a00bc13880d708d9535e06980d5295d535615381d70711534e07e8086a9a300bca67c01f026d533609082daa997049416d54c98d5a189aa63c1250e5153160a8851ea9871afc1aa8700a98307cc06c54bf879618cc9ef54bd879211b2a5dc6d10a3952e63688630a96f1b1c28e504fa09e4822a5ac351221252ce8229208a96320444205067a1fe419c8844555910a4b5c40b8554a95f09c4018846ca51b1adc295928d291552b62718032a9571ab4353851ca953414438054a78a564a42a32c6df10ea1ea44059464a94b1a8c27d54718dde51c2a51c6330c4d52866cc8d710dde526a8dfd1bf109d527e43a86e09d2b21544358875206e3a5436e549da5e213faa4dcfe72915526612d862aa92f0ddc18954958d8a189aa49c3c7005e1b1c293940d059a0562a48c5e125ad523e0ac85268c5f18bc43a548d82a20e2aa45c4cf279552263669246a90f138c35954858d86491a823c4cf250a411c27c548389c6055496f548189c6047a8aac0ef22a951fe2018ebca8fb14ac28051d1858e4f0a1cbd1d1072d4a5e94b904f21f1224e44986dea8f7178432c8654a8f31ec416d528ba5161f5aa3bcf691f8d51d69548fc6a8e740dc16d547190aa21d488450b980c242e2704c6011c114b5e37892d6a7a71bbc42a887527a551be35b8fdea8db21d436d54698d861c42a33c0ef20dd517e378945ea8cb13ec35182daa53b1bd494e545f8bb64b5aa2bc6ef28ab1adc94854538de24a42983c6bf260d51462528466916b18d445a542d81d250b29e8c3d327a150ee07782bca6b3018c9ac535589124d5299cc0e9267149ce0e49272a4f70a4c93d5263892a498a927c297249d495e07f9256a863042ca2f42e5853e50c20bfc17f05c94eae2b593aaa81f0714a0754218406173a9aec49526b94d461509350a377043c8dd52c38ad24b0a135c29304d5418607690609faf03ac7eb540189222252448c48d1121223e0e5888e91170194445502f844e40ba6e4c1d91b910c163668304a2db076c8b65335855a4cd28e4c35510c53f860ef91c8910703ec441455983b215624b3c6f512cd277e024940093b30a947f0478fa842023c049891b13b21e3c4ef5413a4da504c052542788d2119c26c83bb0a15508648d823713b1504e00e801f04e6035c23354098bc2194a9f9c6070e2d1e5e46787968aab1a7c2aa5331833a158a4dac5610d620d223cbc90b012a023c049892313d208dc14287970ff212041e583d9249226d2951c09101264a5a936c0c3018a09cc478c03108cd233e047809311e2214c467525d8d560d0a8f6c237050946fe43b86dca34708242e8515d833a3a124d2c21d04b5242e48589a090a74a4c11b92a310a5242e0478093121608dc4d2878f850a1e3c9495129859a0c4288dd3cd211d436682188f8a1370dbca0a5077853e09823f2c7e5000200349a1502f85ea097a7e5d2d507c93ec610e825e849f49b41274f8b8d5e18b27bdc16328d53d9e07387169ec71ac418a4f39a11601ca79ac04d21d93bc61d883f89dcf09e48d14717a4da1c5a772c4ab03be1c2c2d44ebf8436502275ec6cd09be167428e4ebb8b3a4aba75ccf811f12192c7a54eb787b24d22758c6d50a2e0c52756c3d907ae2bea2acc11d0ab13aae3af81449d4f085c14b824a9d0f2f041ec8ba89d0b13642b04e4f8d660ef470fc5e90065382635b90770dfd37ee307941a9bbb03f422480849bb716449534dd5844a40ba6e8c11d0aba3f4a6e5c1d706820a9c17d8115070643dc7e984df28261b3428e43df808e108c2f683de9b93128c2ad85a89b7b04548754daf82220bdc92e4dad8da2189a4d6c1db0715261e10e82628fbb0a7c12e43dda252064a020c42108f201040718487076250943f190cf0fba1ffc1ee852d0965230e048810f0382426a45ec04f088e021245ac6b90bb24fcc36e489f858e3f9202ec607284100e602e80390816227c45a8413083e01a49fb86871d7122d602e803908164fdc6e8489f881600e402e93f700d2372420984191d6d1d562b584cf09f11d4e37f8fd10dbd1c6610b942687e7048496a43e7a66217220f5c1bb0ea9037e17093148143405c1fe405d81be04840348067014207ac02e8e8501bd028620580d1017e132c06f805d00721064209841d0242102c7d080d1019a01b40348025002e147c1f392eb28a216a202ec03900ba) (ReplayFast.packedGroup 6 0x304460c8bff181a303c5ac82370af23c9c78d84791cb134a65d58bb3237e2eb2650cd331a7646fc69a457b9a5215ea393c7270db915ee958857b194146fe35b8635237e546a92ec2cd06953cb61aa8f2ca0b3532428e4fdda3120e52665cfdd27bd32869588577203e115c234846b01ae12642528031078e0f241dd8ccb1936329c64e85791f463284a7e8fe78da24c3a665cfe7199634e46ac8d430af215a47d18d5127a236b2665c6f11996497495286f1110a212c9e8905927a708dc55853d18de221b441f86330c864da49ef52a58ada15a467e525d99f634c469d85710d6e4a44a9785351989332e37891d124ba354c6808d3f0d6e15c4948952f0a6a332a92ec6f10d7218d436e8875109a2154a8d85691a89474667d8d311a7634d42b8950c9fcf1bc46998d4d1a9634f435b8569252254bc29a8cc89f47546c84195849adf4ac46b74f1f927e4f7a78bc3d727c224fe49f88409df308dc5554d81878e14726b7c3690e26497425286732ade11b22bbc5771a534ac4a4484689a2f15ac2b98d0a8cbb40449ef4577a56215dc2bdc469093217322bbd2b108d2035c235803104e6007c12183bb07920ebc2528499203e115caba8577292a197468b8d290dde55d46b783d91b022f145e793d10af62e4a6c0c2371e3e3c5478b8ef92026105c14a931924c620a43f44d6f8dde55d468c949b1a1d34a63778d67293635e268bd5750af6564232ed2b108d60f2423484a5203e15dca4a80d7006209cc1dd849908ae34a46b79575065e360432e947b0de255d4a4d8d169b03531c32ed5590cb935be3789575291a15ec7d184cf28f635dc67483d10a524dca694c6f108d60f2423484a5203e5254aba83bb0932035406b84571ade56542678d81063a15ecaaf9559181647446944d6faaea115c6b594931b0115ee323844a8aef4ac4aba846b077611a424c901f08ae15dcac686ef2a1652846c28bc51a3235e411b83d927a6404ca968ce28aef115c958901f08d21264252846b077600c406b82730aee1bc4aba80d5254a35bc984857b2a1e3f9cab3948b2a42346aa87cd112ab22ef22bdc5db0de255d435b950f099e15ecabb95211fca0b1c60155778bb61bc444f8b5caa1f55d4a878d092ab22ed26b7c03104e60f241e3901f1ade53f41c583430d564c3e12d8630a54b4c3caba957f251a55da2bbc45708d2035c235803104e61bc4aba832f2af64c2495295952b2e15dcabe55978de22f24a908d1cab2b1bc45df95211a254a969528d92a9274e34a49559387b20f5c65f55919b22361c6968d9727a233daac7c12509f5542e37795871ae2542c6af558bab0e562c6b9558dab0e35cc6c8958b9b32361c69686f3099e14acabc54a1a51a5282ac3c56b0ade357aabcc3d926e5558629483d709f1557e5e48b9717a64f445d2547b899e1bc42f086590d7a546ca3d884f112e2174abc8700a98f54346864fa39ab633547d18d64a91b342c68a8d1f0af21af4a3d88972b094a1624c8468a43315ac2b98d129b031bc4ab0888704ca207c942818d24320d1a6b7c4570de252346b794c72a3e3602a63c6f1293535be378951f1add523622b86f1203e027435b95812b0e531c436888710a2207ca8d92851522063481c948d0a3d51ee2f084cf0de220644268867250a557ca3d5589831a09941a455878de2547c6ae55858cb21af437f4fa38cb20f442588fa2aacb133c9b94fe78de23f9a987cd690ad6559295ec2c710af219c95e457b899e176c35b86f1291615e440d881d103e2174428889b058a4a1c98790688aef14ac26786f129da517c4358885052a21dc406881727d613ec2a79285024615dc2bd8667031e1da442b52a59afa4a9461b558389de3f92ac0c52b28ad55feaba957f177a5594aac8d10aaff515ca97852f0a56334aabdc46901ae11ac018827301aa55d4378809d08ae55ec4428817250a063490c9038aafb364c5ec95591a5d55ee6898d6b2ab22efaabcc34d058a0d0aabbd4572a5e14bc66f55758ad615cc2b78d08aae715ac2b78d62aae30494a32556f806209caaafc2652abd55b600f90a4aad706341a355698a56309aab3cbbd29162f1aab2c6f11af6526c6b455638c6653c611b94f0aac3517ca488d8caabf06341628348aa6b2eb4a9a8b5885cb03ec172555d84ca4a1a98fd3990a011d0642387e88cbb0f642b986f129da21b4a2f865d107e1fdc75b848108fa08e498f80e30e810c76166930906ca1b2418e8dd50621556e00e9112aab315cc3789520aaaf17a4889419f833e0df42b086a90e21555660b8b591822304c31a85db046e1ae47ef55538bb243d635c90f48d830b1c3608722a0b31be43ec87b105b21a8416292d70c9e099432b83430d1e0d3482c55518cae54aaaa7d3a705bd55360f383e6aa97137c9e65549985a549c5e355478bb61bc416386bf2a4a1eb43d3883f0e4613ac9a45545846e53bea778fc6a89b08dc163944d0dbd550e36f887510761ea49a484f705bd48fe6cc923f187d550626f92c6aa7f0b7c16d86a30d2e13fc2f686dca7a714bc31d93d2aa7b0d341a152a590d614ac952553b8da2100c28e55398c764f82a9bc6c30e194ff632b93fcaa6b1b0431a9110aa6737142fa53cf89024f3c2fa55318cae193aa83c6b92a0d54be377885510ea4424a96c633089554ae159868ea3230b1c8c855299b8a)) (q (ReplayFast.packedGroup 6 0x674af3563da34e4eae02a81b2a73304949cc93aaac77331453c9639896255322a9c45b1fb6154c34f85750c9e195ca9b54f79a6a326ca7b9072ab6b13ecada88baac6f4bfc06081d123514bfe1a492ff068958d613e8480abcf1ac4272952f003a579aa80c2cd06f25754ad89501209640cc28894e0ac6713342b256319a8215cc68c562f824a0b7aaebc3692bad158e42a882f033a0f9c2e081e30aea06c44da94130ac558b61c590389b331bbc3788d98ac57128c23356298cae1c32b13c125275558962018452ac470b1c8264a77ab6606347ed8a772c430544aea5617ab6e4d14b0b561f8a6655c2b0ec57508065312b0dc4031b59582e2ba8710a9eb4d14a2b8c2e8bcb195c2ba945c82171bcc43590372a4a010c1638887103e227c2f2810a8bc715d4a7a410b8de63fa442e8fdb038a178c085818eaaeb55d4b055619899e116c29483d1096213e423e87f7101d50c637893448aab1be43d8904d05b208c413e855502161d5ca185617a8ae30920c7c18f0eda1c72816d02d0dbd58566aa8d052b9635628d3c1af234e06cab09c151225d56f69e58d592b6656f4ad85611899e3f6ab06d5d52c1a56c2b07c6f30de2357ab06c6cf06f20b34a80941520661444359560bac1615c42b48cfaac1733f42b68d30996f32dc2b88cc6ab6f1bc4adb5609a53e1ec416c869d0d2e4a429bfc4cf26fd581e2ce92b0abff57fc54a56058a5614bc2998a64ac071bcc3788d36ac031aec35c8c12abff14b42988ce4abfb351429a8cd0abf7351429c8a84985b30b42948bfaabf30b1c35d82ea9ffb423c7fe55f78ade15ac6b055f3abe63272af3c1372bcd57d66b084cf1a8557ce29a8c84abe3303c2978bf4952b2a545368529150556ee06395baa8fb15bca3e50478ad6411aaf4d5e92bc557be04c80292a5d30f635b86bb0d7230f2af6c4692bd7128c2529536abd3033c13955e781e60d140e881aeabcb026404d8346a6ef02f4063821326ed578eaef80332bc30664a9755df85a60b5401955dd8ae24132aebc347068a026c35595d681e706bc0d980f30425576e37986f11ae14a7e43f929eabb315c42b48c00abaf0da481c834705521c3aaeac2cd06f21b3caa78318a10f0d0c81986b2824f049c84381ecaba70da438855d1910a205c7ed55cf8776119aae6c6b72779572e22d93caab93415c53755c78242522aaa6c5372a994c462f0865926224d4aae2c5390a6a415c535556b84ca55aaae1c205075157069848dd50daa44a2a66c4cd0d465332adfc18d068956f60c682650aa956ee06981df20714f2e2b486f1110a205c43688510af24b0c9e5818d0d3e1a543298703298f0994a6354cda99a142aadccc1b0ada300a3c9c7930fae0e4c1cd834d03c60d0c0da8265013e0a0aadbc6ef0de635ca9d2c86b10da40dc3ca82dd050a027c9d255b58242078c0d755b3859a0de41a255b1859a0de41a155af8a5256b63799564ab5715bc2b48d36979f22d45e755a98d96393aad3c03305a6393a235c3bb08d552de26b94b6ab4b1adc35d8c40a917522c348869d2779568e884944b9fbe21d4350944aab431a5c6e2559f8ae215a4687559d826214326cacd8f17aa33d46ca8c3f046e18dca9293a72609525611b9494ab3708dc55a5599846e5212acbcbbd2a4e308aacad5950ada15a468d55959ac215c4688559186520e9aac6c579239155fe11b92f4aafb1b4cabdc5e90d6555be6b485691af5557e11b8abcaa9f37541a1530faa5e1aac318930f1baa0aac1a3552f86920d14a96c2a704e554369a28c369ac7358c2b485711a25526661385691839358e68e856d1ac50f26a4c950d0791543e2b485711925543623583bb078e1412a7ed4fd2a1715a42b88d0aa9fb34542b68d5aa9b718ec57654c9846e2acaa1fc121287d531e1a68346a94340ac36f549b859a4fa2a4cd15d0791525643593d1a06e20f416e93d10be9524e26c850525d60eeca46c05907d1522e948947390d61a5ca39417183ce05c2a44c3cb02425216aa79348a8f71b4472753d18796048428552cba7720b7a952c355058e3f1ca6d938310ea21cc43f81bb0f5221343d987d92a4a193c81483930cb603ac38c51d186aa3f1ca6d88730b62353e7e788628af71b4c7274577a0d2063496543c98aee15ec6818baf256234dc2b6846b07920f1c3798d49046e353c6aa8e5925ea30526a7c57b0aee340c958846b08d234dc2b683bb09321bcc80f8d4e9e4f0d547f74d4f90d621dca838d4f27de355c884952f0c7633326c0c66f04b515ee2bd85772562360480f846908d612941e4949501ae00c424c8273290a1bc422b8b2923a234042f086bd2a363e8c8df884f069a0d0c16291a31e4d474659186f12a3d340669a856d1a013c9e42e85411e4d3f9e3788fe72a3e351ca788baca37f1964a8d908326a53f9e6a694f117653606958846901ae15eca4280d508d60f1c1e48e590716407c018827306861aac6c04f27a3a234ca78dcd3b0ada341a72cc2cd0d921aca6b7d0372a4934a66068569181d32865d38569175115ee2bd8d6f0aee4ac480f845708d211ac06b84a50062007c1e483bb04e64c246508d391ab2352c682856d176253b4a7886590c6652646a84ca18932468c24c9309018a02941218e59058e129498480d708ae3f9c3788ca11a522c342b6886b206e0b6411b8b209cb3) (q (ReplayFast.packedGroup 6 0x416c58354a5962e15e42b48855112e5614a529043173d52962b486c71d6e53c2696c01516a2005426985691b4256dc436883f1a5a52946eb9493172e58645d954a589a600542b48da12b6e21b441f8d2d08b655646eb949319a208dc1e993489a5b34b45d282371bae4d24a498cc307ae341aa39c2c506893ade31986e489a736845988da1002a56dc2699473161e15c43638dd729263adc82191af0dca0c7c31995e729ed524e36392490dca0f2ca494eb78ae256dcb1d83d90cba32ae319900c89a7543c6498cab16fa08dc6eb886d190e20fc3fb8eb709a5524e319865ca8e756dc6b18d73177e08dca7886f90c661ec4a928c2527e31b2437253e188b65482430c5790ad20d0c1a4834d031a1c0c34a8860a2ab08dc9dc435790aa1f540f3905f117617141cd835706b214dc8aa53898af221549c4889726194ee6924948925a94e56435904d101a52929c4c5790ad221544428897102e212c382937f0ca20d34ab5536590764c2e1e585f4a54308dc9d251cd8ade34a28ddc56f194145268e4909da0a25492079c1af01e6034c0e890389fbb176c3284ec1a8e61c0a6d0c015033a1b1c9be92b109be167c2cd85651b3e53ec23382cd05aa007c1dd962d234e49240618137014a06c40b985229b3f4d94a97465d8de21972641c237288e0a143cc884297db15bc2b48d3297cf20ec11b8855276656aa5d5d05715612e4e5438d670de25532510d525274e4eca4e3c6f30de22eea4d8c2371b8a4eca4c8c6f30de2359a4c7c0f90369155643685db2711154e82f84afa6160b6a23fc06d2399005600a836927e10f56b288d0a879b2ffcabf8b98821708dc9e3401582162d0c08580151bae0f34b03950a879b54043788b03095e2c4c258954d079a0f5423f853d833a14f223fd057150d0f56b038d32879b1bc4258954d110e1fe4442845b0aa611f423f809107960f541e692490de22eac4d88c11058e1552257c6f1192e327cac488870ff212bcb038ca8895f116c118847c8217042c25796072b3d12be0858571002a375ca8085db095e067429e950117fe2e64163823727760b6431993b8895f15a42b895752bb22e6c16382f1846e0b643d6883f269208c61e59248821700546eb9501021608c417884af0d321a746cf84b107a620540ce853d07ca368434393ba902b2eec11b953289a34e9c2fa44afaa02221c43587f9206e20f425784b107a611f422b8815177613445d742f18de60bc44359037107a12bc25883d32a9a158c40a893ba0ae2eba40ad65f288d158e5169527148512be5d09527180d0bc65c1957f17d908c6b3186f32c0e3362085c0151bae540408582f1046212bc1e986f110d620f4b3342318de2221c43587f9206e20f411884d389620f4c23e934908ae08dc5bd8b7d09a306749ca42f19bae005408586f12a0221ac81b883d09a60bc426893bb2ac62e2a178c19d05e214f626c94930ac9134e5f9952717190bc6a678cc482171bc4a80810b05e212bc25883d308b64522257c6f110d640dc41e84af144213445ff952717311346ace94bf277512be42a87d50a6e079c45d8575254251a2178c10b0a7e57b437895010dae0cbc442885510d61ecc42587d5206e4a4cb30845b2aba154ca2f94ed058a0b540c682650cae0a541a39537069a0df42ba8fe90d2a134c268815b23760bc4257853d102a1da47ee904c895f215441785c1117603b425781e521390bc603182f112751346a7686572a6e15d4a2f82950de22214425929310aa1f540ac84d1277618cca78904d072a05ac50f44d190aa20bc2e088bb01da12bc0f390931d81042ea80810b0de2221c43587f9206e08c425883d3046b116c23e423196f2549c5f3410b8bb61bc46428c8316ee2f9411b82c710d6557435893d0802b375c273856f07ca2e4c00a8d2119d612c41e885292b5a59946b340159726158ca8086fb065e1bc40858b032c0e15bc4359037110e1fe442a882f0a52272460e8bb7138e342c163952509620f4416d823504620f9c2e0937308fa048c0f2848f0b0e13444158014821715bc267810b2c322c4a085c6f1197a26444c78bf708b60b1c7f48885209a15d4425810b2a6e1a4ca9845638ade322c65895892cba14a4378856319512e4e27383e50ade5404ad793e12b262e4c2948d9f096259945984d9fac0e343a5c9d5011726598c11b823d1b3d4f86a80856f2cd21bc4435883d2cbe4f82b34c6f110d640dc41e966107b2599eb2f93deaccb4eec2b186871b41597e31993baab5f15bc379965f2b2656bcb31cbf92afe2e4ab2fc56f2cbe133c379856f110e21ac3fc90372cc20f6422d8fe92b5a16cc23e56619712549c5f7565f8a520f5cad6565194e65944602565d8ade325c64596191961596e0929622ab13325c2588c8aaabb116c379888528be56242a9504788b60f643aa9047101e0634428955d06913c5e2948f16abcf1bc41ec865ca99f0674af3963f258a1594a9785a10b460b5423394cf01e5596611b9656944329cc5109527146d154e40b884b0aa5595e37890111d6d59562908523094e16a2b1fc01d005a58fa028c1af0362014409b5653855a5042b28c2c72731593e3788886ac9b1b7c7e88700ac9714dc667564981aa132ab23c6570aea54dab22c4e129c1590e27086b2ac83205c2a8563f826e469a82dc3d1096214a482d8754abcf) (ReplayFast.packedGroup 6 0x67411185638ae23412111cbb1046e355442a888529e24bd444b884b0c66305c16683492a5e4c441328dd5045a35447ee86d3220d05c60b88b37044605c4590852b0ade581c4c8856328ca049454d89d32c4230ca4e9c52b0ade4d122b1c9910a5615bc42a888510ea212c2b183790d9e56ccaea95b11a5a063417f826525221b8434986950d7218cc328874b0cae359494185170c55158e2b7852b268a2b3a111c171002a2d120b8c9d30446581c0b8960f0ac62f145da85db0ad6133c443885510d6204443a90372a7e0494513962116ba1aec44f456382e2274c11196072c1e158c87a9587046e55fcb048c2b0a66588454950f59ac215ac11b8e7f0d7241b46ae4d6190d640dc41e8cac8ac7274cb0381712c1e0de42b195872afe30aa2b1c3792c0e05c42b14cad846e5474a91960893a705c46a085db1752088cb03823713a641b487a8d3e93a72ea41bc85628447581c0b8960f0d9a00546a18d612bea57dc11180151b0a176c43590372a9256ccad8818d04ca1d2eb278885103e212c2a892e90ca1088e0b880151a86581cafb960f06f2088caa44171ac0e1d2c0b889d3195944a648a8da0995b271c295856f28ca04946508a252c422a2a650c52b0ade582442a95ad0bda527a545c9c7268a2d6a53bc4cf20e5288607784b493a71d2c0b8852b0ade1d924e8c6af1b591d9611b960882e3005455e8ca1002a581caed874b0ade05c4267886b110e40dc406881f0eca35bcb138a7714411d96b1395271542588461f4171802a581caed856f13a232b453c88552c4257543b28a8b02720494296817093a3581c4e989d10d9a4554aeb4eb7832a44e2650c015157a0de400a96072bb61d2c2b78a7910d640dc6508e87aa4e30fa650c3792c0e576c2b7886b206e2f9e6b78a2094f3088cacb4a21aa4e302243dc83f10f51d2eb0380152252580c3a58a211942215443a950720da2eb2510d603273215a4ad5823714423034b108a790a723adc5f3949e944315a47438a20a733580c9cc96212b620994442884b282a195c7ee8a81046e14e4b045399aafe305483695548e97580c1a683790e9630545d795ab2afd1d2e36685db260632845ac82c70d762154a9a93451fca1ed429a84cd05da2e2c09c874aa60755d4abf8ac8a5d315d432b8714a57b03bc147906ea253581cb018015176235548948d38a38b575c1b49155aba6065438791398b4a3682894c2370ad221ac81b9525182e56f422d8d04a10718d459c50738d764af2809c569278d3ade2b48e878c6a41b469a4e7faa8613c427994848dcf4d2427a82de8d8b1b1432086e69b4319cc81a95c301b13426a58934899fb471441c44d3858e0f561f9904c802b0f5400a8b3687ab00542698bc5046e0f5418e8c2b058e346467e960f1abe15b49e34cfd863a0674aeb86c72562137c9c6859b0b3e368489c43d5802a134c5e2823707aa583c6af8d190ada21b4435883f206e54946158cfd1a824924a4d83cb0bae17d267ec2372c1e357c2b6886b206e549461586c907b23adc80944d389a6005467e9155176a2e742b6949299fb1b1caba8cfd173a3a1c75b865c99fb1bc4aba886d107e33f46848d6f046e4d241eb8dd719753426a8b8d0899fb33f411b8dd726920f4c66345638de255d4436886b107e40dc2b195172a4e300a6b7c6f127c13526201862a9a5b0b34aa79128992f0b1c73f4b93aae63512546c02d2bc128ee588856d1655158e5d49527181d134e0ce86c72c0e4ac426f8d9f0b36167c89c82cd05aa0f549c68b9287ab4ac426f819d0d8e367c16a82cd0b36581c2cf913926fa58b40618b932562166c26f819d0d8e05cea7d84670a46007c8d380a502e606c21e6c21300a10056269831d271a0f3400a8c3315360b1c8398a3b1ace4e646a44015879a134c9c6831d002a1bc48418a3b17da0f542b14a3ba71a0c7451bcdd7192d0f563788a372b960f5467f4a37983a2a1cb2d8d328ac721ac4068d6b186e2a741639627209a0fcc6a643cd89a60c7400a90832b6e2a341e6959f271a1b1c18e886b206e20346b78563146e492437292d5079618cc09092e88ac7589c2b14a37982a549c5d743cd879a15a4aba94c927710f362ed938d292622144358817101a28ec2bc95cb079a133cb13937f031a4c0c51b4a3ba06e34b451d823716b628949e2c2c7299528ee81b93c505be0b1c0928a3a9a5b2e9c6968c0ca607215444b86bf10c63f941a69472951b005484195b709a60c745468d7317ae31042b4957e951b2a346b19492951b4e34690886b206e20345469303058e4f14986c237157d4c0e522962718312a365df8a8d1a7608dcb17508389a641ce9c686c7063a067495884df0b3e15946d0cd9f05aa2e4e0ac8b929adf3084a938bba9a5b08dc6b74d218ade15a469d4d1f831a06ba64bc6c709ae4924283805907d204b41dc94b7246a148a5c9c6c729f6148a382d30320a51ba67ee90830e09134e00a8da12b6e134ca858c970dd22e4c68f95cb1685347e2bc8d2110aa225cac290431a3d34969868650972734946c88dd719de5864b1c8d4d20ae2a72374c6c72a1635ac6b38d0b1bae33542588b9320861ba46b2831f20e60d5460e4c97996232cc64b95cb1951134e00a8da12b6e134c2b4886d107e34b4a5295cb157615e436394bf164a492437283cb0c66511aa5fcdd70ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc83485c3069a078cac8485d8d6e224a40acaa50dd2217482b84d7102a14e496a8505144a2a2409083cb2b3120563748b3110ba205426b86e9154a176c5ad836526121b54a6490871baa21ec319863b1ac6352457f487b90f617c25adc8150dd2217426b8a792b6e415c5528a8d1ada1adc6948b5b144a3fb443a8873109a3f3c9888bb90da2367c0ca81592ca935b6adb8bbf184a1aec6944d638c6a2cba694c5db192e5764b0b4815954a205436a885d20ae135c6cf819d138656dc69486b71ac635d45124d6389ae08dc6b1853925aa1414a448a889ac71adc9f485d7046e135c31786df024221d49b2850a9a53217426b88150daa367c0ce89c32b6e2efc6b18c4293873eec9f484d70daa57bcad892d5045a04d428283bd2bc5217655281e50dd221742958b1c90bb515c2b78b1c902b2a944e186fb137e16b482b881516fa2d6c51283550a72079ca3a481589ae1adc3778237102a568c31a885d192e576242ec5d70bb61acc3688d6c8b5b16b45d3856f2b0116b637782371b8a15bc42e8d29193616b48a44dc58eca55fc2958c0c992f08dc64b84cd1a35349e29c91d0937f06744df92b093872a940f290571386349c4e38d8f96b6289435d8d758a724a446a7c5711735349e4e184d7102a349c6b98c250bb6346a693c5711386135ca7085d71802346e11b82c705b21eb441f92c90be9205662185050d321a7437883cb102932b66e29348954b00541118aa50de615a426b8abd188708dc5b2886a97cf15d4b144bd1858e0fcc16d4b65907a40dc16f82d902421a84985850a96670f2c2864aa5802a1ba45994a838bb6135c16393d12b2a21aa53cc3690d9a421c93049d389ae4b24a4249c3a2ba06742ce89bf8b3e4bfa4decdd5063126e63218d4890bb15a48e691d119350796111817103ca21742b786e92b6e26e41b289bd1ae621ac40696272b820c6c55149bd8a562cd48238b1a937315bc44dd5b7113526d65df84cf20e62d9244dcad52afe2afa42ec171165107961118171002a0794adb8d211652562c37c886d0f6220fc6508cad177d206e0ad832a8feb0e2c15782b5855618aa0f2c22302e207942b7852b056a1e663b28bd6856b088c0b881e50a5615bc0ce834904ca1bc4435945f101a115c2b29331099a15d4ada41e5833a0d241328345069a329c4e18bb3137e355c0f281e98ae2341a0f2c6f129e2517c44291b71fde18d442581e903ca0ad43a68fdc844705c400a8d990446364c6bd8d4b1b1e15bc3cc86b1058a1abc16982cd186a1afc42a88970dfe35a426793cb22be4e2237fcc350d7e363c0ce92c50aca15d4ac286ff1b16195ca7d930e8f3300541118d7b02e2364c6c7873b8dd218c66b495cb1a450f3e32b930e879b551c97a4223879a005411183cf0ae6346a1e7c015079a2f1c11b8d850446595c68d43cd802a088c0b88d990ade0f341e78bd917aa176c39d86b10d561abc1668b630c622ef426787431036559c22d8ba28c6300545ea892b17b2067496285650aea56ec2cd84571f462f443cc9039068e0aa46ea94fb0c611e664958927069a0d9c43180d9112e08143fa8ba303620f6404f84808e7700545ea8bd90ade36643748bbd099e15e439d818d26fe206c40e881f101a214444d9627262228bc5e8874316c60d9418d86d31a591d0e16386bf10b91ceea8c834516c60d3416386bf26ea218a374c19d2a5e067401892b109be117e2cd84670ac90f3e1118171079e0054162856f1b32042a1e7c3cd044615bc00a81711b3213fc4da83cf1ae215e442a8885112e205c9bf818d2a320d1461f834d10c50f3e00a89b51b320cbc22f930904ca1ba41e7445f8bb600544da856f1b320cbc11b86f9110a21b437487b1102e20fc1e7826510c2308c16386bf2b060b721e7c2370ade21b441f934907b60f3c1eb88851096205c37c87b10f32176ca2f865123da0a0432d80e101461cec3a187670fb6201422f84b50af24dfc2e2918905bd26d62b78d991aea08dc37c886b0f321ec44069627154a0804a928c4326120d9418d826507560acc14044ff833a0d24a97963f040206c4a0990de879b00540b883cd09fe2f645ea8bbd0ac7572c5d144ff879a00540b882230ade366437c87b109fe0b34743856f0df21ec42b144ff802a2d3c00a81711b32088c2b788851096205c37c87b110aa225c1e684ff26221ba42b18d111a4e4e249bf886129e21b4c32b818d1baa18cc314822d2a5d2026201844a8dd315bcb2c456397ce29e227fc56f1aea35bc69743cd802a088c2b7819d02e60d2427f826517aa517c22b90de82e706740b886b10d560b3416a92c50aca4df42cd859f2c5a030c0b983cc89ff00545a7819d069254bc116801d1baa09941a282a7069a57bc00a81711b32088c2b7886b101a158c95891a70aea56ec09086e92c5a195c32c880907b21c0c34a84fe9013349ca7886d50c6618a22b1c2372cae34ba1abc5791a9e2022111c01502e2350c5d8822306ae305ca8c819d2c2a34e21abc2371ab236641638357202634e21abc2c7046e06741ab834704ca158c9504357869a158c0ce86bf058e4e9438182650aea26d2111c0151aaa26f44dc8bb11a8605c46ac8d99194a08dc4e98d390ad24f2c2bc95cb2c9e4bd4111845d103e305c1ab82cd0daa2a0c43081511baa0d0418c49d3802a05c46cc8d591a86) (ReplayFast.packedGroup 6 0x115c1ed823729de303caac8c0287b72d745e486bb16f5048e37894f480a3079416a82d30d620054028812307b6141c2828131026a13ecae2853907c2231446395de89f727ec4fb8aa1006614dc1f08cf487b7048c02881e5059a0f6c27d85dd0ad2177e6109545177517760f2805102460f6c27d82cd058a16b694f87b105b208dc4e38d7489f70b3416286b1033a4b142b284a3284e04849de96072b490f6e091805103ca1ac400a8bd507b6366427d8051002a2f5411b812303ca0b34358819d258a15942cd9427024248fc2b88d2a87b7014400a8bd503ca048c35883db2bb613ee6b8856918850f6e028801517aa08dc09181e5059a0b4c358819d258a1594aeb85a1284e34ac09881350ae20c9c1218d9d1885063e09a94e6824701440f282cd02e2088c091852b182a355c5d786ef2afe15c4681412383ca0b34111805102e2569419788310b5a56dc4558bbb17ae248c4908baf16c2133c2bc90730dbe17742ef887510e6202c40c8fcf0eaa13ec9bf906907b6048c0c748abab6e55fc6208d63184116b60f282cd00a2088c0b895a50b5a20c62b78c15289a2eba2d6c6b1258a15d40ce8565059a56941e68bd70dbe21cc43e8fcf106641a41eac5c3069a078c1a3941303610f3611b94ef28ae31020c7c1c3031d01460f282cd05aa0b4c35582c50d6200541ea83cd00a2348482b88310a6a14e4a2485070a0a048409a83cb112622ac2d68a1e912708dca899348906320c469488930ad2353a449cabf0bb61adc82b86df10ea20ec61185791125308e48a891717364f646118b8c9a53176c37894950ad235b435b8d289063415c2ed86f106d2575cae9870f013206340ca85750b4a363c89485692b22078c2e1882f1062206443b92b70aa1363e11b949529de5762690c05107aa07941668d210a562ac437893029a4301441ea81e5059a0b1469091bb28622a9a690c6f1046e53bc8e693c69847141c493850480a3079416986ab0d62067495885650b360144a1381352892539a028c19d03ca1ac42b284572562166c2cf857526fa581c1e683d5059a0b5435580510a6a14e429588dd05ba08040d794fb0a4636bc496d03507590b760ac8a63150a148c7d1924c80a30674358856508ae1bc416682d5058a014410081af02420b74a3b8aa685bb0b34162823729de0b743d886f9105b15bc2b88bfe80a301440f18205184620b42e1856f17662d6451189b51fd920b6417882d109a3f3c9438265068e0d341b39069125a0362611c6f1046e22ec2b794ef18321adc5bdc6df136b21d4439884d1f9e4a1ca639068879b0f540f28173079a1bc416682c50d6226d42b48a839d0e141a4dad0570bb61bc46c794951a3615c46004927826a16b61f08032879b07940b983d50de20b340b883cd0b5a15a4493857928aa14ac5bd94f316b1249e6508bb28b5b16b45df43cd82e207940b983d50de20b341628237202616b46908dc482e70f340b94857936a2eca2b1c4cf10ad0f564e983d50446079416682c50d6200545418bbd124e158c5ec4927802a249c0f286ab06d2575cae9926101323ada541c5db0de208dc9e8886b0ad22a0c6114b5b859a0b5416986af0d5604d40198405261e189c19f81a50d120ea24e9c22303ca0b4c16286b1002a45740ce85650b36509c09081350a16249ca73450b846e142c16e43d584461bc40f282c50d6200541e689d3046e2ef42b483d493a70b64285c7ad107e4d241e5850b0242274a1e6d05726ee0b348ae819d2c0e167c079962d026a030c10980a5036107960f283cd0dd2583c89c8b5b0bb60f3487a81e5151a57bc26b8a792b36421c5e4915f28dd421e0f283cd09ae1ba4b079086a2bf246426b863517861b4435992d50a0a179c09a95a6a2ab135c68d95b918852d6e0f28015178e0f34374960f16b543d61e681e5102a43d4b0791399abe2f1426b8c431a3315b468c50f5879a20540f284d721ea2ed47dd86a3058e2d7436a8d9f031a2e74883c6f10ada57427ddc6f11f7543d61e684d70de220540f290879476310a7ddcb9d25aa15b4743c1212099387ead085f096b7135caca8c4296671b443598a318bce387a516c34d2b7e154240ad15d0b3a28b21e6c1e5079a2cea373c6f1046e21ac81b883d0dcd0f360f2817104461ba45188b5b0bb61adc378959b102a2cac58f8ab51fbe39fc1e6852f21062ccc566961d16012d6e3788d4517922e4c6b04a3183ca088c0b886e916b628c2698cd31176a2eae11b8e7e96b71adcacd8b1f154b39fca2b4a3197922e4c3b24a2d89b206746cf86d5137d24ee0ce8344915343bc3134815963e14cc50741e5954a20542b48b5b0a7214ac45481e50af22ccc49d8a2c83cb22a45528b5b0a7220542b486f303ca3a1cabf90571546270c52148a9954a2d6c2958539102a15a4518857916662eac54695ef1152288c26b92d50a0a04d41e588b528f628aa599c6b70de608dc381886b110e0d3481b881f068a0b640c686a30aa128c65528b5b0a7220542b486f3151a57bc0f28b3325aa135c82b81350a0a28c445495a9079622d45154b33846e21ac81b883d05be4d240908b329d0f415c5164d75a68a2d825adc815154a358c5ad45778aee1b7a6b1c56928ad2d6e0f288150ad22a94ae392d48aef21d443988191f9e15dc2a84a898a0e06946cf4a258dbe224e439887d1f9e)) (q (ReplayFast.packedGroup 6 0x15b46ad84d9033a1ba4975856505a6063a091c01500a203cc69e85731a290056091805101e635e437880151af605c435882c50d561abc1668c27209a04840b985071a7905ce35d86f110aa21d436e86330f6a14bc2748cdf278635dc201862d0a46091c09c82ee82e301440798d790de2275c4ed8a8d02e20b746be817310aa21b4613889710a24c446bb86d309ae4b5428281351c9d0b7602880f302e235e41cd81738de2134a0b8c12300a203cc6bc86f1002a35ec0b88d3d1afa14bc29986b719be2a3c42a886d110a225c4288817262235dc368840302e6309c37481511ab6147c2678575145a1c0a0b9c85510ea1ed443582c72212413431984e90e86175c31682471baa54f4afc412380a203cc6bc86f1002a35ec16e805101e600546bd812302e601440798d790de200546bd93450737270c61342dd859a4d14613417380a203cc00a8d7b02e2048ea2b8d7c81e701445a18051024603cc2b881730a72088c82b8a72844715c42b78cfe82e703cc1cd812300a205cca8582cd058a1ac40ce92b12c0e15942cd942702425734a3b8c3682e703cc2b8856f00a233fa079c39b0d561ac409180510446415c079853929c64b542829449118204d41f095de81e70e6c166812300a205cc1cd82cd0446415c07986ab0de200541b495d30aea481cac8422387360b34162812300a205c41ed82dd044614ac69995cb19fd088e378822309f615e4267850a85bb05c4079839b059a0b5435582c50d62048c378819d256215942ba95bb08ae0f5429585350a720b74100911720990f56028812302e20e6c16683db256215d435b86df0d6206742b2887310fa3f3c41983d520a5142e35b86f10dbe4a3443a8873109a219c7e7864d0c9234921cdc0510dd2542c1cd80f30dd257bc09180510a160d9498489c309ae415c9f4822d04e60a742bb94e30a0a0f841f195e88aef15dc5a386b70af21b7c43e88330b86078c1d44577a8ae35aa285c39b02461bc402884d720ae1684028812301e60e6c26b8a7902e718c40b9439b80a2142c0b880f3024601442bb83650daa34b418d839b0bba18c635b94528bbb3534ab88a9c8aef1ba40b881230de201441ed85770a5614d46998cc90af22154436888528e2225c42888170c664c44a2e88611a8e195c6ea8d488aef088c2bc86b70de213ec267857689f74d1460842238de2088a1edcd4d0a5605ca111d345183905ce378950c81e7048c02880f309f61ac4166817307b6415c1118569293232a46b58d27150d0f6e3788bed07b513ee02884fb0bba2054a8545dd80a2142e3748bec89f703cc091805109f6205482b86f10a1614e45438a9d2b9629ca111c6f1044616861e78539147d13ee079812300a21ba427d86d50de2142c29585391a9a34cc53e964f0d6e15e40a8881f0e0621841a689bc8a1751545a344fb8de20f6e42a8223112e14ac6088d4d193e5634699439b8a5614e453e4223a68a515c61b40f380a2581ca85822302e20144091960720ae4ddc16686ab058a1ac437888550df20f3c82687d50f622fa45af8c1d147e048482f82d90a72079c079834d25220e6c0c686930d2a0f6a111c171138605c4b03812300a2135c82b86cd29c2367c2eb818d2a161bc442a87d510ea088c1e78be9147e14e40f3905f252258241cd834d0d2a2d7c1edc6f104f21d2a1e7c2c71505088e60e8fed150d079604f81b48247014400a81231b26079435882c50d5e0b4c166863100a200546c98223033a4b1437f85650b36225ca1f942683cb014400a81230e76364a091c051002a27ac4f781230d9a4712091c051002a088c37881232ade079435882c51505079602880150de2048cab7822309ae270c2838c350242588a091c051002a088c26c819d102a4b142b282c50b42509c09095dd1a45014600a81e50d620b1416982d5059a01440918d85178a30ac11b82d90f6221fc1e786bb13c2277436e863b0a0e14144938ce2879f01440f28123178a0b3461581711b0e1bbcb18957e824701440f282d505a60b143588123079e0f6c2838505024204c409a83cb1126246448e8a27006614ec1f08b8e87b713ec1e781230bb601440f282cd058a1ac41ed850b0bba24645ae8bb51792247435d86df10ea21345ce845b2a36193c5e1865716b6141a2eec5db0de208dca4a94ef2b71142e2ed86f10f1e53d42858b5d176a2f245bf907306aa15148df92a48a17176c378915487b713ec1e7812300a2079416682c50d62067496285650aea166c22b942707b6048428544fbac0e048c2ed86f100a2079416682c50d6213ec7dd8bb489f7346cadc9494879f005402881e50d62048c5e382c50bb61bc4a4a89d32b29048e091822302e201440f282cd079e13ec5c986b70bba34c411b856b1751177635b8e7f163d13ee27d8ba916ba2ed435d84cf2aed0f3e091822302e201440f282cd05a61abc16286b1033a4b142b2857508ae177411b84fb079e303c27884f311250f3e2ed86bb1fbe39fc31a863b1a8a34fc66393d508060f3a2eec1e50d6206742b2845702e21aac96285750446176c02882cd0d5e2d745e486bb27aa26d47d191090cae2f0ca7d94a289f71bc4373957f181d048e111817100a2079416684fb0bb61bc42ee8237024653bc607856b183517765d48b5d14ee2ed227dc22302e201440f282cd0d62067496285650aea) (q (ReplayFast.packedGroup 6 0x141c2828121026204d41e5933f04860c9c787944f1632539c7bf85ad0bbe08dc5ea45df88b6224c5de45ad833a15922b1c03f002a4b5426b81350a0a158c36a85779b3e0ef40d293f88ac700fc00a92d5026a135c28285630796048482b84b7151a57bc13284ff064e44042e785d51dd6264c26992850cfa3fc4944947b02b23dfc7c38e05050e36547598095092242bca4245639bae1b1c8da44b7802a13640ce952f006212da27fc1f7034a4bfa25bd15d25fa159223ec0c301820e2a1eac32d06290f3677f8f230c963caa1d3c5cd0baa165c9534265802a0c1401f422d8bb6193a0c7c4c308a500fe116803f059a099201fc22d00460e9c0c7803f0e76177c2b583cd15750e9e35280148047005410480230d5612da0c7c5db0de200541168209007e0f5416286ab059a12dc352818f074e215c35b856308f90e9e2ed86f1074e15ac26795451ade3f9435b8c0a831f0b340c78ab087ab176c3788015045a082401f84ff004609941ea88570d6e2ac423e8aa7099e176c378907288fb440436f8b8d10ea20eca9c43d5804613fc378818f074e15aca2a84ff0046063c1d3856b11350e9e37883a70d6e08dc73f9290874f55146124265951a0054104930906ca0ea41d382bf05820c6c139801d026e02940da418faa8a2b22011c015257208240c7836906860ea415f868b04e6468c0119048845b0f5413282cd058a00fc11685df0b5a15ac23e43d587aa1bc413282cd007e08b42bb82370bc615acad6934507b22d5a2f1cb9b0ae62a2a2bbd60929de11ce2b58573180108b600a86b1045a15da1eac265059a1ac401f801507aa11cc2bb86e7174d11ce2ed822d0bc50f5637883d516b22e642b6934487ab1bfc3b24265807e099423987430dd20f54a2b87558ad615cc68743d587aa1e623a1cd570dd211f4a2b447384ca00fc23986e90e861d542b5904728ae2e923aacbbf0d6e515ca648e7e8e8700fc23986f10e8615ac6b04743807e099423986e90e861adc11b8aa48e97080c88047439a264864b2c462f8986190c404447384ca00fc3748743156200fc00a8473046e58242b68b0c88e7176c69d82370d6e515c36f862f10f621d443b81210c6618ec41d884d0f2633149a482b309861a3c67d865708e6193a3a1c6e9194e326c648856d28ad1b9eaa28c0c84cb00fcb03960d04ca1b9c2ef86f30ad61d946ba46e7ac1a063cb0395ef002a1bc42ed8743099e1d2c83989050dcd1d2e2b586f11ac11d0e00a8743122a1b9a3a1d54512821b9a132d60d007e099439dcbaf2a8a3052132d60d031e57bc00a8265121a1b9a132c03f2c0e176c2f182650dff15b411b94ef17fd099601f96070bb6178cb0182648bc72e9c11b887b29de18d46068d3506930de48364265a68a593c435886d17fe207c43b885108b64fac9438c1304ca4fbc2f183488dcf164c36680508b430de491d458b8da618a223ecd030ada34da1bdc355072507961e588b4807f005401f82c50d560b342c5847d041212dc6cc81e50d4a0dec2d08bd51a5635c411b83d90eaa4bcc40945a18412176c37384cf220205cc2d08865046e2f6435f8b6282e70f640b946e7977a344411b952883cb00541048bb11aaa341411b85db0d4a0dec69c845b2202333c1e98893279e04840f246a5841206742a0d1a90992175225bc369075219fc387447d859a19346cc857706f61a9425b85db08fa133c2a08bd923222d8a2a0c5db046e16841ec8c091a5e150464c46a5976255fc60b464d802a19268c2867d24a912de5ea8d2b1ae230fc1ec84b68c63164c9f745dd84064e022c5c2cd002a46bc2c5820304120c8a2c5c6ab0dca1a1c2ea4577859a0b543588015033a4b142b2858f0b160274b1684670186007c8d49515234d142e2c9850b247512dea9393970ea908b62c692c4807f005401f80a306f608b4aed84b71a5635c41ec956486cf03641b383a8896f005401f80a306f608b400a80a308fa411c58c447d977a5964688422d807e0054051837b2bde2ec46aa8d05045a12b40518d3908b61bc443687f7098611f41e98cce845b34146aa80a306f640f40518d3908b6176c378822d199e0f4c43692d7107e1fdcb1a9348845b028c69c845b0bb626ec92a8d5929da4b5c32b865904ca44046a883430b9a081c0fb8643080618ac2c880d904b21fd2051c589256100fe00a85ab0d8e1b946eb86890cf61a1c1f291850baa173410485910b1208b423481a5034e15dc59295931f523d9473b8e931f423e7424880ef007e11c40519119096d15de00a86c70dca1a1c2ea867b230a082411681a70b9a16242c884691bae0f9434486330bba08f42bb856b099e3ab478f457781e639dc7d085771f3a11c45cd45dd802a1b1c37286870baa19ec8c28209045a069c2e685891bae1a243199043047a2c742ee8b9908b615b47f345dd87ca4da42bb43ef824a0fba2d0cd090ea9150611b86bf25ea549c8a482c70f6215043524577a04e3c62285d1af284247642e744fb8d9240fa274c5732cad08b61a2952f069258dc1168e591f9a58fa269c1952b750f6eb20888487ab35cc2b58d568737510c380437b86f615ac2b68d0486f734e42b98d1085bb15d42e8418f86fa06541a2417387ae3302079c3d901e505c61bd86730e1d048e2cb871281e70f5c65c4051a55a1c3200ac05101e6275c00a81231a2a) (ReplayFast.packedGroup 6 0x38222e0c18d10d1140628085c10d8e1b544aa82c711d61b344ff86ef25aa269c09095dc8b83140436686d10daa1aa447585c113ea253c37789a30ae20f3a2e0c50111d61b3436a80d1019a4cf496a85a902424bec1e585c1058e22dc4cf8f692a0d22de3548571116a27c437783ce8b8322d44a5450191d638944ca933d0aea1b3436a86c70d6a140445b88cb0ade14ac51245018072393c99e85750d6a01b40348067030a0484474856f0a564aec36f85c110ea12b44058501079611344714e4fa67a15d435a81e3040222dc2b7852b294126564758e25267a15d435a806900ce008400b815b0a7204dc36f816910fa078c41985c30ade15c44ca4e258d8e23fa6efc7a90dea0b24a6687228733039c07283989bb70b2c1a782ea9b9f0aa411582729b8b188c48c4dc1851e50ea6cfc1c324f51d460ae875098031bbc6004d9d80c63e4a6cac6f127851536379854c9b270a6c8464d8f80d2376a6c4c06328c51d3604a874c9b0f018485a4d7b837241726bac09121b935ce0308f249adf181c866805c9adb109401e80729ad71dfc39a8071000a09326b1c163285a106430981410022000c9a14d618122424a4a8c951270135662c985d09aab15b44354d518d861c3415794689a9f012c0424d458d9619dc38747138d0a1c4a6a1c5990ba1254e08090f092a3164c366895312a21c343889247055e074406c81010b9934ee95486dc9a6319c495545978b2e491a697c2a3269934b61b9837101b1084610883a8895f12bc5394d298af2218a693c04f0111349602a8059035927de0bf8e1113ee3892690c94113750bf617e86b29a3b05449638d1b8d624b7264dc2c906a21eaa649c6a90d56047a61acc35192615cc64d4bbf8ad615cc4cd41ff818207fc5df4d138ad656b2687c6210d65342610481b49a0715d42e74cfb82ae0c6267cc1df071132de65b856f0ae632ea545c6d30c592196545886496ff3c4c5bf8f2a998f2764314866f04e132be0e68fd2994f18045824ca585a23f4a64bc099035932360e881ac98ff1b54b214c5f86a252a487c428184ce0a0261fc57525de0e5261dc589255d30d62b5856d192130b60438184984b0b245c94c2382624baa60bc279072530262c485ce98031bd43788c7e97f72fec636856d18c12fee2b4857118bd2fb687c827924112f6672a8f0704f63bf25bdcb7b1f19241e79f89071ded07a60f48d450ae634725dfcfd303612a3604e8a8c975f2ebc7a08e6904fa3c225d7cbaf04f209fc7314baf9cae09ec77f4b9386a20cda5bfc6fd1e512dee7d286fd1f512d8e2ba926496c325045ae46e983361ba25afc29d04e92d7626f93e69587035c5614b5b84ce0cd256bc0c12c9126f64de91ac95870314161421f843e09da552c1d5022a0562550c1d71fa52a561339296951b0eec01949c39386314c2978c68938714ac4e1416982d23a246e081631d05293e87180091069292e527852b149505a60af8dcf02d23aa20afc15d02be377a545d5f10a6a27823d5c7ab05b1205682988631029237646e933c95070abc33c4a79894e102253bc6bf25b129ce1a88394945b0cc450249f7882238622b0d24b28361a3a272c4e50336117c2af856108ce066c80a49efaa4a456c96c49eb832e15824f2c19d27d24bfa4f0cbf117ea14ac5fd41f3832a0ddc0f9814d03c127765848b270a522cf24edcb09167a12c458c47f58fea3a3a39dc2670e75275e36989410d65274e1a88bda938f15c4b1c4921924244f456149c38a6a313a4e0c1df0a3d26f606180c1071126ee36a948692830b3c4a049b580aa46f24c9c0c3018a19e24a0c2d10065249e24e84ca92430d541ad8ad6923b00e44714919855a097248ac91514c614e466349158a6614ac532490d8d6e59323a9c6b70ea524160318ef489f31a5427c48c7abfe2a54b258d4286730d44829911d067107a62b781e8918b49d428f48c1938227fc29589e490af3f14019812d0a0d20c642b88312bf922ae0a892c70a3e1384204489b9dca16a40ee912e912705340c2487b82a20c3a432cc2d182d21864308c8d194a14a46574861abe614bc2958c8890af33e46ac85291b1120c6297852b19cd205635e8c3a8feb1fd475a47f786a20cd23fac15f1c151fb616b83bc8fcb01943f2479980b204da3c9c15725bd1e3e3db88988edf031406a82128e8707fca60473ba1f20d4482746ffa13a530a373c4b10dcd1ba627285608dcf0f442948fa08d4b486478d45638d6e332c278947088e308dc96543db87b614bc2998a6a87b7333429d8a8086cf1aec64b42d5899e15ac1ed42658da218a201fc03f04ca005495c820909ae44042ea85cf0a0a1304264868b09a64fdc1b342d38fda0b62132c03f04ca1ac435582d5059a141c2828131026a1a9401f856304ca005435885050a0e04c436b82cd064e0b4c09a82d5065e102c1f0901508ce3dfc26191011f0606940d5908f090a3b747378eb32666038c238876f100a12d2352c3e9077215de29192350a39099601f857704c913fe22994f921490996132803f002a12dc2b186d725aa135c82b813509fe141419391011dd617541e583e9250a1a2c3438ff1237a22d41dc8f7f1ebe3e147028e6f1efa03ac9c345e3997e15b466c4577802a4b5426b86d5026a15dc28245df8bb64f622d6c2372b45158e01f85630d620b1435582d3059a)))) (q (q (ReplayFast.packedGroup 6 0x3ac8dc435381da01840b285bf085a12e43ff87fb100242ec41a877721520d4c9cf4fa38b3e407a7cec4870b7e105425c4f93803e10227c6c1bb02893dfe24b88349a9f0ecc655c46f13de192c230c7fd0fe611824f7c46f13dd325e14c916e97b32bf44f8c52b1601274e0749238938b125c85748fd852a4cba47dd0911ae600441fa41fb83f6173a479c0fd1a9d239e1aa89d291c33be457948dba1fe314a46bc04f010d1d9626b94ea847f234411f88fb0eca23cc4e286f30032026c01482370486238447e88e711ae4c247bf88da91cf0c6c46bd57f11ad08fe479809b11fa02f4064838f058600a400c823f11a21d9404e8097046e2f6422d88e6938b14fc04b8099133204c44cd8203035926ae2f58fe48ecb02643b2809703611d963b288fb024232ac04e8099040604c486f89c526f226ac2b794648ecb4df43b249178d5a1aa44f8476591f6415c64b88fb040632ac9bc8999122e1d944e549859f8e41147e149678ada26124b0c6f30dea258247dc8fb002a23ec9be899b12cd267629c945693373e344ce856913353e362b685711389259e4688967276a2efe9db88da91f732ac47d88e50c7623ca47dc633003223ec05e90a50806063a47dc8fb195526665df89ab0ada26627a9c32d06253aa675491c8992f025c64b4de384ce3d4a257c2c9095d32ae65589009b57433c4754da9859a57ba6d3cda91bc6369c13c8daa9bc709ec13e8de29f17032406388b907053e1e3558f8a9f0b38bc2f68e3a9ea719647a94f7f84ce3bda7b4c09b01320de492e4df18bf20ff26f0d0cf07ed222e445917b281d36a66d48de104fe37c216bc031005e0b5a7b3c6cb2af5357e9ef8ccb10861a5ca3c4d19ab3e34646af4f658b3a475a1cdc351073629ca7afc36906de22e27a0c39f1fc13cfe35d90c12a493cbeacd8b369e571a8416c4f298412173a792c5d927153c8e69891849a771aec69d4d3f8b4a491a53fcd3f0a7229fa548c52b0a662a4278fc66f12a5083610685d49e37101c28f4e4f81de393a19dc2c904ce0cea789c6f51fdd155e1559410878f0f1c2ab846c9e13195c9d64f07846e27d277fd2e728d93bf633586cb0c86100c3134d219a4200ca697c4ab1a5d169e36685a70e213bd60738e1e80af087402b42b7856e44ea2d6c6b70b59049e26b86d502a2148a084c1090376049a775c4d7258d33f62b584cf0bb60f642f7845b19f93ba696a80590a093b761ad82cb066932d604d82a912a5312614b825097d732d4624835b17d53b0624a93f281bb037403a4eb7855209c2759c3d30bdd3aa6a2193c89d3b173408085ce9d2718043038e9c9d23007c0434e899c7638c471e8495042e0ec42078d6e9d0f00ec0394e838eee1e8273fc26104ba0c048354191821e064273bc5d50d160eb2737c22b04e139a6251855b282d398e112861104b939661159030856f44dc15b4e578932573a19bc2cb066d39563778ec087570c2417f83aa9c97024c0488e4a9c9f0a3c83e8dc08fdb00c401787ec9c4b057471b4e1f85120af2704c1dd1fe9362e11282a504b504de02581369a8f35dc6a3852b1b1536de081843f010d2ec62ff94230f06212431e4a2fa5020fdc513c00d00264202512c3bb2c550bbe030806305dd288e156826093ff05440c449f593ea1a4c70f49f5a8961b724f8c66b0c4d27be24284b493cb179c202862c93ab1ac43558520934f269c513852b144526fe5d88bc70a5a28ba4d3c5390a662ea2411c58103221da4411499f82021a3a4cac1f906da0eaa4bfc7b121f125ee271852292f3167493249738d7e27ba4b7c28b1ecd25a635f903b10c5256e0e8909892af017c8a749558c2e49021efc46f07bd253e2439424929703f403381df228d24f604d82a501b123ae24683b707e9232e0e481469193252c3ea48c186de0ca245bc34d2c1522c60738074915b1cd40394837831a23a22ddc56f2a211406748889681a3253c18c40178d8e23ac00b80d10a7214ac28088370d9a16ea41bc97320ae22c22ddc8eb002e034429c852b0daa4cf42ba8837115a0d548e4889d0fb253cc2dd8394915b24f482b88ac906f230482b88ca81a3005c28086ab11d60344066806900ce22dc41b81e30b6a079c46486cd030a27fc99e81210b521b544df895512d2472449bd05121fd20de28088b70d56034406686cd13fe4cf42ba85a90daa26fc4aa89692392510c539419d8d561aa40ce928f2589005e2808017116e3e9c41b80cf019a1b54366895513fe0e2c1aa8933864a3dca45bc6c712f5005e7d3801687330b2c9fd40178a021aac06880cd00da01a436a86cd002e24dc4bf851f10ba16a41ad89bf12b5005e36a80cf019a140400b86cd07161ad436f88731f9e1aac068806d00d20e6445b89570a3e0d442d489bf126522de06880cd00da01a48e4834f12de147c4df85a887331b7c43f87d910e61ecc01c815b00ce21744ab82c705da382c9de8109072a0e6490040178daa23ac00b8501132a02fc06682130dae01ac1938ee90da23bac0f38979116e3cba4cac0170a0222c442e83550daa22b200bc6d70a021b5419380171b6e3ee200bc6cd002e008409b81210d6a23ac28086df10ea1ea435386ab019a267c4f289949347125410b8d6e933f25fc46589d50dbe079c2b4902a932b43fc4b7494f869a21724a5c7bf11d30b2419b48b78c0e) (q (ReplayFast.packedGroup 6 0x49ae71b82ff1c5136ae8e880ed1b561ffc931cf9d1c85398e143828905160a3c7198e311cc63922926c2170516121c03280ef095612947228e3f012a493471681bf24bb434c86791d111d5493604a848700ca474447587e9219e4214869824b039207141708e29234a38aa8f1d1d11c6a03bc01d80750e5e428c8f18e3122b649328f1d1d11c6a03bc01d80750e6e1e8c39790a323c617e4913924d9c9212944758e3ea44f38d4077828f26e20ae413c8e32a3c7456471f84a50f1a392284cc0f92676368c8e8803b2469327e01d927883f300a410e8e2f1186089400e80870882391c21d8f85129645a410e8225003a38bc46180870882391c21d8f8512960a7c21f8e41214a390c1618ab703f238b42df85d5193d252e7198e2f1c6a09e455b48c381f203f407d8e35044a38cc13c8e431c8238b42df8ff50ba62ad245ec4931296391225ac3a31c620a2c07c80651ffe390c71d83b11c6e060c8c59007011638bc01a8449042e390424380ef129e230c3f187e91c564354842824b05c20b9c71c8e11073e4c5471943a381063924156861104ba00748f140838cae020c71483a31c6a481c25a43a3a40e497c71d84951c8650943f4908501f2408404590a51c5e00741d1829f0c8609721d1ce310532181c10b82531c6e0b9c1d192271c7112d607c90a501f222f471d8495003e022c721840b0892509472090cf01de1ffc25a84b908f216cc84c408381f205dc0418e411443112404540839c9203e40bb88bd039e0fc45108e352042020c7218e2f003248e406b9247a08248fe1d18e36a47345a47444a219c92125407c8177117a38ec1d891d107ea433c3ff84ad039e03bc5108e430eba12e423c85ab0b66084c722909b1b9206ca91ac0e900e9480631980f907e212b4900844b2433022c903c1831c6d480602791e3a00e38da8ebc0ef0971474620a8e42a39b09e415c4859a2ca38c410e80ef10b2433c414849500ca1e342fc937122e638cc15593631c72071c714825f0f3b0bfc71b478d883212541fd42bb8c960a24049931b04f21e3486a87d10f3a1d1c47e835905751d062fe8e3b1f0a104498c87410c794716aad8086a3772694717426d852a09b28dac4a3078d46b66c5919185f238da8c4c3b7076638f471d843b11ad36ee0498dbaa2f738cc89ed3151c55405607e90150816463a80ad01501d638b4844d18b1c6d40568618e4705321254303915f10b2199c3cf80fd00ce0acc51782bd036e0d6471c9015211239146b7849d076e4cb489e8e3ea2cb181c24a80ef22b6368c71b918b1c8638b47ce8415210f421c3ff515f8c0e125486790e907ee004c02e515b81de0a6420c8ec0a27b38d47198291227a368c0738ec10826455672b8e3aa27b38cc148821b0c0e09343c190c3227a391a8a7c1d31c89451e07581bf222d44f63f5935d0836390a89cc06701fa402c11f91378d02391a4a5c48d090e38fc720809d129544a68948e330e7a1e0c3e886630c9644bea058e3ea253129c0ef8067265a03e471690b5837642d288ec64b223353ec71f5015851617fc844824d0f0620143f58497222e199c0e481bf0afa38a471684b907f6390471e843f2029445e2ff9081012602447198e2b06820912840c28b2102422610a821b2a5a38ca64bc5ff2112325a87ad4fb1c79438671490dd8a2e3912866cdbd1c6d4226000800b2111430604a848522dd42d628b8e28a13b38a49a09164935b121c4d68859219e42741fb49ad8946027403581b7051e03bc24386670df642741fb90cf0ffe12e42d5962b1b9200bc71581c30372070471c8e2d1c520aac18480d9135a082c0ac509d875e58aa846cdcb1c6d18fe846863f1b814266b158e44908f3754719463f8bfa105c14780ef090e01946cd909907ee1fa4867884710521ffc31e863f24c6199c51084b90ae22154442889710964a4c86983590afa41a284cc28f01de17f420b848700ca00341fd87e9219e211c41487ff21a618fc3338a2109720d642be8571111142362fe8417090e1e7c843d0cf07f537760ed907d02b2006c7218415083a106c7208da31bba391a83ece3720bb05ec828cda3209f107472150498e162a0a4a4c495129239226e5cdcb1c5a46ac0bc81151c56070c8ec8e389b9706e40df81bd1c56391471c8aa502b605ec28b8da31c8638f420e8dcb219e4394a154dcb8a2214643cf8dcb0aae38c26e5c5171b9638cc71e8aa502f6368c721841d02b641247248fe1071e0e7415e8e34a09341249ae800724d5412624a821b1add411e813808aa077007c802502b8536122c20485170bf2391472186fd0396199c9aa882510b5409e0bd8e36a02b03e40bb808a9c43181c1d8849507f9384610c8279224231c696988e894f729ec70884191f4129ee20684131c4124563788c70918f231c48a96050a7614d453d4ff18986174a7ddcfbb0c460ab42548ff1070219e2809c5330a7234f264fc237166d311e64f835118d52fae61b8cb3069e31da5f4cbeb17d20d6c6234beb86aa0d445ef4be197d60d541a88be09feb143c28a906a9fe3188c5114e7d82ce05b40b78e7c9fdb167c4f54fe781ca43824e9c48913a526fe4d389be9f9b250496e4fc582ae3a6636a852098e31bcc37a8c7088f311e474c84751c8111e623c846f1c7d3eee31182ad09523ee62d386789f4f03a48f189ee9f4b) (ReplayFast.packedGroup 6 0x3e3480b8ef0918b03ec42dc31b0585209e07f91968ebb11047234741810638b407684471c8638ec7ce84b5890e1ffc867942485cb38ec1d8874081430aac07e80831c5a06ec7fc80871c7600741d8825d0bf202840a24083896a38f41d180831c8e08fc03392011c823fe471d83b11c6e462c803801d0036217c172875d12321d04724475d84b22312172ce370106391c25a8e3d240239047fc918b1f0a060c1d18d8b05ca252a25ac4b507461e743ae44b59c6e020c72383a300ce03e425a8e4503a608fc25380d9055a45a40c1808b087e1a3a25ace291762216c2fc83a326fa38e472486fd0aea071c07c8e43096a408441393551c8240ae21f8e911fe540861d193711c662ec4724849726fa38e437e88292042128447e8e3ea04320a43e783a326e238cc0498bb11c92125c9be8e390dfa0a6c0e380610106391c11f80f903f245a412f8e3505c2452c33288fd04ce38fc95e83c11fe639025d8c3a3095207e46e2485b9c920e8c9be8e391c52071c721849707464df471c86fd053603e4333885b104a4d542c28e410b5610fc90244b587464df407c80d301aa07e412e825b08062754045818325b90e8e71880831c8e03e41d18e49096a38d4903902101164294717840b009e2ec225ad207096a38f40418e4701f2022c8ef840b087638bc5d8cf8517610e8e71880831c8e03e41d18e35096a38f481592070116477c21d91f79f0a252a25ad2070106391c72192011c823fe471d83b10836180414591df1c5e085c8fb43a38546491a041d2191c7a020c72483a30d0638d21d1c0831c92390c1d184870d0239021d1c0f91ffe38ec1d18e311cc6509425a87e91c5242143ae817705c2477c9bb8e2ea6fb38dc15582f9285e401a905d20b028948662209218a6f3102c2158409077238ea815c4a901f2019c04d93d7055238e406c9197052e07347148e2b05ce43cc3b0908520564dde10b824aa6eb1a0c723521981f248628e7c2af1bf612a401580d8a11308fc30085ff1c7a473c724502ba11238ba463c331032503be724848b01de17e414380d7080640ac7148061038e47bc71882a51c664d8c41486630cce192c37e8e3f1c8a231c80f51ef838e0184173913f21a642cc874800f04a544fe004800b227d4076077828705560a9c7188e3322ca38bc39e901d239940ae202902aa28317e420584031c7a01948a048c78a2e1624714855b1c56070499592eb0a7e390c82188c702b647ba9b2c287053e0a847188e3904360b9c129875f21e54d0e72484950922446471e533d84f22ab299cd2fd03e14cc60dd81bd264338a41848e38a4c7188c71e80db018a030406180bd2642368c07e80f9255239047168e35051209e415c87a5100a498a990c6231c7a184472380db0076107c03a872f0e6e4c843d18e35265f0a248e65321820639049908487091638f43118e48a643040c720803b0bf24c8499c8e3ca64303fc71680db00be024c3118e49052a42bc41a8e29037e4372921c1031c82121c24490dd1c793a1e07d8da301fe38b40818e4101b6030c9218e311d0e4c2c12e530fa11644b2743c0db01f6368c0818e4101fe38b49218e3101864c3c71e8e8704b94c3e07f8e2d01f6368c0818e4101b6358a743c0db01f6368c0818e4101fe38b49218e310062058c0dd805f018a10242058ff51c863a1c72285bf0e5e1cd4872875910421ddc94f81450b0a4e7c71c82e10df60e3c23e530b890e122471e8ff51c89490e049816303760a4492190af28d60b84244848b1c6e38e47228e4926070e747f052fd82b6058c97ac1591c514bce7168e43030a16fc28b8e45091206fc2c251c1851209e415b91c1224146960e481c5037e38a47158e2d234a478e8f18da2a5df0aac016811b25de1acc4dd86d104c54bbe01682ab0c36464413152e9a14646447ec8fc11c7a17e430883fb083e391a973c43301ce1cbc3fd807902de38b499d84890b66475a96fc2b301b612b420581e3020a40ec0408e291c6e0bec6de8d8b1c5638c404881b900c60a2c86e91458912451296cc40b01b6390499d80fd1c5a368c72192d382de01e2384c3410ab2077c153838d0e1239ba965c34113b138461a0855900da077c253932d01b60a9c7088e3501f64d2c6d18e2f02c64b2c718924305c248ce9198e36a597362c9b886d306064b2630e86b2a58b38dc8558e2ea07703e471680fd1c82020472181650b7e44045074e118682129c0ef932d1c2238fc2ad94ae9c23390c03081650e8935be14c80fd1ade4b1471e849b1c224b242fc85ff1fe640ec7234e1180ce1dec3bf90d50c26051487182e7021e4cac71c8099231e075c9968e2f01b238cc1508e111c694b26a11918f1c5d4b1e008801321c61d7c12652c59ade0a643038495257638841fe8e3b075e013c6df52bb8fce1fa4309908521c6472e007824c9adf102c21f84451c7a38ec1d884951c4235bc3f3800f23954ade3468e40949f1ffc3fd90bb149d1496242809501da11047ff808b010e38ec9a3801f1bf639249568e3100c60a6471b817b1c8638a42df842103761492956c4410c2e4c5c20452ab8032027405e823f1c7e391c04384491c8211046d58e3ca553019c07d80d8a54b0b8417c83091c52389485452a1837a0a3441a529f81260a4c869528f82f238da8bac28b052238d48ba8e32a51b0ef4990527b838e))) (q (ReplayFast.packedGroup 6 0x42260418fff1c59089e060801d044e28b684490a4844f368c5168e2d044e453a516cda31c52078c0b181851459089e10e8e2f007608947198093044e06dc71681cd03a238ac1a58e3906620a4c90086830d0a391c720843101d2481e2448956a40338cc7178e3504f22aa2135c75b0ec643543f59201042a08741128e2f1c6609ac13c93611c69480612e8dc50bf2184471e8e470926107c1fd4d939c5a074471c81d31c8a073471580d32402097412d81e10bf20b8472490a90ec220a46c952019c5a074471c81cd1c56035406980cd018e089c1128e3306960cc43a18a04a3cf4cac871508982b638a48a182e1010638b40db80d5030e0be417a83011c7242240fc925303c24ab47248353053638d40758391057a48bc3cf50898106061c0ad8e2922860b847168f8d0eb61da428f914305f2034c0ec932b211207647158e39243638ca8a1c083228607640d6514381a6096c060801d214a03540fc814f0a3d409e81390a49fff059472140a1892a03047ff8e3b05c2020c71691431c8211240508e39217203ac8bcc68d1c69450e24a83b101da103485c83f71c721f9c0eb81df0c264cac4658e449f77020c7168fff255a11247218e3b1c7a39047c69017129d0786069825d0c22391c6e28e3d04b60b842fc81b71c86106c0f0814d1c5205143b186130fd61cd41fc8ef107f6001c71d848700ee39047fc8da283c3371471e80d304ba18447238e430836096c17085f9018227047dd8e4503ba074c7148e2d03c23e348528763009e1fac7788e3a9f77371471e80d304b6124c8a181571c5127060ed89c0945b368c0db821d1c5e00ec5168e3903a2076c0eb8e2d1c524cac0729178945b08947198227069a3eec71681cd1c560d2c5164fbb844a38cc149834d1b4608740498e2f0076017c0db80e500e242b439b87a31dce38d47dd86831c8a391c0ee81e11c513eee2498fbb1c79450e0db80d304ba096c6e285f90c220b8471e8e47028a106c3b187eb07f5431672189c51b46020c71681651c5207540d650af904a1f9a4e2ce43268205bc0e78e2c8c2b4adc71a42298cae0b8406080d304b6362c130821d1c6638bc04982950452271430a8da284530b846c58e33052a024c069825b043a38bc114801d04c2195c0db80d5018242bc04381f9081638f424a88fb01da39042248daca15f368c0f090af1c8e125430b8e3ca17306dc14d8495137735cc85c8093078f003471983fd0bf24dc20f0d0c503c239246d180e51c7206dc06a80d300be26ec17090791c5e00ec511825b1b1601c42fc86210c4638cc872906b1c7a4a7c93c84931c7e0f1c72249bb9b4603940db89bb1c5e00ec9878070937707847248da301ca38e48a18e3d083e26ec03c8e450e5e07643ac91ada26a38aa862cda301ca38e40db80d31c6a0a341c882b705c2479c86242b79b4638e41c8828d01ca269471782b704f238cc844c22504e507866d180e51c7206dc069908903c238ac0ec8e450dfa46b471a907f1fae0b843cf89a521ca44ec71751ad9b4603940f08e2b03b242247228497235a0b8483c8e2f215e477e6c580931c6546b671c8e450dfa125c32b80e5036e43144148d930bf24a0c9b58903215e38ba83fc0e5072241fc1b0514381a6188c8b949bb81ca06dc20f84930fca358c14d828d1c8239243a4c6851c69078684481b71b4602440f08e3d0bfa12548a141e183c604e40c681e11fea043c84480d31b461d2424584911c8238fc8d683c1036e034c066823f1b462694170936d1c76016c7fd8a8d128218744dd4749821e02440db80d30e91422606a80c101a603346d180ab052a0a6c1478e331c7238d411293d703b6075c7168e291c56058c84491ad9c5e00ec8cc919785c2096a844d07906ee4d2a7f5c06d047e0364996828705560a847198e311c6a086c844824d0f061f4488e920c8afb0a6424184a7093612843338e451c8238fc21880e9218215f425c49c583a2077c71689c51c891856112821d055600a400e8083214a021c30a8e3d0c2e100421d8e47247a3e140c392211295185600e80870816020c71690a5044a38cc7248295012617a401485f907e212541fd91971c5205ec6d68615089241ac7208feb01da39140df9140a32f1f9c309815b010638b40dd8d7321c603ac076932b1c6a39040eb918b897e45a2810c2951c920a2471a92631d0d327e64f85f91445327e05590211c6a41e464f8e2ea0430a244624ca7847e2ec471c8ca7235a38ca5d8c28d05362ec2653c289052a2ec671a8e490206127c8b448bf85c201bc032848701d2408439790e52146429c5d88ca71c52093c71882f926e238e445f8e32849f107c300824e994f01bc810872f21462ec4256841f0c660fc417f8e3108a6329a810c41901d2401e0ad80789763121c6d185f922a523166c58e32917f071c94f43539c520a7c12e835301f6021c20590a502b60a7c12e80831c5a391c1708e43117e3fe46db86851c7638f472483b11f1a405c98c48bf810638b472088bf080638f245fc0ed1f1a216e7ce88050ec50d4e71480831c5a4cc407d829f1c8e01340278f851c6e0be471c88c510b6020c07d829f011639047168e47047e01ac721844b0b7e05943118401151e22fc72480d90ba6122c0ec83531c5523160278e3b0bf2020c71680fb1c8e0b84721842702ca2314045843f1c7a) (q (ReplayFast.packedGroup 6 0x38cc076d0851d7d03a60418e2d1c5206ec6b740a181d2368c050840b02a639040608e4311ae108471d40e98142054c72080cd885e390a050c1531c8202842448e45044e38f42428fa31c7d02860a98e41036e03a471680a11c72076c0eb81df1c524cac7228fff21c61d8c40290608143054c72080d5019a03b40748e2d014238c403181b7052e073471481dd228a39120e6c0a11c62054c72080d5052e47ba076c1531c8203540508e31012202c471581d503ae38a48f78e3881d3054c72080d5014238c40db83a3039e07340e88da31c5238ac9958e3901220a5c17389c51b0d035607480ed085503362fc82271c7a054c72080a11c62035406980cd1b46020c7168249088210ec7238e3b1c8617fc2df8e4904a20d841138e3d078251421b0c1531c8202847188063036e034c71f8479076612cc3ff87fb0fbe20d41ef82911c5e4a547194249810638b41138e3d02a639040508e3101aa030420492f9003e0ee41e18e3f010a02549a3815b029e38a46c48e3903ae077c71585671c8a152c65c40cd86c202847188297049238e4903920d01990d862fc82271c7a035472189c506c238ec9208e471ef600048a14361807a450a128c0911c56075c7dc422784a2054c72082271c52073c71681dd1c8a16dc72185d3218a10540a78a6484a3054c72082271c5207547158091036e02847188063039e38b407681db1c720a5c0ee8e4508164512113ce4302a6390424380a11c62089c71683a3039a07446d18e2b1c7203a4446422782a63904076885b04a1054e0a98da3010638b472184450ec6089c714825182ca02847188f8d06c242e2113c2511c6a054c6d18e370c7a089c72380a11c6203040ed922b02f638e471790a5052e085c00f8f39049918f67218783088b1fac22282271c8e054c6d180a11c6203047fc80870c7a007c79c463d82a6368c1288e350fd611148008849044e391c71d8f85084e18f2222c2271c8e054c6d180a11c62102c21f84451c7a38ec3008ef084a3089c72381531b46020c71680a11c6206dc14580eb1d4e102c21f84451c7a38ec30083b1145e47d41284f398bf218047f98e3c9d4f089c72381531b4603047fc918f1c763e1458184271c85089e0a98da3010638b40508e310d1a38d414580eb02a6368c22480c1044e364e0ad808a844f054c6d18449014238c48918e451b263ce404880091c5607540eb8e291c72089c1738ea6a247448c0ee8e28a247076471581df1c72028471882e722463a9e3af8ea69b27124c6c98e3c9d4f38e40508e3102a6368c8618ea71c5d3ce60a98da3089202847188063036e463430991ad1e7238a28d6c0c1208d3dfe0bd808a9e73054c6d180831c5a028471882272656075c6c48e38844f06dc8714153844e38e40e881db03ae38b4714932b02a6110e309814082a7054c72382271c72077c722920703b638a40eb932b03a238b407284431e7238f46c98e2b012202847188063036e3dfc8c64d93892e123c7248d931c7d3dfe0508e31051645e279cc2271c72075c715809103be39140ed8e29240e054c72380a11c6206dc249890522f1110e20584431c7600f479c8730844f054c723822722f1364e1e08dfa844f089c71481cf1c5a03940ea8e2b0122077472281531c8e0284718829700c606dc3408fd71c923dfc3cd4227938a028471881531c8e06dca3580e722f1054e0508e311b26039471681cf039a07447148e2b1c720b9c4e28153249e1d843098005210a1cd411385f91891364e6c980a11c6206dc8d68e3d0c02107c51782971c72481c1b0920da11601e28d6c9c52359481e0e881db1c5a058c71451ada35a38fc04a8d931c863dee0508e311ef6391421980790e5e43943ac935906c238e28a1c9c5014238c403181b7215a024471581d503ae450a8f3c299192d46b61e080d508cd364e06a80ad1ef63914249848f1b2638f27bdc0a11c6206dc0ee81df03a638a47bd8e38a287427471c42518172028471886010926094472281dd03be38a485cc2e71c7142a6138846d065e488a7bdcf7b1c59364e9938e3e945b10c490347c981d6039c215ce2d0106368a1b0c1b703b6075c8f38e2884530a3c15e422780e201dc074842b083e390471d8ffb1c79054e0e781cd1c5242a471540cd83a2076c0eb8e2d235a38a2050c0a1019a368c3ce9142819b271406680a1039e38b4072805f03ba39140ed8e39036e034c038873721ca1e8c0a9825b1b1608747198e2f1dce4a7c71a8497091239240f0c6851c81054e3ce80a0819b028406980cd018e00ec01e8e2f1c76087412e825b0da60c1c0a9928c814338a40f08e490142368c11389c50452364a050ce29010638b41b08fff01410d861b08e3d229e28b21b0d14303c2035406981f904ba0d4c369861d1c6a38dc724828f010638b417081b705f20bd471c86b307223f5c3cd87c906c21bf42878e44945b02848a182e1010638b40f08e491c5228b41a98e3501d642e47ddd1911c7128b6060801d145902868a182e103c2392471480c101a6483471e80a10bf2097400e80311f76021a906c0d501a607e4135c61704b9089e71481b701a6368c4e28d9301ca390c9ab86130e6a01e40388433083a00ec7238e3d283238ba0f0ce2901a6089c12d81e105c2453c6d181631c5a38dc0e681d303a238ac9958e451c7209ac465514f9c52) (ReplayFast.packedGroup 6 0x3647538e450f42121c755c5171c791e86017811702323a4439a81151c56070c04880110fc638c40318e93231a009c01080a1090603647538e450f42390499d91811c5a44c471a4ea78912124c71e861f25b2506a749c021004e028406d80d501b2127c7204e91822a38ac3f18e310042009c0508e491d22036c06a80d91c82126c24e84991c7a391471f854b26be42bc4474e919c92045471581c30fc638c403180910022373c8c690d3104a433c0a58e911c7a38849ae8e3b0816349c8284e91822a38ac28b8e45111e14fc2a58d889b9f045c08a8497092a39148118e3c9b13407c71f47e38f3a1f8a6b7c61d0c4a1aca6b6c9d31c9212542fc80910da21acc3068e47083e423438d4d619c824cec07e8e2d1b46058c20f8078976300b412e49a38042009c07e91828fc700b412d401193460a1c016825b13460044724829b1f750c3618681468023268c1438107005a2ec424f84a9095612947208e3d1c8a38fc3f1826305c247440088e2911960c3680b88ea802300b44d182870fc6098c08c830d061238e46e780108fc72ec42548e3d094a38fc1db84ab1c8a127c72089a30172041c017801b0042009c2fc86111c8e105c1fb87e30ed2358419795df281e274c08e8e2a9ac32ec433a85f9094a38fc2558e45095238f44d18287020e00b405082711c660a4c71c838d22da0b84687d2731c512ec64d182870042009c01680a101b22ec41388e33052638e412e926325892ec601382870042268c017801b005a577c271825d13a7186c68749c59baa0d2a4d1c287005a38c4148898384e638ca4a7c2991c92028424f9174910702d40e58dcb05f638e2438c40b0b66122440291d68aff368c21785b30afd1c8629f901e8aff035403c848901aa48da23cc1c9038a072c7148e2b1c7211e40ad90cc88f300f42d989d28177017c2d9848901aa20d43fd84b3203e14fc05d44619fea391472185b31c92089471982950126122c06a8031003a15fc20489550816110471d8da300be0ecc80f84df20d6146c7149341039241ec6b643b3891612b471f84790966192c1d984608aff392471982950126035406284a107fe38fc325857f010e368a2bfc5b30916017c2178ce3230a496467b8cd9097215fc390457d8bfe0a641268783100a1f442be485b891612542488e411c7a38fc04e888090931bec71681bb05c202f471a80a100de058c0828e3705f238e45d8907e80230a4c7194009838e439403080d5253e38cc39790a3027200240088835052e0a347188e351092368c9b885f90c4621c471e4849844a4dc46c5861106a51f7e0e381630e8a4c3c06a80cd00e51d160e3806101aa00040038003007604fc717876321764dac3f585f910e238f43118e4909160a6c86944b59c7a102c72184b520c11a361fb90cf0ffe418231ece3b1c7a0ec42438065013a102c06a80a1094618f4724868d1c5a1d1403380fb255245a48b882a11c6238cc71c8607037a378494f4745895a1132346c4ad0106113231ec4a3095a028415192a90d06113a2c0c7eb1c7653ec4a78e3c896703542568e3f08f2121425944458952028415192a9003208fc4418e468857025424480d50952020c7168067014205946c48e39055e106c71a80fb2552473c11f8e468837059403181bf05161d121efce3f203e14fc2c043c3855e020c7168067014203ec1ce92ab071619c406c43a39c62085c71e805d0f0643a43f584950532181c0ad80631c420ff41fd8e3b001a013c1d18e4502a6474472043a3810638b40df90d301b6021a1b0c2a321e10b961f8865704a31a34315424990be38da113c40d21a1054e72180fd093a01ec71e80831c5a019c05081531c8e08fc20d80d9044e38d4075824922720ab41548e391c6238cc1c886010e7a43a43cf8e1e8493391c07e8e3d1c923fe48c782e4844f019c24e80fd0142391c11f80d91c7a45a41518e311d2618ac582415381fa127403d8e3d010638b403380a1218638bc0a98e3524be4aac71d80d922d20ec420782a31c62268c72441539ff2430c07e849d00f638f403380a11c760ec420781531c7e027406c8e371cc6020c71680eb1c5e3dfc71481bb03b6125472482a9267a38ca0edcd7307e9054e03d8e3d1c76103c73180831c5a03ac07e8095091a38dc7bf8e29037623ea03dc07b003e054c7239005039b007c4418e351cc6020c71680eb078238fc04a83b91c76390423c84851c8616fc21084b313061fec85a883482a701ec1e083b91c76054c23c8e410846020c7168e430b7e175465d415380f603f4748407b894e020c7168a790a2e390c714807b1c62188c30b8e491c8e08fc0e78153039a39020a9c48b02a5073e0508287051e073a0e6ce47047e019c05080fd1ff2463c49e916923ed054e0dd806101aa16fc2168a4f097101ee53c80831c5a054c720807b03b6391c3078e49053207320edc07b02a6390425380831c5a028411f81cd050e0a2c0e7d2a91c69073653c85f90a2e38a40dd81b71c7203546dd8d611c663844715407b82a639040418e2d0a2e38a40dd850f14f217e403380a10172122c2428e491c7e37ec30f809d036e38e4805870b055e482c170838d1c6e577c806807b065106de1738eab1891054e0418e2d094e145c71481bb14f217e403380a101fa03a47248dfb2272391c71c823f05ce03640a282a90ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c71481c7020e045c0c9853f1b12041c0298e29038e045c0c98011012614fc08a8e3105ce086c85990f308ba441208cc4a7094239142a58e3e822b024c00880531c52071c030818d023246343099363105200b408a8e49069617e480f8e3f0c96198a1a5c0531c52071c168c011020e00b4859814b85c2097a08ac2ad0c46045208cc053005a046499a814985a2520208cce490922362208bc0531c52071c049806100221dac3b690bb231a02147188117055a4d0a08bc48300a638a40838021004e00b405080d9022a188c724848b1c824cec4d18e2d0282368a08ac26305c243ca042c76b21d2086c02ec2e70495014e029805d1c920a8c1578117022a0aa41a58e2b1c7238cc198801b23fe480202ec053023238d414e829f1c6638c40a4877b00ba17e439e405d82921dec02981191c6a0a7c718829d1c66086c042805d1c79021602981191c6a0a7c7188063010a04547158091002205246e7874701aa39041508e39053a38cc19881170696195c06b802f0812408c941843d1c8a391c37e85ff18f5052608a8e2b00a6046471a82a11c720a747198331053e38c410d808501ae0044083802f21aa1da413781930c96153208cc119022e00b40a48e31029638f46b7815504bd052e0a48e310f92052c6d18e37022a38ac08b8119002200b417f8d6d04bd052e02980c30036409a0a4c7c9010a014c06b81151c560244008802f0292391424b814b1b4612f471e85670bf217fc3ae84088acf020c71680630f92440c3d18dbb1c660a9c7eb8e38897b1f2430387191c5e459480a8e408297021403181151c56024400890d3219e440c842814b1c7a181c1e4d43300b9052e04281151c560244008805301ae046408b802f02960b96205860b05c7391c128c4331c85052e8b7895723ce17e401e8e47248238ea0a4cdcf00c61f240428053022a38ac048801122061e8c84281491c72052c6d180831fae38b20a5c08500c6045471580910022434c28b8e3d209e457a0a4c2a71c66086c02e8eaa810b014c06181151c5600440108027015207140dc81c31c8a38b471c900b01060aac7248da31c62145c71e904f1d81014e08a8e2b029638f402981c521b9014e01380210142014c06c81491c5a4cec0428e49104e38d424580db05c638e43f18e31022a38ac0488251210105260428e491b9e045471581b904a2052471f80270042028402980d901b61f8c718806301220044083802f005a46343b68dbb215238ca128c14b1c7a021472480530fc638c408a8e2b0122045c008802f0bf217fc2048e472046102c920843d0882390c7228e3b1c8202ec6d1414b810a392401380210142014c06c80db0fc638c408a8e2b012200443038495029638b40dc9281286905260428e49004e0084050805301b2036c1718e390fc638c408a8e2b002212440a48e3d0c0e052c71681b904a1052e06d8083267647447608da28293052c37d80851c92124401380210142014c06c80db0fc638c403181151c56024408b8011204639140e28148829702147248491004e0084050805301b2036c1718e390fc638c403181151c56024408b8011020e052c71e815520460e34722832f038a427ca07414b810a39243f18e310c0e0b92042c14b00a60b8c71c8119022e00bc54185f90c3e38f404282e5804e0084050805301b2036c1718e390fc638c408a8e2b0022123412881b91c5a020c99d91d10e2e368a128c091216e28bc1708ddc8297009c01080a100a6036406d82e31c721f8c7188063022a38ac0488011005e1bec3858e45038a119c71f848f0293152c8c688250b0d02162338e3e80a705240298e33022a38ac08c80851c7a129c25084a91c8a159c71f8e490a96192c5984085829639043f18e310292014c719848300c6045471580910022021472484ab094a391471f81c524b9021610d8483022a38ac008805d0c0e1e0c6dd87eb038a021472283b7094638fa0a5c14900a638cc24180c505c638e43f18e31022a38ac008802709361dcc24e8e3d1c92391430381c51b7505261718e390fc638c408a8e2b023203547498e411c92126c24e84991c7a39142b38e3f0c0e152c0a48da301ce039471a8e2d1c8610741728cd7029612f492b41499c56035472084991c7e1274722854b093639240418e2d01d638d41288e3101aa390424d8e3d0c0e2cba029c48305c638e400880531c6e0bec6e5405380a6128c01683c904e1021624191d107ed014e08a8e2b0122004424187e31c62018c8c6876d00a6392486990cf018a0b8c71c8107003600b471f8271065e503c72284a7093a38f47208607076e45641fb8da3081637740a4808480a7041c01684ab094a391471f8053281d0b8e08a8e2b020e00b474887a10eda0b8c25584a51d4e3912171c7a10eda3a4474981151c561f8c7188119022e00b417185f90c3e38f44c181c30022041c01783311b7619e60c9848d0a9b14fc174c46d1c7d0b8e3d0876d022a38ac0e18107005e00b479c82e31c7e09cc8078e330a7e231a171ce911e72045471581c30fc638c408b81190f421f343b68107005a09cc33c8e330df61c1c1988d9f0d66064c17482e30bae153279cc1151c5600bc3d0876d020e00b472284671d4f38fca07833113051e867488e93022a38ac0e187e31c62018c0488119022e00440178021004e028439a918d0906) (ReplayFast.packedGroup 6 0x14fc2368e3f023f0edc1fe4115831a001471e80531c52008401380a10c6604541568e93023e120c24380d91c824cec6b0810301fa38b43978e351b461d6489a816305c20ada08fc053000a06343198115055a3a4c71481c101220184008918d0c260d2c87941159926274431386ad023d01ce24d8e40800b12cc6d180730bf2001417080531c52004401781151c620b9c71c8e3705c602a40e481bb038204f47228e2d1c56129c1cf811b023a4c54719821b049a429c39782e500f10b8e08a8e31005e009c010801b00a638a400282e71c72004403985f905c612f417080a11c6e159c71a839d0706577c4408e4101aa36ec71993152901159e00887c905c601cc2fc8dbb1c66014c714800505ce38e417090810ace02441c7913c8acf1f2484082bd001650dc3cf44bd85420a9c71a8e330f9236ea08ac2e3000a0b840298e2900c200b48898d8b04b638d471982ab0f9238e40e3811526c60d3c3d18e1e896701cc20184b300a600bc00d807b010e031480d84e30a410b8e0298e2905c6368c2b38e39211212f22b3c073000a014c71482e71c62188c9a144bd85c6368c24180531c52008401380a1097a03641579342897b40ec07e807b1c82122472244b380a6453a171c053268212cc05680b700e617e40298e290022041c03c90e30c2635ac718861705c512ce05b80531c52041c8b1419b80a638a40108027014212f2039c0531c52041c0178073081212cc720843f1b464d040cd80b7015a438c8458668833700bc03984090966390421f8da3086e38ec01e80532682102c7148107033639140e490e30c261cd403b419b89663904039800500a638a401080270142066c71a84bda42e040c71c916905ce38c20cdc02f00e610242598e41087e368c21e8e4700a638a4010802701421f240cd81bb038e38b471c933b20163fac72444b3805e01cc204800505c2014c7148021004e12f472284b31b464d042b380b70376071c0e08e2d1c7238ac9a88e350e12160471945b9807a3e9c89745819b46390c06a840b1b3601e439b87390f46201477a84b90b7246da2b3c02f00e6014c2598da326820354204840b1c52041c90690e2896700bc0398e430812102c0298e29020e020c21d90891c5a38ec0dd85bf21c61d8c40294fb096512f606a802f00e6102420580531c52018400881c90912066c6d18083211238b45279060833700bc03984090816014c7148011020e066c87190910c260004456419b80a64d020a1c3411c6501ce0298e290022041c24184a70942126c7228e3f1c82072404a80d500e6424208bc1631c5901ce71490892682368a002c0531c52004408380050906129c250849b1c8a38fc72081c9012a035485940058036066c0028e4100e6534c6d1407380e638d43e4802f033610242fc80530022390c9a081430c261cd46b58e310c2e391c219807880e700147208021004e028408b810306c24d0a002c02f033610242fc80531c52004406a85671c8a390c3b58da30b02050c9a0842f1c6a1d8430984bd210a1cd47188073000a094a3b5c08300f6059471645819c86014c0a18613268210bc39a875c8acf0354017819b081217e427180531c52004408381c9091242cc048913f1c5638c408d8d6e8337014c205819b0c261cd42c08da30ace38c425e8e3526821d763e480788e0f25547234669887a10dc9a08e47226638ea25ec02d0142045c14f84bc8acf16046d1819b0c261cd43b09085081600442a685671c6a02b408b458183361d8c402840b010610fc21d8e2d1c8238ec72185bf0b0212ca2b3c40b00220c5e18b80748a9b22c418bc0050495066e0298e29033606ec71680831b46050e0298e29020e4d040a1419b80a638a40838146822f014c71480610022041c017811705460a7c150829d1c9238c471c8e33038e024c18b90d301aa39040cd843d1c8e17fc75f9085087e1d846d1934124b5066e20485f9280a04fe3af8ebe822f014c7148011020e00bc01080270142036444092a901b603fc7208da31c5a058c0dd813f1b0e184c04880010e6a38ac039811b023a102c218860b1c8d045604980531c5200440838027005a02840e381151c6a045c718829f033645a495480ff1b4638b40b1845d1b0e12f642d8e490c46097222ec29f069700b48cb419b822a38d408b8e31053e014c71481c701260184008802d0906129c25084a9231a440c7228e3f1c921f34414864b22961bf417086690bf2098a08bc0531c52071c049806100220b9c08b8483094e12a48c68e451c921f348a5411780a638a4173821b022a38d40e3809300c200440838021004e028418b87890f96434c13783630cb63924151844501b2368c07f8e2d02c61e0208ac0531c52071c04980610022041c08a8e2b022e38fc1a58e3105ce0c5c3e590d306c649c4242848f0df638b47208e4503363fda1a5c1151c56047408d80531c52071c030802d1ade0d2c06b8483094e12a413193631c8a392417087cf22950d2e08a8e2b023604746b781171c7e024c017802d08120d2c205849108ba39241709334822f0454715811d0236024c017802d0942045c7188d6f08120d2c205814b08bb014c71481c70022041ca02875b0ec2184c86a87cf0e6a0d8c9388e2d0106368c22e826f000a01d222ec6fb0cb64b84724411780a638a408382e722ee1dfc3099404822b)) (q (ReplayFast.packedGroup 6 0x433c0428e2b023a046c0028e3d07f61b4420f83c8897b0b9416882a51c66024c008829f1c6a1f240298e2900c20aac71c81c721a642ec083801b212205040ad8da3228202221a9c0851c56001471e853f0ab6224471f42d185ca0a7c71a87c900a638a41558e39038e0a94719809305a10b9609f8e45010a38ac08e811b00a638a40088107005a05241728e4913a6068413182e12166071c9778e3885cb0b940028e3d00a638a4083802d06a6368c20c8bb10bf20fec3f3861304b60b84a028fba86a70214715811d000a38f4029802f00360084013802d04b609744eb860d1c8e0d4c31f8e3487931acc3068e4685cb04fc722814900a638a401080270142390493a849d1c5a03640dd80fd1b46058c09f8e45010a38ac0028e3d00a638a4008810721221f9404a84131c7e38ec2ad84648293008401380a101b6035406c849d1c8104fe016813f1c620b94155919702910f1e9f690f6829304fc71882e50556014c71481c9010a38ac0088107029242cc04982e9a59638ca0a4c02d02910b9609f8e31005a0b9417487c91c6a0a7c0a4c149078717e412e42e99c720ba40028e3d020e014c71482e511961d8c3f590bb027e38c40e480851c56046c0308011005a42cc94f800d1c660ff415285f925ba098a174c0051c7a041c0298e2905ca232c3b187eb217604fc71881c900c2004417490b3253e0f1a174c0851c5604743e48e35053e39fc2fc814885cb04fc71882e100a600142ba80851c5604740168fbf04bd04fe0298e29027e0b9c1e18e38827f0b9471a80051c7a0ba47248607027e014c71481c90022041c0a4913f21650f0e1e18e2d05ca38d40028e3d05d23924303813f0aea021471580531c520044083801b0042009c05082e11c6e0e7498a838b1c6654dc04983c901b6035407280d91c82368c25f80868793072440d909087870b9471a80051c7a0ba47248607027e014c71480a107920f0c0a482e105ce48cc71c413f80a638a4083829d054238cc71c82e7027e232a1e4c085033238aa1e1c0051c7a0ba4724860705ca38d40298e29002247bc71c8e37073a4102174c2e51c6a014c71481c9010a38ac008810701420a8c74981a121660ba417082e71c5a38e41d08199070506860428e2b005e00b404980951c66068471f42e985ca38d41518e9300a638a40e48011020e424485981631c4a0b841738da3078638e2172c0531c52072400881070f920b946d180831c5a0f2472482e908bb3ffc84842e9805a024c71982e91d6d0f263e480531c5207240028e3d00220d2e303811485d3021471580531c52041c19783411c720b9c465919f24e10b963e480531c5207240028e3d010a38ac008802f005a04543038e4905ca024c04a8e331c7e0aa40d0c4a504e2068423642e580a638a400881c9020e4d048484115a502289c1fe4085800a38f40298e2900c2004404881c1022a38c41a58e3505d21f242fc80851c8a124c3a787eb286902161a582e90792392408a8053031a324c0028e3d010a12342438e3f1c8225248a840858792392422e8e390e16009c1a58e35010a00840508053031a00bc00d82e505c20e34aef948085cb02440298e2903820d2c71a87c905c911761a5845d1c690d2e1e48e4900a638a404880051c7a0044010802701420a8c749834b01b24aa407f81031b4638b47208163090e424a1a5c3c91c92014c71481c10122001471e80610022120c252849f0e9e38fc72087eb06950ba61e48e4900a638a40e08091000a38f403080111c6a1f2425e874f0fd60ba4252849f1c7e39041a5c3b723a20fd2174c0531c5202841e48e491c6a02141a581151c620b9c71c90491c8a009c01080d90f920704008809100c212f43a7882b005e264c37d85870a7e152c17444bd80a638a408a8e3106960b9c71c8e35010a0f2472480051c7a008401380a10906124c06c92031c890d2e71a8085022a38c40028e3d00a638a401080270142117471c834b0906121c45e80d92676368c43c8e2c869738d43e4834a88bb02143e481151c62014c714888d000a38f40298e290042009c0508483090e036472080fd2676368c8648e2c810b1f241e48e49022a38c40298e290382001471e8011020e00bc06b82af055238e471982e70662021433c834a8793045471880531c5207040028e3d0022181c24a83c90ace38d43e4845d05ce12f471c45678792001471e81151c62181c0298e29053a4d9471943c9800a38f408a8e310c0e014c71481070042009c05085670792036c06a87c9029203647208e3505ce127424c8e391c6e391471f839d23d2222a1e4c0051c7a125408a8e310c0e014c71481c10122018400891030e9e42143f583c888bb001422e8e3c8acf001471e8495022a38c430380531c5207040488011020e0b848598149800a38f40298e29020e008401380a101b6035406c8e41093a126472292731c7d0456016811502921f243ee8e348293063408a8149005a052c1a54149800a38f4029802d092a3924156814904c50456016811509670aac171d19104b5045608a8e4705c603543e4861485c717e471c81151c8e184417180051c7a392422ec4950697014c714809103820b96083801121650b8e0028e3d1c9212540298e29038202440308011020e00bc01682e108ba38d43e4825b1b161d1c3a780d71c661da43f583310326) (q (ReplayFast.packedGroup 6 0x97410e82251c5e4cdc71944bd8392072c9904463828a391424480d526d638bc01d846309521194723843100ea1ce440284b90b66390a232c46104d5118e1e480a127e9051605084a7028a0a7c1e493f4828b390c2178e350a2e3fd471493410eba1cbc3ac825f04ba0b841558145038e38e222ec0a1079245a21eec4291c850f2683b80ff1c5a040c72083619c6e0b8417f82f91c521f7c71c419b818645cc71787370f461cbc3c2800506c238e41e48e2905fe217c0cd81bd1c590f26397878506c238e406191731c5e1cdc3d18759038e47f40cdc0db0186066c1318fc1261638cc99d8ee71c590d8606191731c5e036c05082f904c63f0410a91c11c650d6601d80db00e90d4e002815b268243ac71b42e585161f2400280a121ca43a403c854d02b64d04171c2e102b10b463e484b880df38ec01e842f095a01bc7d38e3f05a2115497c42d18e721cbc3ac842f09424be49208e3b10e2391428b8e2926820b44871940b26550b460e085b91c550ade71481c721390a76721841d21563ec471c82ff1c524d040e388fa852710742148e3d1c76126c92040e981d238c2056ce39071e44aa055c0e51c5a4a3c11f87c91c6a035472080a100de06dc4408e3d083e036c03483611c9217f48c080e51c5a209c319800502b20a4c3b786d50a3a3f54356862714d102a69a08e29047e1f2471a80d51c82028403781b7110238f420f80ad015202ac14e8e45230201ac7188601258e4aec1fb429da68238a411f87c91c6a035472080a100de06dc4408e3d083e02b414e81a107f601ac3008e30853b107c3f387eb0c261ce4398800300ed0a4e3e48e3501ca48fc71641b79b461f2471a82a3053e0a747248e311c6617fc39e87830fd606dc71e841f26b906de6d187c91c6a0a7c71882a31c9217fc14e8e330e7a1dfc41287cd054238e40728e2d036e4a3c09fc0050142056428b82e11c8a1bf48a5888f212e0cbc29f813e836f38a49a087c91c6a0a7c71882a11c720a8c72485ff015206da0d0c0a101b60354720823f0f9238d41b08e491102036471e8499023a0edc71f419b80be3f044c38e331c5e024c149803b2159052614f82e2823f1e1432b80a10556047c719864b029238f430b94191c5e4c6c71a825d005211844408e40823f12449b890a30bf2185c08f8e3c82930aac1db90a30f0a12443258149263638bc6f89172829312443ed83b7112214fc8518e351be2192c15587590f0a0014050917320ee09747178309042a38a41378e87065e0b0c7e983a11c564a947164147a14623aa09fcfd31c55047620f9318820f0284035893d1c661cdc3d1872f0fe2017c11f80d922d20ab41558e351c9238e43e4849124fe08a41ac88fc81db06fc9ad40858b6a0e440f8405382060d82008ce2d1b46014c008874880a70084050805305464602010c00500520064015809d047e38fc723848d1c7a183c21e941c802300440b180ad016e0014050806b00da38c471e88792192123401c82e11c7238fc03c8fe10e161cd41c78021071a1ddc9958e2b065e4ce42d5808480a738b46d18e350022120c05080d900a638c40768e39020e212494482e11c5a0e446d18011016e120c05085a9023a1b5429f84df265638ac896906b0eb61d843b487cf032646cc19782711c65041e6d1801102c60ada076ce2d1b46014c71880110e1603b4083811d9b9238fc2468e3d0c463fd412e410781421c2c008932b1c5602141979191071903b6050928880a70044050887921920b8471c870b1fc20e341978053265638ac9448085816e3b9429f83dd0281014e38584830142036419f80211c7e123471e850f0c3e480a010cd091b91004615682af1c62432471c4005805e001471e80851c5600442418493091a391471f855b08d900460428e2b00a638a400881070042009c050813f1c8a03b40a38e49034212ac06c811d1c824cec8cd80fd1c5a38d46d1816303d5047608e81491c5904760028e3d023a38c48e880270042051c724813f1c8a34bc71a80831b4625bc300867b1c8d052607681471c92068409f8e450292014c7148011020e06ec22e4147827e39140768149010a38ac0028e3d00a638a400881070036008401380a1028e38d48cd8e41033638b40dd8d631b464aa407d84a3214a38fc0ad80952121066e076813f1c8a00840a38e3500a638a408e8e31029200440028e3d0c0e47bc71c8027269a0e845614147800a38f408e8e310c0e04fc72280ed0292014c71480110042009c08a81bb1c5a020c93a8da322b63902076c11d1c62001471e80531c52004416880ed05ca392430391ef1c720a841538e351c66407439e8e410f061fac9af8e211c7e119471d40ed81ae0474718813f1c8a001471e80531c52041c05480d50f92390471a819b05460a740a38e491c661d8430380ec85cb047471880531c52004408382af055238e471981c705ce45fa168c11d1c6204fc72280851c56014c7148011020e156c71f809505a20b9472482af1c72071c8b042e585a20214715813f1c8a156c71f853f023a38c40028e3d00a638a4008860723de118c71c864b054e38ca168c0d7027e39140298e29020e02a406a87c91c8238d40cd82a3053a051c7248e330eb61fcc1a9411d897a38b40418da305a217e40298e2900c20b9414f8e350f9200441528e3301260aac71c81c721a6) (ReplayFast.packedGroup 6 0xcc06183af07720f040ed8e3b1c7e102c65541ef80f6391c0a985fd1c7a17fc71885f903de030c461825c83df01ec72381530bf217f471e81cf1c82122c06a85ff1c624dc47198295047e020c71680a103b6102c21d8e3b1c8616fc25c83b3100612843d19169239a38d20edc087262e3e4a0e7c0fd2055054e0e781db1c823fe472181ef02a63a24717415383b639040e78e3d092a01ec7238ff91c7610441d883f70fd242140a981ef1c6203f403380a1202a38d40fc873d1c6507e625f917083df07bc47c8153039e38f424a807b1c8e076c7208ff91c7610441d883f70fd603f4032823f010638b405093711c660a540fc93310e9e1f248c58e3483f34dc471990771f6238d47178279157107be0e7807b1c8e195c11f8067000a18ac0f7804d043a00cc2f38dac83df195c03d81cf0c56054c0ed8e4101fa019c05081ef097e24f20f7c07b1c8e076c7208ff91f0a054c07e823f0142462c4a5415383b6390403d8e47039e38f47fc8e3b0822390c24a83b107ee1f9c41280fd010638b4045815b02a639140df85b50b0a1bf471c8e372462147a0edce43039e38f403d8e47082e035424a80831c5a421c7ce41cf839e076c71a80831c5a129c722849b1c8216dc0f785d1167107be2508e3f09363904062807b1c8e100480088d71f0a4d1c58941db839e126c0f741cf80f6391c11f80a103b638c40e78e3501f645a20e7c1db1c6207e40e78e4503de03f421f808b02b6054a0f7c07b2aa1073e03d8e47047e073c0418e2d03de12cc71c41ef892e1bf47eb86670fe21e6a0edc07b1c8e08fc0e780831c5a076c72281bf04be38e419f8e350f9207bc7eb433f83b6391412f8e390dfa125c03d8e47047e073c03380a101f645c4719873d0f061f44333425f892e01ec723823f010638b405091471c6a0a8495441db80f6391c11f81cf010638b40ed80b7037a06e471c91291c55076e03d8e47047e073c0418e2d03b638d43e481ef1fae073471c8e29222e122c7208e43087e1daa0f7c06300f6391c11f8067000a1e7c3cd90e924fe0934a118e3f042a38bc1e0804d0065076e03d8e47047e073c03380a101f645c49548e3305421cf471c877f0f9a20940ed82e71c6e38a40bd813e83b71cf43bf87cd0ef61fcc07d8005014207bc12f909703b60d8a12fc73d0ef6435410d8351223a09ba0f7c00501421df41af81db9c560cbc7e9853f0ab638fc2489189112907360418e2d000a3f5c71c8e3702f643aa0a5c28b090e105c30091d70ffe433c874921081d303a40418e2d037601ec72387c9085a052c242911882970a2c031912481d3020c71681bb0516018c3e4807b1c8e02cc721842d02ca293c8eb407b81d239040f78e290296392403d8e3d0882183c6fd92f90062073471f8dc51c8a38c42158e4280f701ec71a8e6301d2390406a80831c5a07bc7148e43090e06ec0b2841503b6003447d414b80f638d473180e91c8203540418e2d03de38a40dd80610916052c71e8e4302ca293c7ce41db82ca10542c0414b81d23904245865700f638d473180d5010638b40f78e290376110471b814b1c62076c0498095012238cc71f8e2b25f217e489f91ef1c72384417083c683b711040f78e2903b639143b58e4283b703a472080d5091607bc714806100f638d473180831c5a06ec3a7882b0cae38dc0a58e310b6e0f7c03d8e3501d239040f78e29010638b420d8e42829703a47208617255a40bc23083c518fe097a03dc0831c5a4aac0a5807b1c91052e0748e41010638b405084450c1a38f46d58e3e80f7497c71d80fb010638b495580e91c820cfc6c98e430b7e10840a58e3d00f6174c580414b81d239047218421091603540418e2d03de38a40dd83f11b560ec40ed814b0a3d0cfe92f8e3b01d239040418e2d088238f425a8dab1c8a18f471f414b9c7e128c0e740e9a2f2052c31991371c9207bc22480fd1b26021c00f92ad01d1052e73187c90c6644dc724844903de38a40418e2d01fa364c0a98e45092e06ec71e9005003a013c6b98e3b1c420ec471883fd0bf2052c4dd41ef83de390422480fd208d07be0418e2d000a02840f781bf037a06e47228e391c56145c28c8e3d1b5638fc251855b08da3f4c19f940c83df020c71680a103de38d492f80fb25561494306840d1c92391425185171c8618f491c90011c5d14960418e2d1c7e36ac2928e3c881b15d40f78e3524be38ec0418587095a10342208e430ba61084580440d891207bc71a925f1c76161c06a8e3d081a0ec43f083f48c1b129415192a88a4b38fc0418e2d03de38d407d852483df001405081ef1c7a38dc220817b1efe056404480c50a260bdc00f860a83df07bc71d804f088e38dc0bd80888b0f020c71685bf1c8507be1d8840d010638b424380d51c8616fc71b80831c5a00140bd90eb1c720fd41c887e70eee07ba2c0c1bb03b50e8e243840d23b50c5e0418e2d090e12ac72291d10b6e475a171ce3d018a38c41718e2f0b0239248ad863f1b46391c3a083a301150b8e145806501aa120c8b28e49094a12ac71f8e45012a0edc8e890a1000a02840df81c91c5a38a40418da311d61fa43f590850e7201e418b815b05c51606159924d23c5159e1598e49094a38fc2558e4523a20edc04a806501aa120c10e82251c5e38cc14490a1097a46922a5ce350f9212a42508e491c7e)))) (q (q (ReplayFast.packedGroup 6 0x2b60568e36817701ac02982b3009a368c05080bb1c8e08fc21880d9019e152c71e863f1c92159c25584a504c6391471f82e1097a49ac18688eb00061fac39c80a8819f391c02984ad0566033c71e86230d1d033e2fc8483009a368c21880530f92028431f8e49095612947228e3f22b21fa486787eb0f461ffc39c91d720c201e42d58e2d02b6084c1c78ef5108d02ee05d8e3d019e17e43088e4901ab03540268da3015200d401d90ed1c5d03560268da30e5e428c3c640cf817638f402982b3009a368c05091731c5e00ec05487370f46489c12e856727e902ee30b84650c2e028425493f4815b220c0e48e2880a7014c71a40ab86c238b2054c419246901ee97e8e2c80ef12442128d4e80e710e471d8e43081601346d184790175014e02986891c8d014e0268da3047e014c2fc80771c6211749b5814b1c5e00ec0398e3d0bfa107c7248075094a1cbc0a38e3e80e70a7c0268da308c601ca03bc053047e02842ff86011c9238f4151847e80a7014c47b805300da01ac03486331f0e01dc369831500f601a471480cf009a368c07488a280f71b4c036806b0c663e1c03483150c5638f40268da3117e078203bce3700a601dc036806b0c6618ac06780a126060e749f7838a80ef01346d1806b1c6201a40548e39052e0ada029c0531c9208fc319804d1b46028408b80771c6218ac03d917101b238cc0db82a10e7a38e43bf90a70f9a209439780ab009a09446d14077822e014c724823f0c6601346d18005014245a424184071c7a274420f80d51c82126424e8ca71c7e39141db811d0fd61ce405690791c5e00ec09f80770152056c0ac40ad809a368c1db811d0fce1f3404a841f053e0b8425e871b01ca02a47168309015a410206ac04d1b46107c11f800501aa04fc7179079043a1b4c9468e3b074600f43f587392469045e11f804d1b46028408b8e3108ba0a7c9b58e2f029604fc71e888108c639020a5c04d1b46001407280a9049238b209fc04d1b46107c01d848322f9045e0298e49047e01346d180a1053201ec8b880d91c6606dc150873d1c721dfc85387cd104a1cbc08b8e3d092a020a08bc04d1b464de40268da3015701e40ad813f268101ee14c823f009a368c05080d7090601ec0418e3d1102129c2508e411c8a38fc21890c10afa07140e5821b1c5638e471983412696085c7174083883e1c5a03dc04d1b46001405080a9034202ac3f4815b210a483c0ac4053847e01346d180a100a60a8c72080d901aa120c25484a5095638f471f8e4522b202543f490cf210a01ec93c803b1c5e4dac71893590e7a38e4719934b06820cf4812407b814208fc0298e41009a368c2528e3f095238f48ac87eb0e721fa484290cf012a12ac722848308620354151867500f638c43108083246903a69b08116810701346d18005000600f401d8e3b1c5e41e410e928d05c20c1c687407b809a368c00280a126b2093c03c8e3905c24bf41c583a11c590136050806700f6391c11f81531c92020c074804d1c6a0a8c33680d8809b03a404185f9009a38f40a98e4900f6391c11f80670142052c720849f1ff2036471d82ad055210441d88e311c6647d439e414b81d2020c2fc804d1c7a054c724807b1c8e08fc03380a1090e105c0de82ad01b2129418b8e3f0ffe0edc6f040e9810601ec72380fb1c6a03f4720804d1c7a105c24385f90b0e421c8eb4083809a38f403d8e4701d238c404180fb01fa38d472085870295020e0268e3d00f6391c0748e310c02054c724823f010638b403380a1037a38d402982a30c1a390406c8e3f090e105c25583b70d1a39120dece31009a054c724807b1c8e08fc03380a1037a036424f82e31c8106f603d8e47009a38f430081531c92020c71682a9055e38cc71c81cf0e7903a60a98e4900f6391c11f80831c5a019c05082ad14464dc448c9173266238cc00e8e2f01d20364852808702b6102c0418e2d02a6392424f8e41095639142db80d50906024c0268e3d00ca12e48a2880105121ddc71a81f1071e2b0a074c093009a38f403280db01f603f471a8e41051209e4243906e809b054c72481bd01d2013471781cd1c62230c48c41cd82a639242228e35037a03f4720804d1c5e020c71681ef10061e8c7eb8e390ffe43a407480c30f9212a4050828b042e473415e824b1c660e3c17092df206611f41c18409067a5912026c0e902a639242228e35037a03f472080c30f92020c716804d22e638c4031828b03de200c3d181cd1c5206ec81d92f9011238fc0ad8485149d07be074807b1c8e054c72484451c6a06f407e8e410f9212a40418e2d03de1024205903b20c24382074c07b1c8e054c72484451c6a06f407e8e410f9208fc03380050bf2188c718828b01d21e7c3d290e9100a093410a82171c5e01340fcc03303df0ee41e08e3b1c7e108c4f740e982a639242228e350c4638c40de80fd1c82020c71681cd1c52390c2df80e8837b054c72484451c6a12a403d8e47047e020c71680670142036414382ad05520abc7188e331c72086c0de85f9049a073e874879f1fad06f60418e2d02a639241578e39037a0aa47198093088a38d41568e3100c60a1c3e481cf1c823f5c3cf879b21d220d48bb848905ce43820a9c07b1c8e08fc033800502a617e42ff85fd1c6238f49b88e33039e390406a848b03de38bc026821d22e6) (q (ReplayFast.packedGroup 6 0x28489b823f01b20abc05d407380e60392067c1bb1c5901ce0398e3f012a39240128e3d09360084029806b1c620a2c0268da30f92017c05085ff1fd638e405d874d24fe42dc1aa879b045102ee71c8085838e072c87040739c9200840128e3d00a601ac718828b009a368c3e480731c72021497c840b087a391c15b8c970a2e072c7224085804a38f42fc840300d602840128e3d00da42f402982b31c9201cc1588e390782027424d80211c620a2c0268da30f92001480d91ef1c52144c28b822b1c86391438a8033039600d40428e470866325a042c0731c72009471e802100a61f240358e31051647bc71485171c8a1bf40e585130782126c0268da300be182c04189032159020e00280a102b6056417b8e3680e7009471e849b004201b40268da300a601ac71880a1265a3fac7198e47087a4be42fc8e570e7a38ec853803d0e5e0f74458402180e60084720407381063914029806b1c620a2c3e4804d1b4601cc15b8e39004a38f4036848b090a392471f809d201500869a180831c8a014c0358e3105161f240268da300e60adc71c80251c7a01b4010900a8107014c0358e3105161f240268da300e60adc71c80251c7a01b40508489092e123c7208e491c7e0abc85e4073804a38f4036804d1b46014c0358e31000a0284039815905c2144c28b8e431c8a122424b848f1c82392471f913700420f0485e8433055238cc8bb90a70e5e22c493780351c7625042bd8ffa80e702dc0128e3d009a368c029806b1c621f240ad85171c86391424484971c82392489b802108661dcc1728e390eea38dc0bc80851c59009603980b7004901ce0358e3100e639040348053051601346d187c9209e1c5a03bc2e1000a02840ad813d25e901a63038082804b009403480bb091a01dc71f40bb80e63904029806b1c620a2c3e481150696020e30091371c9101de0398e41009a368c05090bd209e01cc720805300d638c4145804d1b461f247608e49226e0aa43008e330e7a1e0c85387eb0e5e0fe400388b0804b01cc72083f100a601ac718828b009a368c3e48e29004a17e403b8e49226e18cc11f841f0106124c72280bb1c72402c74d8dcc81770b9c624877f214e184c3979405000622c203bc05300d638c414587c900ed0096029806b1c620a2c3e480251c9201de24a834a804b38a40398e4100a601ac718828b009a368c3e480a1226e180420f88f912de435c8638e3f1c8a00440128e330e7a429c397934100f1009665a80252c5501ce0358e31009a368c029828b090e1f2420c87170c02391c8ad867b1c9101ae02987c9009a368c02f80bb050e0ab415282ab1c9238cc71c8093019e3904245806b1c7a10640748e2f043a216403985f90cce198c37e864b1c8a38fc99289ad044e38ea039c04d1b46014c3e480bb050e0ab472482a51c66033c720806b1c7a10640748e2f0916024c14e8e3680d701ac0678e4101760a9471982ad1c92035c02987c9009a368c03989550c2e38ec97c80771c7d01ce05d82ad00a6033ca95406b81760ab47248053019e390424582a51c66024c1558e39050e032403587c9009a368c20580e91c5e087406a8e3d00e6391c0838e4508060512083c04d1b46017c00281cb145a20d401a87fb03f10356205848b0f9201346d180d50bf23ec408b821d006a0902039c04d1b46185c03981451c89033e05d8053019e0a1c1568e49054a38cc1558e39020e102c06b87c9009a368c002811d023e1cbc3cd80791fae38dc716885f2681047e04987c9009a368c02f80a10f0a1f6c3f88835254219940e581c31c5a1bec1ae8e451c56172c2d4826f1b9214fc00994011c7d047614382ad1c920a9471982ab1c72041c0268da3092a124424b8e3d1c7e391421e84371c8e38ec937872f243a502c7154107809a368c3e4840b0126017c002864b1c7e395c71d803d00ea1cbc39b87a31fae38dc716885f1c52071c41a849521e903a601d80750e6e1e8c99740cf81760a9471982ad1c92014c3e4804d1b46033c72380e91c5e46e4997864b0f3e38fc8728e5724de38ea074c0bb019e391c06b80e920ea119a074c21d00a601346d180bb054a38cc1568e49050e035c064806b000a38fc325810724de38ec02d8033077238f420f8b06819f02ec1528e33055a392402980e91c7a185c92592f9078a38fc32580cf1f6231fc8178e36819f033c71940e981d2047472b8e3e823b02ec1528e33055a39240748495055638e402987c9009a368c02f811d057638ba08ec21d264903a60268da31c76104c07480bb054a38cc029811d1f624cf4717411d809a368c71d8413007a02ec1568e49092a0a947198093055638e414380530f9201346d18117a4f6255a074c0bb055a392424a82a500a61f240268da30bf209540748e3f1cae38ec01e83b1082649da074ce491c6601346d1864b160e104c71d9325019f38bc13c8aba817701ac05080bb1c8242f471f80e9019e38f2074c0bb1c8201ac050849b01b200ac11f8e470c2e10f492540cf8176390403580a1019e391424e80d9047e03963438e46819f01346d1904f091a025405d8e4100d6014c3e4804d1b46033c72391371c920a3c072871b12ae17e401d91731c5d03960268da3000a028425e81cb039238e4714811f02b21cbc80340cf891a014c3e4804d1b46028411f80d9093e39242fe828f21ae) (ReplayFast.packedGroup 6 0x2f40268da3000a143c039805b0b7238ea02dc05b077200cc28a822080e700840038e29037638b499d804d019a368a037c021000e38a40dd8e2d2676036c0268da3019a01e2034c0251c6a001c714804d120a368a02ec0071c52008406d804d1b46024c04880af1c6638ac06f8780804b003c0038e290042036c0268da301fe38b40dd87811c6e0b841ce8013012602448bd4013800e38a401080ff1c5a06ec06d804d1b46017c779400f8042036c0268da300be001c7148e39038e009486990e92176004c71882e700ba003ca024013802601346d18069007638bc035c21d0042030c12d40698026001c7148e39038e01346d1805f0042036c01288350e5e00f471d80c3000a028485692fd1c5a4cec4d280691c5d00f60268da3007a008406d804d1b46001405080bb00e24cec03d40258026001c7148e39004a38c417388d4804b477c009ce39002600947184069809a368c01080db018a01d484c8068804b009404a8e3f012638cc9368020804b001c71481c70042036c0268da300be20d4397877100d6009405d8e3a80d7001c71481c7004201346d18e412676040c7168e3507223f9a012c0071c52071c0268da300be008406d88350e5e031405f80bd000a12b401281051c6e0bd418080531c5e00ec84c895700d338f4218870680a708749464025804201346d180ff0155004e0038e291c72071c01080db009a368ca35804d1b464d04003c021009a368c00380ff1c5a004c0b78e42802700940098e30804b1e740038021009a368c0098e3107921b4401240138042001c0818e41002638f472185171c8a01342bf40138026428c0108007020639040268da30832121c9ae83fb1c9218049ba40258026428c010800702063904061804d1b460f242fc94110a2638f4921915280271cbc010800701fe38b40818e4101b601346d18e43085e4b4a003c021009a368c71a80071c7a144c28d85171c863914009872f0ff64b9c72380251c82122421785b305a1009601080db017e02f40268da3000a0404716816f00f244ec03882931c5e00d420290628027390c71a80251c620a2c0268da30042036c029842f0866390499d8e47002638b4149877702de17e46b54053800e38f428b8e451c8601346d18e35004a38c401080db05ca1dd43ff80131c8212242d984b8802720840038e3d0a2e39147218e35004a38c4145804d1b46008406d805f020238b40b781bf0b6a03b40f88e3f1c6e0e3c1c88e3905f611f437d87210b05001e71a80251c620a2c003872f2146429c029806b00d2093400983f880d7001c39790a300a638d40128e310516013401090a7000a3904082848707ea004c12582e1235638da029c04d20a1001e0268da30042036c00280a1000e05640ad907d00f1001e0268da31c6a0094718802101b602fc05e800505c21b540038e450a22390c20e835900ea01e4717803d010608849468e3a800f0a2c0268da30042124c02981bf1c5a4cec8e880a90a9a001c928878280a7008406d804d1b46017c08a80691c8210640294025800a0284012879d02b1014e8fc80010151009601080c302a2009471e85130a365042012c15102b6008406d80c3009a368c012872f227646ea012c15102b638d401080db018601346d18005214638dc42f905d134a04144758e2f1c7e44ec0cd85f91de24552010c0530f92009471e802101aa01ac25380ad1c8901ae0398e41004a38f4036804d1b46014c0358e310f9202840428e39265a38cc03785f90e7a429c3978e4306a647ea037c0851c7203540398e410042009471e806d009a368c02987c90142039471481c1039238ac72280992016390c9a08e49085e3fac03c8e47248201ba072c0731c8200840128e3d00d638c4029804d1b46145c7218e45085e16cc17287ff05a1021606a8025010a38f206ac0731c8200840128e3d00da014c0358e31051601346d187c9000a02840728e330136035471d803d084a02ec4ab872f0e6e025400590a710421e8c71f824b09420b8499680d91c720aa41738e491c6e38a46e0815923560d5497940d581ca38cc04d80731c8200840128e3d00da014c0358e31051601346d187c900be02841dc80d521a6025471f84a1265a036471c82a91c9203bc0128e3d012a38fc250806b1c62490447c85ff1c8d03560728e33013601cc72080251c7a01b402980a101aa03a4204932d01b238e415480ee81d343a40268da300be014c3e4802100d638c414580251c7a128471f80950e8e1da42538e4526b61e6c15e838f01ae039471980a1020e38e407486fb07164afc170832f0682092c715800f0232064a074c05300d638c414587c9009a368c02f8021004a38f42508e3f012a1d3c41580731c82129c0748e44820f014c0358e3105161f240268da300be00840128e3d094238fc04a874f1056129c72280731c8212a472486fd01d34d5472140e580e6390401080251c7a014c0358e31051601346d187c900be0284049821b1b764d8c86985f90f1620a487280bb1c760ee406a92f92836102471f8e4901ae192c727826f0cca0e3c1a891eb1c7103560268da300a601ac718840b05c902ee01e8425246901ce01080251c7a01b4029806b1c620a2c0268da30f92017c050849b00e644dc11f80d9055238cc04980bb21a636ec87285f924de3fec71d40bb80e6009471e806d0936))) (q (ReplayFast.packedGroup 6 0x346c29041498b9a3ff42e741478ade596a0a2c2d724a5050e29181110aed01c62ec80708283135c96a850500b20fa401783bf0772147429181dd02ea05646d793e8827f1f4c175411f8d76444208ec59d2a81046643d87bb1231045e37788551112515c3ea85b50729041643686f9107e1ec40824107846e20ec3d481059e5617c207fc35128ae4b0442e887f0b6203fa081c539258103fe3ec8a7281df25a444b889d0f521efc3ec90ff14e6500c5c940ed8ade529a074d03507510396806832481bf06ec0f640db85920b4a06acd2d0b4e34c2067c6750e1902fe31a86b921b502e605c80bf1625027e04f827b120d0336155921e817f4da405c83d1160502ee02c921481733ab49b440b789f21b7a05ac31b221502b68ee8710815705d489385a702b102a662981e7188902861a7835b191d02662379156810b21ac34c85ee8107126c28f407b8ca24e3c19a40798b1e27aa03bc52b253501d60ef906c80e70534166949680e30f642f740699656017e034805f230901be9d385f280d7179c202862680bf017c034c6b71669017e33586b91aba1ae435d8c1f0b2648ec1c089cd139e1ad4028405d952229fa004c0091cd6396c13c8e6480b707647e94053859a3292026ce231c4e1bf4705403d94f6109470c403b831a0cc42b28457237d00d61338edc804b21a41ad818d259a2172010c6f305a9007e35786a70621005e00b88dc80230abc9a7400f80ce215a004c0091e8609f4785400984fe09ec780400783ae3232002d1bd003e5422001c00905c2004471880071c52000c010800520f238bc81088c4800b002417080111c62001c714804d1b46003c7168163000602e401080db1c6a04141478289000a39247198e3d226e3f0464f85f91c7e3a8c8aa4009802238c40038e29009a368c0078e2d02c6000c01080db001238d4082828f05120a340028e491c6638e471e9137044a107c03c93130e5e470c7154009802238c400180071c5200840048e39004a38cc8108e2f043a0522012c0091c72004471880071c5201346d1800f1c5a058c01080db044a4c4c7159199006a00ec11d8e2e801300840818e41002238c40038e29009a368c0078e2d02c6000c05c80b501b60a6c3a28e4900e21cbc00494608023004471b4013830a0c8a008c0071c5201346d1800f1c5a058c01080db002238bc89d8739100a000c1488e33052e38e414c8e49017e253c720828b1c6a02e43418e47206610c483084b91c8a16ac9818ee505e62d72008c003052238cc01080c32529003e001802101fe38d41468e39051238cc1478e49051638c405c804d1b46003c974872e801f008407f8e35000a38f4001828d1c720a2c718909925890016001828d1c720a24719828f1c920a2c71891911fb1000e003802101b601346d180050026000c99d8489091600947228e491c620adc71b8f411c71000e002804d00a60084082800f1c7e38b40088e3d000e38a46d1805b1c62000c3978759214e131c97c85f923960502007c0071c520134248848f001d000e716805b1c62001c714804d1b46058c0298021020a004c00280111c7a036c038803d000638ec7fd85f9088635aa02dc0130042030c8dd80071c5201346d1816300a638d4009802101b6030c050913b0e5e1cdc3c287a31baa38cc773805f1c71014e0098005016e001c714802101b6030c0268da30142040c07f885b1c8238b47248489004a058c7228e311c6e4c0ca358e388027001417080131c6202dc0038e290042036c0268da326821e02009c2e1016e001c714802101b601346d180131c5e009499d8e2d02c650a489d4025802238f40268da30912122c7228e490c460512009c0210186004471e94191c8e0874003804d1b4609743118e490916390499d8e432682061421984c7140d00460038e290042013424384950926390499d800f9c9200447224005804a38c400780071c5201346d1800502b6058c71b8e2d05f24762002c0071c520174067805d00de1cdc3d1872f2146001c71481c11c56003c0128e3100b6004c71a806906060c2c0358e3d000a38bc174802101b64cba002c0212676030c05f80bd000a08740298e3b07860e8a035c0212676001c71481c91c8a01346d181450a1e35ba034c02100ba01bc3978785000e38a40e08e2b001e0094718805b002638d406d80c3009a368c05080691c66017c9624069840a4c5202fc2192381017600780251c62016c0038e290042036c0268da300be42b4001803b1b0e38bc170806a80b7024c0488e33259638aa012c00f000e38a40268da300e61cd43bb8e37004a0e3c1cf8e2d03763f9a012c04d1b46028402d8e2f042e008406d80c3001e01cc39790a704960b840348785004a38d48e08e33049a001c714805d262a36740e08e2a80d3001c714805b1c5e085c039872f214e092c71b800f0042036c0268da300be058c03b8e2d106a0e7c034407380b638bc0268da30076001c01080db268201c202dc007009a368c9a0805a80d3024c048800b1c6638ac06f824a80b7008406d80251c6a016c1c787330042036c0268da300e201bc000806880b7009471a800f000e38a401080c3009a368c050805d00d207040e481bb1c563914716933b00de1cbc853805b1c7a456c7248fe10e160b841c491770285016e01080071c5206ec716933b039239140e08e2b017e) (q (ReplayFast.packedGroup 6 0x178405b839d2a6d02de22d841f27f9026604c8afa813b18d45824099883e026466a8cc519b603cc2b9886b10ee203466c865d0c6a335c3188cd30a5602da04cc42d0ada10ec04c8ccd08b6176c96b82671715026604e93ef0aea133c2b6841f0132116c218854f103a21449ce8b9481334fbc2ba856d083e33d404c863119c50276267841f013a085467a8cf30bb6116c2b692d729da441c19985fb1fc9085620f84310429027626783d90ada107c21e845b0bb633f49ef809d0aea20e441f86570e1a205c42586b52c22194c1998806887b107c7928cf0813b116c04e443b8ada10b420f8cc919da133c675845b220e3fa42ba93ef19d21ae42f091e5292110b662a8c5918a2313c1ec857318ae116c689842d29d910e6b2f83d908b633f4b23809c8863176c22d84cf07b215cc9b9865d220e517c36c91e4885b195c8c289c28857107c436883f2cbe3b0a212c1a12309107e37886ef083e33da0b9cccf02e633b2210c23714cd107e2109607083d108e00b858d275e06842c6870c88431bcc3788cd8883f1bd43788c56883732bc0da403984ae162a00bc0170072375c4714419824a3cea208c41125d9105e09e81cb27051046417880b2c4d1036104910085271b943548506831f0d3449d406d869e305c7e1401791fe005c47b88ef0c6a3c1c46640678ad6444200bc91d00da019c3218293031e005a1fcc6f31aa90b4635882d087ef37e46d28dfc8527190ca1e425b80b24eaa105c20b0759076e35786ab0d6218b4b2989d082ef33ac9b38b908297313431d8c628257541416d869d0d46527206ac3810b4d032606a8d2d24c102769ef92f7045901ce1fb807301fa02740258086813b0fdc03980fd080e1894311812b03b63cd414981770296096c0148019012e032404e425b87ee0a4c203807307f203f4033825b07f709649a78d1c84b70fdc03980fd010e0074149817707f22754312852109c60ebc6c5825b01a60aac1a18fd30ef10fe603980fd0767172c493429387ee01cc07e82930a2e0a7e2e7920485270fdc0c342919af2099c6394073880e188c0ed80670d1e03ec14f8293010e054400c804b00e64d340c340738c4a188c0ed868f0526019c07d8407053e021c00c80d900e6012c9f781511a3a0a440c3409d80ce05dc80c92db07f2026c04e823f0012249448f890912220f5c1d943f98066036427181d30a410fde4ef8183030206d21f8c1ad002a3f4a095c04f08760ee40958089030236fa095c43b0772076c1f88293025615821fac2791ca104ae1fa843b07e20a4c02781db1e6a019c1dc83eb0c4a188c26b8dbf025641ac0198a8d0136025c11f80091d7224921fac43b1a4d0fc6027843b010e0ee421d804f00ce02f406289410812095c30e83c887bf023c04a8e4c87bb1b542918e9b0d620f2663f8d20878f0a6428443c5928a1384a5643c38baa074c2e643c18dde1bd464041db88824ab430b803103b6030c12e43bfa01209921dbcfc71fa2530a1d9cfab1eb2192c7cf43b1809e0fb21d7c4df0a410bf64a082fc817f08dc05f43a38d561abc314439f8c6e1764759439d8aea3fa209fc13f07290e46092830c8717135c96a812705320ee4282436391ce316a1b0c63b0cb90d7e1a8833c86bb20bc3ea81e720be22dc2e1435991920e5216ac34f05961aec3da87d505d60bb41ca83930ea203ac16a428b8d760d3c165937b05b61e9c3d487b30f7a1f54afc8337072a0e4c1458d7b021e059407590cb21c50d4e2ca8fc486972ca45a9852f16150d066dc81671d010cfe0b28db2867b0e5488a9108866b536c57943318eea42ec8e9432f81fa28820d0c71124aa06849c0431783c6340a186d4391f1d0c2e15792d486030d3c19b42f59f9e4d4a174cc5d0a563182173d0a508a10b967658ec51d8e3a7c43c8dd285c70494747415982b24b02077c34f059603bc8e442d58516432a169c59d1d761b3438881d701590b463558522857b24dca2c42bb86a2217215bcbe917d50abe61d858929bd0ab635586b11cdd0a9619b833523a61d7c39e42a38d5e1aac358822b198d0a7635786ab0c520c0c3874299825604cc0194213abca40e20d0c101034104460f382128157044405542978ade5582127c02d049d017e2d5805e80d71b44035429381f6471206ec09722d500de01b80dc85230a844ad428d8da22792143c31b132909fe3668d3e84df023c72541d589ae3ba20d1c1d50345098e834881484bf12ac44d42558ade3c5a128c6f31941093e00d84e4849b15bc82d415f82c2057a125c56b2c31067e2d1819e84930b3cabe423b8c7653a2114cfb50e7d089e0c088f2844b156c80742218d523d8a01ec03d14f6107420a840f1c1d00f601e82210852108470b42219f2a10bc706403d807a3e5a10ec135025a28c210dc2ab04c103369f780cd20d9085e2b883d90a563bfa04cc52b0131085631a8cf08133133c4438d13103e02642a7421394e6445408141f98b3a3af4a7d92b283e315d48ae41ef8d8e375c0f0c141235d073e335909a839b1fac1d141c784ae08ba0e2c1211a3d06f6368840320b106de20186d109ae14720d0c49f0021066ea9b93bb03271a042e641758c6e17648088eb282b34454539403d807a3eb20a9c8b50796541c43a8ddf10e505363688522829710fc24d80fd00ce0a7c6db81db238a0064368935124ea) (ReplayFast.packedGroup 6 0x15d461a8702847316ac1658247054a056c10185cf0aea25a4a228ea9057a4524075823902110a965318b8b046e55144b981650f55091e16586bb048e056c10185cf0aea1c9482989690c6a225c44c87bf0f6e0a946ed42d585963f1c98383b702b24e0c43a887f092e1efc3ec8edd1726447c1448456848f0b2c20f82d50a660f6c2b186330c6a29a4123857314c10b5616586bb083e3f1c43a87bf1726063461d8439252103be35d8cc91916066c5338203083e0b542e7857501dd0b56165856b0df24edc42a904d0fb21f1c03682d481e7026405080ff0832313c25e80f318a63f1c2b78875083e215225ec4bd0a66292410185cf0aea162421c8888897b1aec20f92910ae6313220cc6bb0132107c62d8cef19a210644188ce70ade4a4220cc6bb033629bc101841f0832302466e44198d76133c2b5811f276e17ac44f419b8a66106207fc09917fa2fdc5ed8be501fe066c5fa811107f7415c51a419b97fa2f6c07f8be509ae4b540908505029215d415e40ff8d6e2f9407f83fb040630240cd43fb97e20fec20c8a3483370b245f886b7083e2fcc0cd84cf28e226ac9db40ff93c203fc5fa449386b63f3c3de88630aea124c19b44b98af24782249c18d1d09115e0758d74831706d44ef818a87f72fc42998a3486c7082473b42478d7e215438187b5112e15d417582ed0e02091c09c8657077d0a76087882283372fc42b58bf28143066c0508be483bb080c0da81af13be068c0c240a183360284622419b86c60d3c4738bfc82c73ad470581631ddd026604c80230d8607820bbc22b04ed02fe16681dd03b2271418c40238336008c14e819b0046066c22b83fb092605dc04c84b915b2107c05f84bd0ae22e242928cbe897b107cabf841f171a13641e740bf99a6146c05f44b9883e2fd45ed8bf316aa13641648bf90bb62fbc2b8949487f7066c1fd8457a1363f8c0cd909b0ce619c41b7867f0cf60ea40fa8461090a08f411f8009121102fe1658b8f046e02fc9df886e87f7124c1fd85690ada32ea1fdc09902ee124c56c845707f6096e098825a87f7026416586bb07f61b2c28a43fb883e02fc88883fb252102fe5c780bf19c1115e29f841f16aa15344428bf917de212c9ce44218202120a1fdc5390c6a29a20bbcc550926337c5c882c9083e33ac65e82670ae24a740bb818d069a41b467486b92922178422b845b1fca58cc66a419b8336026418280148337066c14ecced092633941fd8c59083e12f49db419b892600540cd41538bb21ae40a9419b8972066c5248a1f14ce108487c95530f4e29a43de906d069a48241338a6a8337124c0cd80990a96005414e8ce5097b15c4660435984ce3f7214ec41f06b20a74aa283670a72176c671429d86b2135c11b8f072aa62d94319884f25aa135c27c812d026a12f416989791eca0a7422b8657045a33c225ec54d097a0a76335829d096515365fa856917e50d663668b77171e2da40f3856906b22e322a5c4930336337c2b88cbc86b3167475d83590e2114962ed836689f34e8c4b3898a8337124c0cd82e10132056c3668514833702640ad841f09f2149496a84d702421be442a87b110ea152c29c95070336236a2a5c41f18862e5227cc0990a96107c36684d70a9a310c27c454d883e310c5bb44f9883e13e45c7454b883e322c5fb8cdf0d9e13e20d0c1a10e19149667694e319bd146e0c68eba89bb4bac28384dd0835136e1b78f8b0931033e36685a5019d106e20d81b284b74bac283850d09ba136c1f4825b00aa106a28ccaa10b4e3f4a28ac4d725aa141409a91a1028513e642a835c89cb08dc556425b84b60fa2269cbdb2a8a2da21acc18d069a0d6225ecce10ad2335a25cd0570131124e182809887f708dc5ca4211a0aa04c410185cf0ab206ba05bc599016e0844249412386d257942698484816f0b0405b40c984fe032205bc43f0926048a04ccafd016e005404c4017802e0fea1eec01707b9068600b81a08793005c1e443c7802e0f1a1e2c01707890e2e00b838a8533005c14c42fd802e0bf210ec017043912d600b8a308967005c59940e9802e03a2064c0170191004600b8010894f005c7e644a5802e275a251c0171e3d128600b8f228933005c6964495802e254a249c0171a61123e00b8742891b005c546448b802e2d82244c01710ad014600b8050890f005c4a04485802e3682241c017125911fe00b95de88fb005cad44479802e569a237c01722e1119600b932c88c7005c9a84461802e49f222ec017254d112600b9288888b005c93a4443802e485a21fc0172069036600b80d8833f005c7ea4033802e00ca0cec0171f91066e5fa834919c102de05b8593033502de2ee8099016e4ea40ce8631033e29b4530950314d1067e21c819f19b60494267841f02e652720cfc4392c3d067600b858d033a067c02840b799da10fcb0f80b6887f15ac03c8cd4884b005c3618593084910f61ec8a60887715d41d743a7802e0e9a21cc56b0ae632e2216c97f1085026604c842b92f253ec75e439d802e1b3c388838100a101e600b93af0b1a137c366807900a10cce26f923b00f2461a10bc57307b2085c3498695127e17ba10ac2030ba903ce4e18c58816f1774533409995f62bf404c80b715fe0f642b984390856410c67840b799aa133c05b93ef0aea3fa467540b799aa133c2b98ce919d6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac02687530aea1b5c775832d121a0d3426b823f0c660a3400f84388047001c36b802304ca3baa011c0070dae0cb40118057060e09944ea40578dae0cb40038265000e008c26b86d31ade1472011c6d30c660e8c18a81550695001e00385750266008c32b866b0ea60132011c0070aea034436b8057009a008c7b2863b166e2c84589824d1659015e099800701a215d442e83350576005428a814b0ae6515a00bc6ad0a1e189a003d3ef009a1bbc0688133002e001c32b82cd00ad01360268b0a80af0cd435b890d06a214540768ae0800f005c32b93ef01a204cc0038623279a137c02b83fb0732013466e825119dd015e19a890d06a2005428a94570ad615bc6364007802e19bc336865727de034409986d30dae08fc3198057062a0c64196834d121a0fec1cc856f2a22048424783af1d32061427189df000e0fc202bc4f909a5013631d8b46802f083400b830713a9005e106863300d608fc0e881511e36147c039804d05f227fc00b8463133d01360e8823f041a0544319806b0a3e01cc78d825927de034409986d300ae02ec0264057891e0612026c12100ae01341fd85bb0731074609981d0841b18cc09983bf02a207420fdc30713a50346068866f0cda04cc0e881fb047e165410641fb8cde19b411f8e9d03f50776356861d0a4d01365bd804d26de2dfa068c13303a21b4c0a880ef0c6218cc23285910b2a152c12c862b0746146c06883750d4a0e64a32812103b907461f286d7065a02e47bb41338dae08fc31981d10442135c1a982650cd619bc1c5828d0712049c30c813321de097c0e982cf090e0f1c14c804f112504ce975813309150e2626b838b065a0e221c5c6230c3605340ab830716ba43ba1c4c23f0c6615340ef8ee507124bac10e949a84cb08fc2bd826504ae0e2a132c23f0c6609942f4838a8af718cc03584d7047e0cb42b08567029a187421c456784ae18cc03584d7047e055477480328ac318ac1d18eb086a7074411084d70da608fc290851d02aa10141a9834b0c3210e677484a486a71b4c18392c88697135c11f863304ca3ba425a4221853e2f620e8c6d3047e18cc0e884d703aa49240a0835307d20a34035840504b208844c684491b1e17520e8c23f03a2159c2c88595069619bc2b0434b8b2a16442ba86d302a203bc14f841f0c620d2c319854b04b2146c1a6843920d1159e0e88151047e3c6c2328e9d0cde07ea0e8c6d7047e0cb40e8866d0cde08842ca85618892036410385d48a9f0e540f185d48a9b1b4c188830f0a2e3e1a110c66f0cda08fc74e80d902ae0d4c28f86230441152e11f820d8892083406c451b8746584a1a5c6d7069510e614f8fcf110a10e457e44658c66054411f83bf0b9a3c6c12c84c903f707ec06c429f8c7614bc59041d18dae0cb411f863308ca09640e8859508921a3c82085d483a31b5c196846504b208fc2e684c9098203640ab83530a3e346c0e8829e88cb18cc0358265074618ac1ed86ad003e101c758835308ce17341f284c908ca02e47a28f750c963de221cc52f08711456623863b189d144e0ea83e9249103462ba851701a113e635685131515134e30f93cc897b16542cf825e88fb117488044578cda1066200862a87f735f431d8ce68733334431d8d4c86cf0f84019431788061b540a889450636531474d84df1a363b9431342d5a7b612ac84d42bd82aa0f720d0c593034102060a8823f0c66251420186ad298a2a2c2ca859104b203640cf80812c490a961f085048517095c545425b88061b4c11f863309ae492496a814d2a760f8c1f0812d043a055c243847d091622a2123c56f2c3d08e6377907084231bc463a41598806049a0a4c6d1028104ee66a856d197904260ae810881ff46dc18b870281df16241d740a1892e41ba012c0a1004a03bc07f8b010a72084412d95c50bb614e420f8367143d03fe5fa853907f503be07792c110e63f3c09d80ff06b605245808d29092655145c6413ba58221d420f8bf517de03ce2b8885481df0264677813b17f900960508bd9014203bc07980ff258221cc7e7835b160234a457f88750f7e137c0124149a60e15d41ad92c110e63f3c43a87bf19be34a466a8837255d03fe2698c5481e702646778831027503be0508099083e2ff45f889e117ea4b042b7910e81530ca41b140a181422b140548ad906b61aec1048f290baa15d42649053112e1efc2e091a88153026458540a18132028407f80ef01e602a40a481591912415c52a853902064c1c43985790926321a0acc15920ae4b54090823914ca0af42da84ae84734dec0b284ae82b30b2c7e3815905aa4e0c43a815d02221ea446d4211a0ae299a0a4c0ff01520b2c04c80a101de03cc35d84d725aa49240908211029102a604c80a101fe03bc0798c450472314c82b8a49015214e4a3a42398d76135c96a924902420524163821185b615d40cdc72d0f4d03ce04c8cef191e03cc673813b0a72572209dd545172d03ce62d82cb042229bc07992d502424dec1458165046e1eaa079c2cb0d764e0ca6e815d277903be07f86bb0132028420c80f301de04ec4308c89260e1b7c2ba857910ea321c3df8399255d04ee57e89f105961aec7e39307076e05649c182d510ea125c0df815d022204ec3df872910462e4a077c0f30132028407f84190d7603bc11c8c850336295410185cf0b12) (ReplayFast.packedGroup 6 0x121c21f906b19f5017600380b52136300405d805d03d24b0443a87a9032e15c42b78b0c81a318d45a64087a136001c11f8087063600e425f8189010210fc07481e301a204dc2d484d724924b547fd911a826f136428381a521be395c92440d1800e3004256813703b215d436a84df24ca05dca8494fb05620344a0641d980ba076496081e90419076643a887d0f5220cc2e381979e5e420c87c8c72831307d40ee418783ea065c8d44137980255d405dc05d28ae2cfc5948a19024a26ba04ec4df1fd9017602e863520262842043c3a5057e001c11f803901020e9415f8157047e0c3c12e801d0062129a01cc23b013a08ec5814007810e001c01c831b047e02ec24f86850cde0a1c24a8482817718cc003808700720c6c11f813706d60db40c280bb0c560c241008155830e062402594d2817708fc24d80ba803f007c56c40bb88420362043c00700720c6c319813706d60db4039866d0d1e0e842ea8007026e18cc01c831b06d60db4039866d0d1e0e8405d8407018a18ac1848187031204bc0434137800e02d401c40bb8c6600e418b800680e708fc21f820b01b100e600386d300e600e41668365261207f481e403980e6001c01c8007207a01ca01cc03906da1a2c87d40398992130411f80d9087e08f41b58039075101ce00a86330da6001c05d836d00e62b5c0fa83a90d0a100c0ab8e9b0c4d01ce0398007039e30040908137009a1adc0aa82210dbe21d443b880b049e18ec05c8b3728fa2c820aac00701760304039823f09ae08740fa8135014a06c40ec8793080a129209bc63300e602ec85f840304b6113c8ce81368177001c0e78c0100e608fc0aa822f009a0934a6882210176542426f855f24ce15d4493843f03f62172126c00702aa08bc03986d3047e18cc26b821d026a094421f914d07520eb4179931d05f905563198007039e3004039823f02aa01349f2825707ca0884960824d10ee1a3c127843f080e00f212bc073000e1b4c11f863309ae087409a8251087e1a3c33780d90eca1294ae183030519094633684070c4d093e65b886a849b195c336866f121a10fc06c81fb869a570a0aac0070c6601cc0e7840304b6534409b801b233a093ca41844f0b52031485241378f3204dc2274073800e1b4c0398155059a0d9498481fb03fb13242608dd50632055c23790fa83f700540aac073000e055411e81fb007313242608633047e07f406c843f09460dac12c82b1074600e413b41fb9a1206bc8de80050036496455081dd8d160ea20aac007039e01cc0aa823f03f601341108ad7049a15d424e885d229a0772126c007039e300402680bb04420934aa5849b229902ee35b8221017507ee00381cf0c661b4c039823f08060614117815703f63a6c28f8ff70c4e1a141d4424d87ca18cc0da89df01ee4814a2b89f7196d08be11f8185045e08fc0c284bf0da618cc040843f0946096415886290bd209da117c4bf047e03a2106d45722ae2cfa0fdc4df0b3e1e4a039c073207a001a0eec34d01d101ce0398633000e05540e781dd2aea2024026822128ad07760398155000e073c11f863303ba15d42cd859f087e1a3c32b8809009a08843a941ddaa9653ec93241d18ade15cc588407382aa0f94039801503ba074400381cf03f616a406081d303b24ca40d641fb82aa46740e880c52652106a0eec15507ca1b4c31984032c4a147427083b083a305541f280070c6608fc0e8840309be58942cd859f09fe05341d8843f01f20eac14641d182aa0f94201954a82ab055496d40398bd200e20aacfcb25b606dc00381cf02aa130c21b92eb1c12135c0a64155847e0f841f1848708061d940aa8e9a8073095c01c8fe3045d06161b6836b010103761c0837f010101f626c86b2800f01f400386d701b903b61f180ed08a905661f1845500961432076c04b0a11037611f86330806056426b832d029a54ec0ab80dd0cda19bc06c80812c4a03e433591010711037626b953b0806053431985670ac1020625f84c701b101f6003808100f902eeaba929081031b4c11f86330806054404094c5128a3a6c26f8017122e2a2c877825703a60f1403f812f112501f6003863301da0614003840300fa1ac4183814c80fb001c201818500fa02ec369863301ba189c0e886d30dae0cb41898ee509be274a0e8c51113a5037603e823f030a09640e886330c361a3c00381550bce100c05d86d30dae0cb418981df2552037422781dd1eca0de4a03919d0835077600a8cf883a3001c0c2825900fa1b4c36b823f098e03640ab81df1ea5061603e86330da6001c36b823f080618ac5458f870cd619bc25e80d9098e0f540aac403047e18cc0aa94f90969052e00d919d05cd04ce1ba837701b101f6003863300fa03b625f866d15861a3a03ec00708061b4c076807d01a31ac4183852680fb03b412b800700fa186c12c8403047e18cc28f81570792034406c407d81da095c12c80070806520c369823f0c6601ac6d680330d5a07743c980d9098e01f4347844f104e03743cc81b481db001c201863329562a2a068c4c729f102ee0038073898608fc319840308a6112ca7c83b1233a00c414684e107ba0c1c2594057847e18cc22480d922ce1a3a011c6ad043a141a00fc63b15c5001e00384d702661b4c01186570cd601343a98575003e188c0fd8526803f001c01186570266)) (q (ReplayFast.packedGroup 6 0x8447e390450425007e094801f045e05241b1422f8a6a14ec31d9057151d007e00f820d800e04a408180a98dae02a200fc015045e1aec36f88750f7e007a026cc730ae2318a00fc63b156e2d0c00f820d04ce01349df9208845f18ec0ed422986aa2c2a110cc0d0ada2ffa109cab7168600d400f4211996636445e68c7703bf099c4c241298252026431d81df0a5e14d43188d3c841f581c19941df8252026431d80070cd618c47b2957513224d146088c33184e30141258c1c83b7001c56741c98d6e1bbc60892910ade15ac6138195814630720c5c53b0a5e29f20aac56b183904a60aa83e502510556026834d0d6e1bbc0c581950c760a7c0aa8b21058e4f020c5c6b70dde062c14f819582aa2c0c57e8aad160e2eacabf418b8316055458195451559062e35b86ef0c7605545908b43058e4ef49c19345121a21740e4856f0ad6196c1144129847a0134094818b032a0a7c0ef8a06832b4b0443a87a9007e055459093c51421062e00386d7004a0a7c96088750f7e001c36b80250c76007c0aa8b2116862adc50882cb06b64c1c9c18869126a24349b384170a86125c14e4129809a065409486d7000e0c940ed82210406062a0edc6d7000e0c941178334832b013409486d7000e08fc31981db032a0a7c1108025041e0d0c1d48d8b05820afc108827301b200740a78c2c832b001c11f8633041a0d0c1a28d8b032a084633684070c55083600386d7004a18ec00f815516862adc1ad826729664b020edc23f0c661b443578251009a076c00381950419076e16286b7000e1b5c31980250546084431d801f02aa2c845a18ab706b6099c9b384f71e9905560038ac50c762b3a094c1210d6e1b5c3688007047e18cc0ed821104260cd4192812f045e08840948345034a12d41a185cf0baa362c0aa85170c5908be7878f771ee617b410ec355159d084e368823f0c660d0c1a2910d057e09cc2f48251032b065410080e88423001c36b821083b7048435b80070dae08fc31981db080a04bc23f8211804a0a7c79d801e841b0d1c1098d8b055218a2105c6f50de22dc2029c053063107fe2b9856d174d07f655785710ada2ed20fdc37f0ce650520f4caff07222b620efc5330a762bf20eec1df0b51040e098820325b617544da81b480bb116ca8f40578cae5052003c05700ba168400381e902062844039803900ba130c02b82cd0c662d040fd8207168619640fe85330b9a13fc0ee8b2083fb1d4c2ba85cc83f7440401c41e9800e00e402e84c300ae0b3431986350206284c8808207007e14cc2e684ff1646077628786d51511040e00380390e96017600a80578206001c02b865700ba062403980390397130c92a41898072130c0e586b715c62bcc1a88701031222720e5c6b70c6a2b9457a839b032f078c88041898fb2153a02ec1030cae015c003805d03b2044403986cf03122cdc5718b410dea1ae4589857125210626088807303b218d484188f911ea2b945098af516921bd40f38137162a1554a7691b7032e22ec1f3826904ce11640e5946680bb001c02e807303122cdc0818657000e2b8c5a08b430dea17845898571110a212c08e864f08b62cb20cbc6f5117622dc1cb41898206001c02e80730cae18d45a48137162a53b422d811d165d040e003803900ae18cc08184c30d1e461408bcb5f056601cc60089bd022e2b8c5798b4116862adc1a88de2822f18d458a8ae515ea2d2455c8351223e3fbc13387d51ea21e4423d82828207001c02b863302061a3c1598117022201cca0a834d032e2cdc58985710311065e31a813715ca3c4c57a411183ba284459b8ae302222bca08bc63302061a3c02b8117282a0a8482082c301ea06c40da81131eca07fa0c4cae31e262bca08bc63302061a3c1598057000e01cc08b9057166e1adc5718af31642447c295928a822f18d45728af506a2045a081c057000e00e411f84ad032e03740398103000e08fc01c819701ba01cc35b834d095a015c08b8b37162615c436a905702a207a40c441178c6a420c09b811715e907a62ba8579075e2cb20cbc007095a015ca0a8073032e040e0ec81dd14222cdc58981030ae221f441985c903ce2bca0eec63521062b94509811115e907660ec8635210614e450941d9942214e459b4197800e5054039805d800e015c36a905702a201720c4c189210602ec8164189966e40b40c2c52b164102ee31a90830a562c8a02ec0d100ba10ec05d40d1826e088c59b40bb8d6e1bbc43594570e0640dc0cb852b01750176aba86b70dde21aca2b9037032e14ac02e84b90177311c31a8b2280bb2cb431a8d3480af01741b29519000e08fc01c80bb0986015c8d18195041212ac07440bb802a017602e8007081a00e2039c0d1168d015e26186330d1e0afc26185cd0786164402b405d80ba0dbc03940878dea084202ec05d00e608fc0434073800e01cc05d8b471626284459b8539023315c4a2b40bb8c6a420c0688137133a284a043c67101aa032421f95c280e70c6c02e808706d60db403984a909565312043c05d000e0c6c08c405d80ba0db43198007047e00e40c2868f07420b0421f8007007218cc04383ff09fd021e003803923521b540a883ff298a1564291405d8c66001c043868f007202ec02e41378c6a420c2b88b14817702d4160823f0c661b5426b924909fe05641f083ff0912) (q (ReplayFast.packedGroup 6 0x70412381bd18d5029605d80a3014907f61118d3c83c300440f880478d761b6c43a883b27664f7c42688730f661efc3d486f12522549c0f0804683e3004435d86db10ea20ec5798ef9276503165e580c5179907867e388730de21aec16380e32521076600886bb0db6072643a87a917a107065148fb314a106f60ef834f20be2f02023c0472526176c37886bb058e4e4c119907305de0ed4086871f0e3a1e2c26a85450a8e08b49438301052a44820d0cc111e0e2d620ccc09919a106262b8811e817f0ddc05f40178da2005a0c3c6cd034105661b484da82ab14ac10b4137816204da0a5c09107bd01de36381e0809f15bc03b400f809e003a04fc2b3013d04de057913e82531bd49db409da4b253ec04e41199a324f7ca7e4059877a01641f6411787ae0f4c538411180224442087c66b27de0dc4222868e81ff14bc29d8a8481c7176c66584eb0e45034637889510419030606081868193074458f85711619031632c83b6813b162404e4031806214ac29c8a3880731c4c1d440359d5e059c6ff40338d621aaca0883a2804b0664019401d8d761ae461840118022009400e80070dae0c1400a803904ca07c401a822f20ae1b3426b924925aa0764195817702863d247fd80ff1f064d142de94dc806b00940089057000e1b5c11f8329003f09fc06480c1040a120a008c025003e004401a40bb9a2e33fc2b68d32816f055460840a598d615cc6314035803a02ec00e80150072034401a4011898608fc2c9827f230a48ec74e80110ba500e637a86f121fa00e2039c37d0b4d013638580b6806b001c94886950d761ae4b0082112af230c2018ca3d0a66303a012c01d00e6045c00e801f0816001c11f8633004a16ac261874b0b9a44040ac83c3207a15d410380a5006207f40d292d48063001c36b8327187a097c1c281bd0e06098c7b88e6d0242423c0d2847b112e038c7578ed909761ea40e0810f0ffa43fc9914025822e007400a8111022e00c400a801d000e08fc0628129037a093c090811904a2001c012804d21fe00d424987a6804b1bbc012886b25a231ca08cc635023228ac29c8bc282331bbc08c81370a4a35fa09bc5390ae229d208cc6ef2afd044682b811080630074018801503e209941ad82cb026e046458941378c6a04dc55c9367169100c60038c3d0dde00c49484117803a01cc12e801d003e001c319814b098609a411781170312095c50885331641062601f824b0391045e00f84c3003a18cc0c48657022e1a3a134c14b081a007a132cae30c6a2b9212fc007056e18d45f0425d803e1d2c0a5c015003a02ec068814a84b7354c2998a9e84af18d45918533142500963778539004a2a6a128cd770a722a62127c007148214e46148635184d08be579863515e908066a9852b1b050616614852b182502ee05d818503e3420c59b401d800e007c0f8801c83fb4bfc35882a508fd07c682b813a806b2fec68c90ff0f5a1e9c42887bd03fa00d4133833b2bb252649438549183506f696d932909b904ee368840309ae050c96a4129ab3a04c41009329036900c600382110ae22b3200ec01d0c6200749f780310b3a55d200ec01f003a130c3a59101040e04a200ec01f003a100c368813b002a00c40039575037a093426f822f2976148c2ba8139058e25a20edc1f11465007600f81db000e18cc3a59101040e0072126c82d180615cc607409d813a137c374948e83b7005400381bd070a08bc00386d7126506f611f8007002a03140189575030e007c00386330da2100c26f81bd01ae504422b41bd800e1b5c11f8633087e0364337862b05560e949c880e8806300c400f874b098644041038129003d067601784e10aed053e617852b183100c60188015003e001c319814f0cd603346a4414f8062005400f8c01029e06f409d414f802a052e60081da8063001c00f8031047e18cc365866b20da0dcc1b880810d1e10fc2008457122e155a062c0c301820314102838d01d100c600a8c01110a3f3c00f80070c66076c09d814b101258941d8803100d63604146414b800e18cc263814f003904ee09d8b3e803b100c368814b0aee067400e919505cd053e25f84c7080608fc3198201029e03a406c867d0569053e201824d029e1ab428f85e51b59093636884032325092e7e3887f0fb20edcaa8837a83e3297450e8035148d06f6117863303e2222432b8575037908be003824b15f22bac1a78ad481ff03fc11741f18d6e092c83840ff81fe099c0f8424b800e248211dc66f0c5504a63198128845f001c5604211800e2b1a106c6ef0de231020f8c007154d076e003945725221aec56a413b8a562ca2094c40309fd03fe0038ad280731bd43788c78804b0b1c6ca84cd079d007e01c801f083e04a400386d7004a084410681f10db214f411780ff0bc6076c292813a83b72e242b68b8c81ff026420f81db19de03fc645422f97ee2d545f78bf3046e0fe426b8b6483b7026420f86f903b61ec407f9527172d03fe1aa80fe83e3007c04c820d000e1b5c012841f025200fc6778bf7191632f49a283550ada21740f88cd4841b083410842138d1640f2108c01f000e1b5c00a802483b7107cabf8b7682930a6496a401f8252007c08180070da2135c96a8513080a050a00fc01f0252001c11f8633002a0524365866b019a008c3144149802a04a4117863b03b6) (ReplayFast.packedGroup 6 0x9d43358671010e007421584690441013601c80a9009a033400a801f9172004436b801f0652415caba820d00ce26c40814221842e542c88840cd8dae02a40088039002a013448a88b9003e0ca482b9575019a516a10bcf2f178234546ad8d7905224e82026cf65015100e605491852572013495c82092346132401c40679552019c553420d858e0b245604155999621d443983cb1bbd040e59d8b1702aa2c92054c0a9020608340038f07157d083608180a9000e16b45578217000e16b41068ab4842f001c2d68aaf0412001c2d6910910ea20ec8808aad0bbe2aea081cb470152001c1108103000e442443b8b1307f20c2c596418987e60b7a081c007045902a600880a90206088c2d686ef156a2abc0c48aa68207088411140a98152040c1228b29157e2d1c58d8ad507b2085c123d3a7288d0916377910910ea08b42d68aaf156208ce2b98854845b2c4c1168b20845f0f641e98198845b15cca384223957e3c1c5a34221966e08345894217957e549c5a3421185ae5032107c2371571014e0d18052838f0b3c0e3420d8ae251c2101cc67024a29320d0c3f9173900e62608038822314ac0d040ff81fe33442998a6e807b0444340803c823f047c9f241fd8cea10620f8c6430d1d05f60be8a3a83cb0dc46a2419f833e17520dec3d91e4905f62b48571161d047e0be811f214905ce0de817283c33f8c122870e83bf175c95a41db8b2622aa0ecc6b91531074e680856b0ae634320b3c16702de05946e341679bb2059c75241c994c610f4533411f898a1752066c11f0199070643692f126e620fc27741bd837a352c1e883d71a4506f61e983d71a0900d601a8f72834314cc54b417f87a60f5c5cc411193ee05fc74b8110830b074c8774039893200e2068c0d10309065e6f6840f1bd506167be8e1b1c09053e6f78f3308263cda088c17f1b6103460688e03082a3802068c41d1c2502962c9839c80bf1364021c04307761592023d31d096a1292018c05f008e00c460380a50ada15cc6108c2318290296052805f008e2544ad280d1022102de37a886a814b011c02f8c07008e017c615803120ae30540088155186501b6b0382d2809f162492c84df009d017e02f806d008e00c400880a5129a061c61b910910ea1efc82b80b7014630ec5ef82b7106d02960088031008e01b402f80a50406302409dc4730441017e008804700da04ec37881a1222221b434986b50d2e21440a791850846195c02f864f08b630144d88b56829f51c40e08c3707b2302a09dc0110de20fcc74a406d808e00c4036905704990336ab48c1080db011c37880110dae04ec43588770dba516ca3886b910ca053c0c284030cd6190c31580150199011e0cb8047006206f403682c700221aec7cc81210dba21dc1019441168600447838ba107f22eea0dec047032e0054036c6bb00221b7443a87a90f7e21fc3ec806c832f011c0cb8cb0810b1b7443a8877107602120cbc047170606560088f0680cf1bd408f4047808e00c437886bb0022080c82b93810b9e15d42c480670dba21cc7e791c903b1019e82b86f10406173c2c48c35023d013ea7d94ba808f011c35d80310022005482b804f0dba21d43df8195037a019c0cb8b9c837b2ea47d9820c832b1aec36e88750f7e14ac0ca8b99032f3ecc17441958de20622027c03120ae1aec00886f1032a1b72023c03120ae065c00881bd00ce1bc435d804f008e3452033c6f100cd06f6378811f008e07f20cbc03120ae1aec00886f10db606560ca887510aa013c2b98c94832b1bc464e8c910ae2444209dd057006102769d1899a80cf15cc08f404389b2117c7424031813a00c40218a430a7614cc5fc8c15249204ec1e58c39116a30ca021c031013a004435d804314ba1b74439887f1f9e1f640de8a8107b614ac549806715464f248e481e30aea3fc2033c0110b2648ec1a68d3b03c63fc2021c09d0a7214cc29d8031002206f46518ccd136e35040c38d5706aa065c69d40318086019c51f8067008602740ca8a39006222bc00881870ac629120cac04300ce004451f80a589ae4b54052850480cf0274299806700862b22033c09d0022010c29d853900ce4b54924830502420f2c0e0924907960c146af8c3720ce30145ef856d03290706a38865d186d029609083cb1abd019e6138bf5027649240f28c28808702740de80a500ce072435d80110dba21d43df883b0de2010c08f84f10ad64f7c54380a30381010e04e81bd014a00440218a7c83931aec00886dd10ea1efc36b89bf002a3ecc5254067814a06f404e81df1166061c52f8a570d761bc4008910910ea1efc0ed80a300ce2962052c09d0d7606f4299853903c200440e4820d0de244440f880111e0e0292106c01518d107c64d38b6d014607fc5cc41e1813a14cc57781bd802206f20efca570a56296a021c6bb0dba21d43d493931e7e21cc3d982c705de010c36e8875109a1bc42ed9293199608cc433810d076a1d5c8f941d98d4a047a0e4c6bb0dba21cc3d982cb069e0bb40b28d3a837b1aec0e486dc813b0274569809d142a004435d86db10ea1ea404e93c503b22c92036d525157601b4573409d813a00445678f07154d0316045941f27ca263a04ec1d903c207c400886bb0db621fc3ec88750f7e1ea4a9281bd0d761bc494880bb014a083c04e81df0da203120dec0151e5e)))) (q (q (ReplayFast.packedGroup 6 0x2c2c1a88ad921ce0b3457f8345068606340368afd004215d434385cc80db1b1c036404380822bb401b8035069a091436388e51602079c04c8b0b06a22b6487382cd15fe0d0c021806da492135c2838135077a08ac244404396022bf410c8410808300dc8328244806f00dc01a824500822bb40b5850b00da05f2020c041160215c457d4041806a0d340984037958a00dc5768245271a281c163841f209a596c09092d515f900de01a809902d500d61228035140e415c57e841f208640345818b0515f618cc0aa403581062c041228035006e2bf426b850720ca048457685530592005456c4037806a020c5808245024a15bc296803715fe022c2ce85751616010456c831d15da079c9ee8704808343fc9ee819a806f14b40928245061a589c56c8813063a1f6482f8aec806b056c0418b01048a2b1401a804128d22c2c0218afd024a00dc57f808ba5624abc1208ad88087020c5808ac5058e091436384d70a4204e45528969255e0922020c03502b60914363804115fa135c28391d50a41010656280831602107c0a34035958a0b1c0418b01006a010457e8219024a154c57680430b3a0da40f440438aea2c2c28088628083010401a815b0106091436388e52492135c2838135025a050c1dc8a7908f2026456c804303b901065628083160209142cd85a515fe2c2c69488971016589c03b8afc806f0d5cb13403582b6020c12280351a4e4f94045804125b603e410c8eee806b037c5628083048a1b1c01a814102c204840b181ab034a2bf410c8eb51c163b84739813d006e1cbc3b39333061a064206fc15b0106091436385110a2e050c2838afd04320b8a041c24501062bb4068d03d0d0e4032041c24511ca109458585ab0106281c79e905728422b1457e85750b120b1c754944523922bfc4b480eb112e133c2b580df10320cc42a84083883e03bc56c82c901060484157904d049a2bfa041c0ef15b2020c122900d02b6073c472842516164b540688afd024a12ba077c38f048a46bc0ad832311ca1094585900d039e020c07782f7083e028c1a28aff02664b54068824b15f904ce57f824511ca10945858121034a093c2e740ef82c2058c09081e3034a12bc7de8ad881070e3c12291af02b60c8c472842516161b1c17d80ef15fe057c090808302662b642578c7103c606342a0413391ca04cc74e824f8aea3954126c56d15f5020e2c880830b99057e12286c701de2bfc806815b039e107c96a815f15fa078c125c56b236d09262bc8afe848b2c1c584801101322c0c58585db0d6e13947ef4025abde0094a9741c3800e4422070c5e12761011611b85db0592099c87c9297195a1eb43d380450f2a21443de91ed05021944329920901c211d414d8491038642c2120c18d18e108b61ac8f0916b5010e1a692eb024213642828c71031a010a0f8c08103e108a611b812884472e8432c8b9e84434c345a341bd837a28420e3c351038d086e98288430f620b6434e810484332c042968afc84272af45a78ae902ca2a52013c027005a0af2102c6c32a6e487c387407b846e10b4982403b85920d4437b86bd0cb217849a9807b112e1efc4338c25099a00ea0b7c6ef1e4d05ae1148ac481d303a410280d882cb557c5a24131842643ea08bc6bf05d61e3c43140fd8f52202c16d86a32b1d02861a8863506be52d478383870e4a1c9c07581bf052a0282073c0070b590316008947081130c8c364832c8083056c8d88089018a03f47b9816b1d164f9402086ea818b02240ad90a500963a2c0b58f72808311040738f731cda3dc47b580411ed9022604484fb02b60312044c15b2362078c04491f107520c8a044c1e302b6022455281ac81cf111c69340d181a24c0474740d182d605bc6dc4089811205740b28e8e81133a040b58eb4808f0044007c1df0da64b54098812d026a077c36b92490a06011c00e832d01120924120848d01ce492428181df02621b5c00e832d0492003c09a83cb0242190c34383e9077203446af8b0681cf077c2fc8f1101ce0a8c08b40e79f123e042488f4b1d720864783826c811304c436b81df2492140c00e832d026a04b402383cb024219bc124867f1cde0904007867b1e223d2c7b08e0704f208640738d5f0f0d003e0988135214a022405e800e808f36a40234217802a09d20efc01d006100e62b6803882d308dc914416782ce14e42998b1e82cf282c2958a0e82bf05a473e816702be05ac6e141679cfa0cfc6da416382ce058a0eccdf71eb6104c7ab416da81a54220b0c7f5068205b40b08dc6839f022c19780f90ba9030e06192248393086c511904a838f001c1c341c58dde1bd45ba41c186a22b620dec237140105562b981bc8247070434c869b127e17d2023c2cd008d045e81889d90621044608895fa821f43fc0e288e8803b08f400e41098bb21b02081c1550db9036ea6489f481ab4c1417a8838819b042417640c1a492077c9f44085810a1a4c348938a816b0f4c06d40a9822e0722033c2c70dde413202ec5e9038d0136379843080731bc402e401f821e41b2007c3e1001d00760548011003a0b5484d93db0246073c1b780b500723f8c00f8469009a019c06a848480cf24544cd88d1046e2efa026c915042e542ca2d91110a72076200fc0c1090a4e8c9d4401d807202a400e80150856007a00ec0a9009a004401c80150ce6) (q (ReplayFast.packedGroup 6 0x1952006c001000a0e3c0188349001621d43df800280170004002838f0062004404e86e10d7223e4024800d0692002a006d47f023a5392005c001000a0e3c018809d0d7223e436b80a7001a02cc05780b10122024c02d802d00ba014c005808d005e3b3476882ff065a0ff474f815b1ae502360008011012a024c80f826b1eb9002e0008005071e00c404e86b9005e0004002838f00620b8400580b1012202540498ed31d8e11ac80f928504a63b3c7688ed5039a1e0a029c001000a0e3c018809d0d7223e43678091012a024c06980d706fe19dc12c8053011a3b4a016c001000a0e3c01886cf13b2023c01680d306fe014a016c1a313b209c4156802d15420c62047c9d904ea0004002838f0062027435c88f905c2029c05980af0162024404a80d706fe19dc941808d1d9204dc75081150a2e3b8a02dc21f00b5023680f94bd2971016e0008005071e00c404e86b911f2024404a8093019e00bc769907508d900be0008005071e00c4008809d0d7223e406786cf012a024c0d18519023625ec01784e3203e100c3058f5c809302340c3400591be00740004003a546258a000c19101a2000c00a88df0002001402d809101262364024831f011e4b8c1a887bf0faa23b482f88a4811f024404980f1125d0126048809501263b6c7a394d51ede0d4407a400180022b8404a809312c6257c4b285db0ae24b5a000c05b000a0124048800112b20d3c19b87c310a227cc94989fc8003016c0028049070a024404a808f01264b8c1a887c71dbe3d3c738889d0352069c7468eed00023e4482985590d6a05da000c09101264b8c3e2881f012a15d40008947258649944a140018122024c97187c70f821edc1a886bf0596029c0008113019216c427380cc82271bd437c4049812202544ae898112ee24e41ad88690f8a1f1c40f889d2586218c5b18974800b237c08980050aea024404988d906721af486c4005800a0624002804902261b1c02d808f0126053c72f838503ae052c6e88e5d1b7a14820a7c8df06a22362089c05b01eb0244049892f12e203c694b823713e5012600280490aba1b1c0bb4005800a085c13b80d711e1001604880931dae024c048805b011e00144bb89e715c2246c97187c30f2a3cbc14240058122024c13780051daa16bc3cb405b8d86053caf5805b022651a46a881e101e2084423340f18702023406c82e10122024c1378ecd08c203c407a82fb05f20b92089c14f0b3a57b202dc6c303c2053c0c487970192064c2ad805b02264b520c9d5eb0d86023c04994691aa2075c1c18e5d05e65034233414f8d86024404a8093029e0784769414f829e06260d4879725aa03220a7c6c3012a023c04981e11cc1052e0478093063e3972024d4d729b23f4a001c1890f2e064c2ea82150b9a000c0d281ab029646d4512962b0a0a5342001c5d5040e173410a819725b6000c8d381b30092053a001c08f034e000c0cd940b044a55b4226419b812a023c73d8e791cea13cc23b8996832f0254047963d265239a40018e7b09e6065c4cb856d24b226a20cbc6470525064e2618189a01a18cc3cb808f0126242c2b980771366243c4c483d3190503460c480d1032324a44fc89ed011e024c429418980ce27e400a896b25461f0c428929313d905f60238bc282c30f2c1ec9249174d03a60b080e882eb0ee4a46416b828a102208cd0ff05921eb4826883f0231059e82682c915d1058e33581f082c307d41d4414f8c8e11520a3c2472a4d02e69d38ec280cf1b1c8d78321004e41940a78a3702c204940a3903f01a2083401080b903a2019c98f4161a0ca46bc1908a3701a22c7a0a7cdd702c246bc1908027004214dc2d586c70dca419403b83e501722c342588fa10d02030c821814f1f520984591924b1e66181c7cb416182c215bc8d78321004e049427380210a6e419456382c701724c7a0b0c56f235e0c84013812509ce008429b86c70dca18cc25883d111a6203c40987ef0f6210d487f83e5235e00841e88321004e14dc2d586c70dca419437386810186410c0a38fa904c22b943038f3282bf14c41f741478d8e051c372414f8d8e1b948d7832120ca067492982d7028f1a1c81e80148287053c0cb8429083a3cc20a0c1411f6e3ea42098e26828305047cd841d1c29050620784291c3904f687f8ae0826b164c0c9918482671a0c82582a1040904c63d88f2a82570494095411fa1f22b82080c3d3238d03e642187b10311038e071903e81df49a41fb40e38c8e022437640dfabd6119a062ca5314a200447838a1a813b001c36e40678a6e14c458f40279412022c04e80670ada28349758121037a009c806409d80ce282c2b98a088117285c50880110139019e453806701be022c50b8167030e031450c40df9422022c50b8047142618d404ec1bd13e9022e6eb8a112086284c50480210c6e0f4c32e8a1480cf019c50888a51142280401f8a15008a2812033d48b142e284450490431426022c010864709f64eec50180671431022e0ba839f0d3a4f8a013c2df274e284431985f7260a0f4c50986450041006e00d8026810715b411a406d82020eca025c56b2489010e2f4828a8083027406440378de2038a01ac04b023d008601a8021140d00d60208aed006e00d41a68245063e4b3c80182cd03822c2a010c04115da00dc01a834d048a23940218425201a) (ReplayFast.packedGroup 6 0x37d2046cde504f237ca042cde7081e37a203ec3d301050186873800080bb01e400040579e0e2e7a011c0eb00b900060118af100ce0002011c001165a015c59a8085006a02140008b2d00ae2cd4011815b299200b437f8f2d229225cc07585b1037e125c147806100f900d63778034810b00040118f3d1595008e5968027010a079c2d58ab3004608dc64d801515bd02165968b2b0002410c0138023156608dc000808d011e1bbc04280950f621be458e815f004213ec09d409580020b6416f86a1024a17c4606863327e1023e41c88431f9e212c3d890f905b20b7c1628125040634d49888d36811b000455982370046021404686c90dca18cc07c8231288d02360009043005e307c35485d90a0e141409083cb09a20b7a042c0912a4d00b616383550f55008e0008b3500ae2cb2000c02d00022cd402c8085004630740078877132221ac18294fc804702340008023005a18e459a8f07013102360008b35005a0164011808d0c76011c7838bb8811b02140008b35005a02546548c1d176e3594007906d10ea21fc1a683790f521efc3ec839317da31ba042c02d012a0b840184001812a00b4018802d011a039c0468001010a099c0168007012a52d46544085805a000437d801b001e21cc7e78875109a31bc4e580bb059a4c440428d64811b00b40478bb68003000401686fb1a6e1d5400d40019ace0004166802d001e21d441d8007018100066b38095005a00040738b7c800300b46b380470d6e02344898b6f00022ee2046c08d005902665dd802d012a00c40078875107600445db85db0df6008c7598b9a811f003c43a883b000e53249d9808e812b00740164093a38e04c437c409186aa1e9c3d48fcf0faa30fc8e4406990fe1f6443a87bf14e6447c7d287f6806b01a401a408f977602360738d66810f03ac0df805c806b215437c8897006901a637c87b110aa225c3da86bd0bb2227ca61939306aa29dc8db816f021a198432f815d00d102062b9812a806f0b2401b407f86be078c1a8810e80eb0c1402cc1df00b203240078875002a215402dc20b032a021a02cc1df001e21d403c80a513323da44b088548017241c00583f51ccd013e0d893ff03690136797811e8087549487c8bdc806b530c8e4849706aa0b1c3ec87b10e560e4c1ca9525205203ac0df807480571bcc9164025846e041200dc00f10ea001c42a94710de62cd2007c01b0056003c3a580590036001c370809d0d721a5c35a9109004a36346cb825b05e22f4a012c4c3059a18bc3218403008653e41de8024801f00ac02c801b000e1b84884803500fe003c07f8f07009a013c26484c1126203642ca81f2809f001c37080592212006c01a807f001e085407f404d859a0dd412c9612805700ac01a8059000e4424040801b0dc2013c59a800f0d4a016c6618cf70332013462d405b8a5e341c6ab822f06c1003e003800e806b016400386e122122c0c297853b1a9a2a7496a924902ea049a015c0810806006c0158127006900ae26186430b9a1644317840300b658941d8802b08f900d626186432c4a00d496a408180b2027435c80072212363403fc09d0d72001c8848f0717a5016600d80070dc2027435c86b50d221a4c2cb80790c62072c18281db0132062c29d81d301524e2a00dc08d00b2001c370809d0d72442403f85350102006c5e981951b1902065818195172d01fe6be81951791006e26b81b70c86100c4a2804300b6006c0ab807f01964e8c2d4407f8c86135c04080ed06ce202202cc0070dc2027435c86b522121b5c4188111040205443218403128a010ca6282d109be005c8778185018e0f1403f889300b21142046c0070dc2027435c808d011e2c7c2978099012235dc0ca8bc2811f001c370809d0d72442429585350332023c048c66b20da4fbc32184031372005c184814c811f1b5c6a381951759023600386e1013a1a4436b84d7011a14e482b80152492141c06283cb024207e408c408d813a1ae459b819502f9021616684d725aa075409684b280030004050407d8002425203ac0010e3101a600081ea80bb0004837405b84b208ea02bc05b0df6532402b80230c6e2acc98288430f62549c565405b80b6400c18f86fb00464eec09a8a0d0a6e2caa02dc6fb0046532402b8637260a210c3d890f9007e2b7a02bcb2f00a719049dd404980ea4fba022c27f0b4e01cc0b589c0805f019c99f4023966a008c04c8dd7005b35a45de82371a2235c40168bbd046e4ee46b8402d89d234e2011c01d005e02640168c6f005a008c26189cb006207ec1d34023805a1bd46ad950b1ab6272c008911128b61ae42958d651a66008c77e402d802200b47838b6e805b0044783802c805f026401886cf000e0de47b481fb282a41b4a7f8671017e011468589911aca1ae48888571005e356a022c00701b500be22e819e805b2eec5cd802d02c20212016c5db0ae207fc0348102801b049407e400b920e027c13e8f02800b000402240038dea0b247f240018006233c00081951245000e4f48003000200141c780310016213c43b81c313e5002e0008005071e00c4001800b11f21b4c3788091012a024c4f989a1038621d432987bf1032175c34f92e31fb6258c4e482cd00fa08cc4d9400b812a024ca044003801a23e40058875109a1efc0008005071e00c404a809313d2000c2f0837900ae))) (q (ReplayFast.packedGroup 6 0x1a403d80048007002c324801500061b3c0fd836f21360b54009868301d100be014906515e6002c014864d0c9218cc83288e1005e4c1442187b1009a2104408864700420b64351829700ee2bba017c00915e900a632480150005007e1e98020803310ac00086f30c9a000c36780090c9202bc00e8005003e2b8402c856902162214351884b003203845f38fe8803f193400186cf003a001400b80368033023400b805a801719349dd800a80270074002805f002e0142001c00b0d8600bc0058dd700420104014801f00021b0c004900d235e07240198045015a00ec009852302f605e40d180030fda34941f54003847a192406486c30012050c01e80ef2096050472c808515622ae455484cf0c06181400140138092002c6eb86c30012011401480ad235e1564009818313be06b2009c00b1bae1b0c0048045004200a4056803b03c2144427084cd009208f42ba900d006618cc8d78041003e000437986490026010c0f183eb00aa00645d78da7085e08f40648baf1b4e107402785c51e5d01260058dd70d8600240228029015a00ec80680330c6646bc0208649030202ac1688523004208f40f0812f242a010e266850f01de021400c40418052002c36184d720aa4cfa01dc14514f100ce0148133001500a6033800a803f002c4bc86c30422037a00ccab115762ad412a8ab6802f08dc87c87ad0f4e21443de82c90459004616482c700ad002e01d80a90c92002c81b8079008e15c405b400ba1f2011a004c6490cd60124836804100120da41b781e51ebe058c0108053000a02a400586331eca004400093b31082210c3fc87b10086029c03e400b80a619ac02080a9047a41b40048f5f009207940b1836f06d21b2c9f786490d1e007c019801103c20eb40b688c100d6005c7b3814901760f32004c0410cd6002c004868f0c820282004c00b00520064121823f019602f404b809b0082192426586430012410c02f404f9df6394c13d8f0480170104365906d009219ac11e804f0d8a02a400581f102e20a9c77b8011006e099c023400b809e1b14054823d00824fbc324806d124e030c07b8037042e002a036c6c5014e3c32027c04f0c66190400280a90c860084836832506f200ec05a8046809f0104836804927de19ac324868f00fe014c493806d064a03dc1bc8f65009d01fe06e93bb0649010603f8dd7056641b41a68649013a010400e86f11ebe3fbc04c409d80fe190c836866b013a0dbc16081592c36555c0fe409d80fe190c83693ef08860a8416180fb2c4901fe3358f6501820084159906d069a012432480010de609fc21f8053002202a404e80050bb6040403f40c180a6028203fcfef00fd02fe0948046800b00145a240bb800a2772059c00502cd02c60028212815f00145a540a9800a0592053c00513b502960028172814700141e040a1800a240204fc0051b3102760029594813300144be4095800a312a047c0051a0902360028ba280ff001464c4079800a2cf203ac00516a501a60028b8480bf0014495405d800a320202dc00518c901660028b7280af00145f14051800a25b2023c00515d100ee0028b18806f001455e4031800a2bda015c005164d00760028b4e803718dc0104011800a2f5400d8d851a5615c40088c7d04522d1200dc0051a5600140088c7d17aa2d1411b90f90f5a20fc00e801b03ee350c02484c316960e7c010401d840e13246ac401b800a27ec2504011800a00544fd8050801f063c000400781460002002c0070b5600540028ae3000e2c4c2b893850061001e0ef800500220074579800516861bc400788750f7e1ea443b8007162621ac1fc857300022c8403c8b4700fe2b8c16684b680232cdc002c01d000a065400d8011180200c40158b6d04662daa015c01b006200140ca80111802215406481df000e003c439802b0f5220ec01b806921fe2f5c5d984f727bd00de01881df000e003c4398005003606540158011180220ec261802102fe4f7c02f402b802230045c38b6717062bbc42a86b7006d006e02381df000e00c43d4883b032a015c01583cb00024b94090801b21fe016a00dc0311076077c0038047000a065402b802b000200446008855001e21dc00d8095174a2dac5d0803b173d00ae00281df001e21dc008802b07f2006c5d28b6b0446071a02bd3df179d00160ef800f10ee00c43d480110dae017437a805701e60fe40008079000a04f202bc059008e077c00380311076015c1188ec280bb077c0078877000e00c4008807500b60fe402e4075820e2daa02dc011032a016c57080f316d501a60038351011d017e3d482c921f201a402f8153008e2f4a02fc05f10a9006e018801b16f100c643a808c803701d40ef8011000e3c1c0e28b6704662bbc02381531701004600a80a300020044018800f059a21d443b883b0182006c1fc8b0c812b0f2c1fc92fb000100ae01581a08037139c02c853f0ad6006a047c33d0e4a078c16e405f974a15cc5d9400580f200545708121000a004402c81df001e4b9443a83cb10761ea43df90f9011e2f046bc833b031a017a047c23727be2f12002c01515c2278c6c28bc7000a2d12039c3d10041017e02f92e480a31b342c9807300a1023600781de810b0214046808f04f23c5420e8f18811f3d5420e81d8811b0214214841303b209e47904085811a021413c8df7081e) (q (ReplayFast.packedGroup 5 0x8dc3d687a7206e20fc3d9810902d24c1426683cb0bfe40a443584eb0a0a00a2025c6591685008e1ca8023072501267549445004706ec01140338e561edc44e87d720a60e5404383928027176416383550d7a00cc1758117037e1ee43db88450fae18241c980650045001e00980068087010c00340398072001a01bc037000d00960128006808f00bc014404580060002009c0130111001627d80048087004c07240418026238201ed043000900ee81f800480730c7c00240378dc60012018c6c9000900ae0098af28053004c577402580260c8a00fc01315e900760098aaa802b191c0024009a01a0012000c01d000a000459f856f1bae2d1c0048ead0442048a000c001002a2ca43a58b4716360f642b9812b004d005600980050002415c0714001968e00045949057003e009a000cb1b16a200540138215284212b42ba8025000100565a380151635007e58d8015003b00bc5944015803e0202009c0670009004600d80708017375c0024007a35e0016017802b000e0494045800b002a004c002831b0022000c05180c910d640dc05482d8800f000c04f800700160324059400b800e0014104800b035e0634058400b800a0824009823d015240f48808227014a0f9478c8de50d0e002c78e40138152004c0648007017d004e1b18005800a00e40648012800b00ac00e800300621ec400280370dde484c003805a800b001437a921300520232018c00300ea00c401c80050dea16ac87f90f9024a08dc01d82c90fb21f1c539911f184a1fdc07581b905120ae474181ec8077484c0464039800e011a01bc00700b90076018802b000e02a400283d9003a023400180750e76016a012c45b004900ce16386bf027d00be0f792d5024249241e5801d000a02a4a424029846e0b24656801c802702a40944007802a001c0018074800f001c01b8005007e004c00e86ef046e00a42b593b9011d00a67d78093024213d496a808e80270074002803f006e116c2b686ef2c9e00e4435945f0ff202bc41e801304fa12041e5862f003d004e2ed85f126920f2c3178012804b01cc0259299010500862ec847080332b4400d8ace802f14c40104013884e0082005c4330041002629480208003162400040038052002c31980090c92000c00a8f2f009a1eb441f8b37260a2ce2001c00300261bd400580190c8e008400b8f3d004e271c58940178016006400180130dea191c01080171e7a009c4e38aae802f004c37a800b00321b0c3198017004a15c458b40138006002c00c864700421b0c319864d1e7a009c29b8ae3002615c456d40139552041c1ae40038c920054005802f0006025400480af0c66) (ReplayFast.packedGroup 4 0xb007a00040018005004e001c7568001002e049401f800921fe1eb43d7883f102213f434f820f0be900260008ae4800f00045a04005808a00045a08039000200545684003805e2c8a000c04500021af40098003000a00840038238800b00c401c8027002200143808897001a001e2b98b12800b00c401c802700220494015834d06a22b8c030856b003d000e0178b21000300bc0008003161a4f4c017802900261af437f8c5f15922b7416680050c660022002c013043603542b6800e800700040178003165100060008027000e00940928011000a006c7568ec31082204401186a309f9004601d80168003000c00086ef002217e401c800b0032055456340118016006c7568045028e007441d8011155d00760098147112e530c00e40239d5a13f4028931e80430874015401fa72a1a6c34e939a802b007c55c82372a4e00d401691490b62024459c40138cb2004c00480150c661bbc619802f182a05546034015802a1964004863316862aec0108125005e2c9200ac039004d004e32f86610d7a1bbc163804b0bb201340218633006e00541aa801300c600cc53b81390092008c2ba87d510ce13342904015808e010c02585d9002a3ab43198041009d014627684eb01720b6a027c06f2a49010e1708042809b012c16386ef2a4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39068 : (runProg 6 (evenMask 217) (s39068,get4 s39068 0) p39068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z796 78),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1797,(R Z5456 u102 102),Z1797,Z1797⟩,⟨Z2623,(R Z6841 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4864 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1949 u54 54),Z5586,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u120 Z2910 120),Z7044,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4184 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,(R (R Z5131 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2162 u58 58),(R Z5712 u102 102),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3233 u64 64),Z7510,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z586,Z4467,Z586,Z586⟩,⟨Z1598,(R Z5242 u86 86),Z1598,Z1598⟩,⟨(R Z2423 u43 43),Z5845,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7757 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4773 u86 86) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5484 u117 117),Z1829,Z1829⟩,⟨Z2657,(R Z6874 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z3977 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1163 71),(R Z4899 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5612,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7182,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R Z4237 u86 86) u117 117),Z440,Z440⟩,⟨Z1439,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1439,Z1439⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R Z5739 u102 102) u114 114) u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z7548 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z644,(R (R Z4531 u102 102) u114 114),Z644,Z644⟩,⟨Z1640,(R (R (R Z5264 u86 86) u102 102) u117 117),Z1640,Z1640⟩,⟨Z2441,Z6611,Z2441,Z2441⟩,⟨Z3548,(R Z7808 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4808,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1854,(R Z5505 u117 117),Z1854,Z1854⟩,⟨(R u120 Z2697 120),Z6896,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4028 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),(R (R Z5088 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2064 120),(R Z5661 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),(R Z7279 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4338,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1487,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1487,Z1487⟩,⟨Z2296,(R Z5770 u117 117),Z2296,Z2296⟩,⟨Z3378,(R Z7639 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4586,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5292 u86 86) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R Z6744 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z4838 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5535 u102 102),Z1894,Z1894⟩,⟨Z2843,Z6976,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4140 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5108 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5688,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7366 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4392,Z550,Z550⟩,⟨Z1578,(R (R Z5218 u86 86) u117 117),Z1578,Z1578⟩,⟨(R (R Z2344 u110 110) u125 125),Z5821,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,(R Z7695 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z754,(R Z4660 u117 117),Z754,Z754⟩,⟨Z1740,Z5426,Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z800 78),(R (R (R Z4757 u20 20) u84 84) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1814,(R Z5462 u102 102),Z1814,Z1814⟩,⟨Z2637,Z6849,Z2637,Z2637⟩⟩,⟨⟨(R Z191 u84 84),Z3875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1132 7),(R Z4879 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5591,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u118 Z2917 118) 120),(R Z7078 u108 108),(R u120 (R u118 Z2917 118) 120),(R u120 (R u118 Z2917 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4208 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5136 u20 20) u84 84),Z1384,Z1384⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5725 u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3256,(R Z7518 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R Z597 u108 108),Z4475,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1603,(R (R Z5247 u86 86) u102 102),Z1603,Z1603⟩,⟨(R u107 Z2428 107),Z5852,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,(R Z7768 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4778 u86 86) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨Z2661,Z6884,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),(R Z3982 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5059 u20 20) u84 84) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5626 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7198 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4247 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5156 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2253,(R Z5746 u102 102),Z2253,Z2253⟩,⟨Z3337,(R Z7561 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),Z4559,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5270 u86 86),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2451,Z6719,Z2451,Z2451⟩,⟨Z3564,(R Z7814 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z4814,Z935,Z935⟩,⟨Z1863,Z5516,Z1863,Z1863⟩,⟨Z2731,Z6900,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z325 71),Z4042,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5092 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u120 Z2076 120),(R Z5666 u114 114),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z522,Z4344,Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2304,(R (R Z5775 u114 114) u117 117),Z2304,Z2304⟩,⟨Z3385,(R (R Z7648 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4627 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5297 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z6756,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z4844,Z1038,Z1038⟩,⟨(R (R Z1921 u102 102) u117 117),Z5544,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2851,(R Z6988 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4150 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,(R (R Z5113 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2140,(R Z5693 u114 114),Z2140,Z2140⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7446 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z557,Z4414,Z557,Z557⟩,⟨Z1583,(R Z5223 u86 86),Z1583,Z1583⟩,⟨(R u62 Z2351 62),(R Z5826 u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7714 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z778,(R (R Z4679 u114 114) u117 117),Z778,Z778⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5437 u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u121 Z2548 121),(R Z6802 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R (R (R Z4762 u20 20) u84 84) u114 114),Z804,Z804⟩,⟨Z1821,(R Z5467 u114 114),Z1821,Z1821⟩,⟨Z2646,(R Z6859 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z4884,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5598 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z7145,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4216 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1389,Z1389⟩,⟨(R u107 Z2228 107),(R Z5730 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7529 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4491 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,(R (R Z5252 u86 86) u114 114),Z1614,Z1614⟩,⟨(R u107 Z2432 107),(R (R Z5859 u114 114) u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3528,Z7784,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z869 26),(R Z4783 u86 86),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1837,(R Z5494 u114 114),Z1837,Z1837⟩,⟨Z2665,Z6888,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3998,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1177,(R (R (R Z5063 u20 20) u84 84) u86 86),Z1177,Z1177⟩,⟨Z2041,(R (R Z5639 u114 114) u117 117),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z7250 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4252 u86 86),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1461,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨Z2257,Z5761,Z2257,Z2257⟩,⟨Z3352,Z7605,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4565 u114 114),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5275 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,(R Z6727 u108 108),Z2458,Z2458⟩,⟨Z3570,Z7825,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z4820 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1868 u108 108),Z5524,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2741 u54 54),(R Z6949 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4124 u20 20) u84 84) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),Z5671,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7336,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4354 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1557,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1557,Z1557⟩,⟨Z2318,Z5781,Z2318,Z2318⟩,⟨Z3412,Z7655,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z4642,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z5305 u86 86),Z1723,Z1723⟩,⟨(R (R Z2504 u110 110) u128 128),Z6762,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u86 86),(R Z4849 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1928,(R Z5562 u117 117),Z1928,Z1928⟩,⟨(R u120 Z2859 120),Z7003,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1367,(R (R Z5119 u20 20) u84 84),Z1367,Z1367⟩,⟨Z2147,(R Z5698 u117 117),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7461,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4419,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1588,(R (R Z5231 u86 86) u117 117),Z1588,Z1588⟩,⟨(R u62 Z2362 62),(R Z5833 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7736 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z783,(R Z4690 u114 114),Z783,Z783⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),Z6818,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4767 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨Z2651,(R Z6865 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4889 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5606 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z7158,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4226 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R (R Z5734 u102 102) u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,(R Z7542 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z631 78),(R Z4516 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5258 u86 86) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2437,(R Z5871 u117 117),Z2437,Z2437⟩,⟨Z3534,Z7801,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z884 26),Z4803,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1847,(R Z5499 u117 117),Z1847,Z1847⟩,⟨Z2674,Z6892,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5068 u20 20) u84 84) u86 86),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R Z5655 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z7270,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4319,Z493,Z493⟩,⟨(R Z1471 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2261,Z5766,Z2261,Z2261⟩,⟨Z3359,Z7616,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4581,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5287 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z6739,Z2465,Z2465⟩,⟨Z3577,Z7830,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z4830,Z961,Z961⟩,⟨Z1874,Z5530,Z1874,Z1874⟩,⟨Z2836,Z6956,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4135 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5103 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5683 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3079,(R Z7353 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z540,Z4367,Z540,Z540⟩,⟨Z1563,(R Z5212 u86 86),Z1563,Z1563⟩,⟨Z2334,Z5788,Z2334,Z2334⟩,⟨Z3422,Z7665,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R Z4651 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5312 u86 86),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,Z4860,Z1077,Z1077⟩,⟨Z1937,(R Z5577 u117 117),Z1937,Z1937⟩,⟨(R Z2877 u117 117),Z7022,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4171 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R (R Z5126 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2157 u58 58),Z5707,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7504,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z578,Z4450,Z578,Z578⟩,⟨Z1592,(R (R Z5236 u86 86) u102 102),Z1592,Z1592⟩,⟨Z2404,(R (R Z5839 u114 114) u117 117),Z2404,Z2404⟩,⟨Z3498,(R Z7747 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z790,(R Z4715 u117 117),Z790,Z790⟩,⟨(R Z1789 u43 43),(R Z5450 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z797 78),(R (R Z4753 u20 20) u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1799 107),(R Z5457 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2626,(R Z6843 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4866,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z5587 u102 102),Z1977,Z1977⟩,⟨(R u120 Z2911 120),(R Z7049 u108 108),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4187 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1378,Z1378⟩,⟨Z2171,(R (R Z5713 u102 102) u117 117),Z2171,Z2171⟩,⟨(R Z3234 u64 64),(R Z7512 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z589,(R Z4469 u102 102),Z589,Z589⟩,⟨Z1600,(R (R Z5243 u86 86) u117 117),Z1600,Z1600⟩,⟨(R Z2424 u43 43),Z5846,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3506,(R (R Z7759 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4774 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5486,Z1830,Z1830⟩,⟨Z2658,(R Z6878 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z3978 u20 20) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1165 71),(R Z4900 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5613 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4239 u86 86) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5152 u20 20) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5741 u102 102) u114 114),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3327,(R Z7553 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z651,(R Z4534 u102 102),Z651,Z651⟩,⟨Z1649,(R (R Z5266 u86 86) u102 102),Z1649,Z1649⟩,⟨Z2443,Z6713,Z2443,Z2443⟩,⟨Z3550,Z7811,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4809 u117 117),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1856,Z5508,Z1856,Z1856⟩,⟨(R u120 Z2698 120),(R Z6897 u108 108),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5089 u20 20) u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u120 Z2073 120),(R Z5662 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3045 121),(R Z7283 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4339,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5179 u20 20) u84 84) u114 114) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2299,Z5772,Z2299,Z2299⟩,⟨Z3380,Z7641,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4587,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5293 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z6749,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4839,Z969,Z969⟩,⟨Z1897,(R (R Z5536 u102 102) u114 114),Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R Z6978 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4142 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R (R (R Z5109 u20 20) u84 84) u114 114),Z1352,Z1352⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3106,Z7377,Z3106,Z3106⟩⟩,⟨⟨Z551,(R Z4399 u114 114),Z551,Z551⟩,⟨Z1579,(R Z5220 u86 86),Z1579,Z1579⟩,⟨(R (R Z2345 u110 110) u125 125),Z5822,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,Z7705,Z3430,Z3430⟩⟩,⟨⟨Z758,Z4665,Z758,Z758⟩,⟨Z1753,Z5429,Z1753,Z1753⟩,⟨(R u57 Z2524 57),Z6795,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z801,(R (R Z4758 u20 20) u84 84),Z801,Z801⟩,⟨Z1818,(R Z5463 u102 102),Z1818,Z1818⟩,⟨Z2642,(R Z6852 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R Z192 u84 84),Z3876,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1135 7),Z4881,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5592 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z7128 u28 28),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4211 u86 86) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z5137 u20 20) u84 84),Z1385,Z1385⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5726 u102 102) u114 114),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3257,Z7520,Z3257,Z3257⟩⟩,⟨⟨(R Z598 u108 108),Z4484,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1604,(R Z5248 u86 86),Z1604,Z1604⟩,⟨Z2429,(R Z5855 u114 114),Z2429,Z2429⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4779 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5490 u117 117),Z1834,Z1834⟩,⟨Z2662,Z6885,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),(R Z3984 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5060 u20 20) u84 84) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5628 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,(R Z4248 u86 86),Z470,Z470⟩,⟨(R Z1445 u84 84),(R (R Z5165 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2254,(R (R Z5748 u102 102) u117 117),Z2254,Z2254⟩,⟨Z3339,(R Z7563 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z689 78),Z4560,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1657 u128 128),(R (R Z5271 u86 86) u114 114),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z3566,Z7817,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4816,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1865 u108 108),Z5519,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z4046,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5094 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u102 102),Z5667,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3055 121),Z7332,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4346 u114 114),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1499 u125 125),(R (R Z5185 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,(R Z5777 u114 114),Z2310,Z2310⟩,⟨Z3386,(R Z7650 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z4628 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5298 u86 86) u114 114),Z1712,Z1712⟩,⟨Z2489,Z6757,Z2489,Z2489⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4845 u117 117),Z1044,Z1044⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5545 u114 114),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 Z2856 120),Z6990,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4162 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R (R Z5114 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2141,(R (R Z5694 u114 114) u117 117),Z2141,Z2141⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7449 u28 28) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z559,Z4415,Z559,Z559⟩,⟨Z1584,(R (R Z5224 u86 86) u102 102),Z1584,Z1584⟩,⟨(R u62 Z2354 62),(R Z5827 u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,(R Z7733 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z779 u14 14),(R Z4686 u114 114),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1762 u114 114),Z5438,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2564,Z6810,Z2564,Z2564⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,(R (R Z4763 u20 20) u84 84),Z809,Z809⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨Z2647,Z6861,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4885 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z5600 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z7148 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4221 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R (R (R Z5142 u20 20) u84 84) u102 102) u114 114),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z5731 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7535 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5254 u86 86) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z5862 u114 114),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3530,(R Z7787 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z873 26),Z4800,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1838,(R (R Z5495 u114 114) u117 117),Z1838,Z1838⟩,⟨Z2666,Z6889,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z310 7),Z4000,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1182,Z1182⟩,⟨Z2052,(R Z5642 u114 114),Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7253 u28 28) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z481,Z4314,Z481,Z481⟩,⟨Z1464,(R (R Z5170 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2258,(R Z5762 u114 114),Z2258,Z2258⟩,⟨Z3353,(R Z7608 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4567 u114 114),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5276 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩,⟨Z3572,(R Z7827 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z4824,Z943,Z943⟩,⟨(R Z1869 u108 108),Z5525,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2744 u54 54),Z6952,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4130 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5680,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R Z4356 u117 117),Z531,Z531⟩,⟨Z1558,(R (R Z5192 u20 20) u84 84),Z1558,Z1558⟩,⟨Z2319,Z5782,Z2319,Z2319⟩,⟨Z3413,Z7659,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R Z5306 u86 86),Z1724,Z1724⟩,⟨(R (R Z2505 u108 108) u128 128),Z6767,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3614⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z4853 u102 102) u114 114),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1929,(R Z5566 u114 114),Z1929,Z1929⟩,⟨(R u120 Z2860 120),(R Z7005 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1368,Z1368⟩,⟨Z2149,Z5700,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7470 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z573,Z4430,Z573,Z573⟩,⟨Z1589,(R Z5233 u86 86),Z1589,Z1589⟩,⟨(R u62 Z2365 62),(R Z5834 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,(R (R Z7737 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z785 78),(R Z4691 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1771,Z5446,Z1771,Z1771⟩,⟨(R Z2584 u58 58),Z6821,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4770 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5481,Z1826,Z1826⟩,⟨Z2652,Z6867,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4890 u114 114) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5609,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),(R Z7163 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4227 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1426,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1426,Z1426⟩,⟨(R u107 Z2235 107),(R Z5736 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,Z7543,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z632 78),(R Z4524 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5260 u86 86) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6031,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,Z7802,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4805,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨Z2680,Z6893,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),Z4020,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2056 u56 56),(R Z5656 u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,Z4321,Z496,Z496⟩,⟨(R Z1472 u30 30),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2262,Z5767,Z2262,Z2262⟩,⟨Z3372,(R Z7623 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4582,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5288 u86 86) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z6740,Z2467,Z2467⟩,⟨Z3579,(R Z7843 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z4831,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z5531,Z1879,Z1879⟩,⟨Z2839,Z6957,Z2839,Z2839⟩⟩,⟨⟨Z334,(R (R Z4136 u20 20) u84 84),Z334,Z334⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5104 u20 20) u84 84) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5685,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7356 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4370,Z546,Z546⟩,⟨Z1566,(R Z5214 u86 86),Z1566,Z1566⟩,⟨Z2336,(R Z5817 u114 114),Z2336,Z2336⟩,⟨Z3424,(R Z7669 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4652 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,Z5419,Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6785,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,⟨Z1079,Z4861,Z1079,Z1079⟩,⟨Z1939,Z5580,Z1939,Z1939⟩,⟨(R u120 (R u118 Z2905 118) 120),(R Z7023 u108 108),(R u120 (R u118 Z2905 118) 120),(R u120 (R u118 Z2905 118) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4172 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1373,Z1373⟩,⟨(R Z2159 u58 58),(R Z5709 u102 102),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3211,Z7505,Z3211,Z3211⟩⟩,⟨⟨Z580,Z4462,Z580,Z580⟩,⟨Z1594,(R Z5237 u86 86),Z1594,Z1594⟩,⟨Z2405,(R Z5841 u114 114),Z2405,Z2405⟩,⟨Z3500,(R Z7749 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z791,(R Z4716 u117 117),Z791,Z791⟩,⟨(R Z1790 u43 43),Z5452,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2618,Z6832,Z2618,Z2618⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z798 78),(R (R Z4754 u20 20) u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1805 107),(R (R Z5458 u102 102) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2631,(R (R Z6844 u28 28) u108 108),Z2631,Z2631⟩⟩,⟨⟨Z189,Z3873,Z189,Z189⟩,⟨(R (R Z1101 u30 30) u54 54),Z4867,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),(R Z7072 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z386,(R Z4194 u86 86),Z386,Z386⟩,⟨Z1379,(R (R Z5133 u20 20) u84 84),Z1379,Z1379⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5715 u102 102),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z7515,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4472 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1601,(R Z5245 u86 86),Z1601,Z1601⟩,⟨(R Z2426 u43 43),(R Z5848 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,(R (R Z7764 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4776 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5487,Z1831,Z1831⟩,⟨Z2659,(R Z6879 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z3979 u20 20) u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1167 71),Z4903,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7193,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4240 u86 86) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5742 u102 102) u114 114),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3328,(R Z7557 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4539 u102 102) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5267 u86 86) u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u107 Z2444 107),Z6716,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3551,(R Z7812 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z4812,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨Z2700,Z6898,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z322 71),(R Z4034 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z5090 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2074,Z5664,Z2074,Z2074⟩,⟨(R u121 Z3046 121),Z7295,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4340,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5181 u20 20) u84 84) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2300,Z5773,Z2300,Z2300⟩,⟨Z3382,(R Z7644 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5294 u86 86) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2478 u64 64),(R Z6754 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4842,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5540 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2849 u56 56),Z6980,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4144 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R (R Z5110 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z5691,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7404,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z553,(R Z4407 u117 117),Z553,Z553⟩,⟨Z1580,(R Z5221 u86 86),Z1580,Z1580⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5823 u114 114),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3433,(R Z7708 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z768,Z4670,Z768,Z768⟩,⟨(R (R Z1759 u102 102) u114 114),Z5431,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u57 Z2525 57),Z6798,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,(R (R Z4760 u20 20) u84 84),Z802,Z802⟩,⟨Z1819,Z5465,Z1819,Z1819⟩,⟨Z2643,Z6856,Z2643,Z2643⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R u7 Z1137 7),Z4882,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2923 120),Z7139,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4214 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1387,Z1387⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5727 u102 102),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7526 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1605,(R Z5250 u86 86),Z1605,Z1605⟩,⟨Z2430,(R Z5856 u114 114),Z2430,Z2430⟩,⟨Z3525,(R Z7772 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4780 u86 86) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z5492,Z1835,Z1835⟩,⟨Z2663,Z6886,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3990,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5061 u20 20) u84 84) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7241,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4250 u86 86),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5166 u20 20) u84 84) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2255,(R (R Z5749 u102 102) u117 117),Z2255,Z2255⟩,⟨Z3341,(R Z7584 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4562,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5272 u86 86),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2455,Z6723,Z2455,Z2455⟩,⟨Z3568,(R Z7823 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4818,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1866 u108 108),(R Z5521 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2738,Z6926,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4122 u20 20) u84 84) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z5668 u117 117),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7333 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z525,(R Z4348 u114 114),Z525,Z525⟩,⟨Z1553,(R (R Z5186 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2313,(R Z5778 u114 114),Z2313,Z2313⟩,⟨Z3388,Z7652,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4630,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R (R Z5302 u86 86) u114 114),Z1713,Z1713⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6759,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4847,Z1046,Z1046⟩,⟨(R Z1923 u117 117),Z5559,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2857 120),(R Z6992 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4163 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),(R (R Z5115 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2143,(R Z5696 u114 114),Z2143,Z2143⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7455,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z561,Z4416,Z561,Z561⟩,⟨Z1585,(R Z5225 u86 86),Z1585,Z1585⟩,⟨(R u62 Z2356 62),(R Z5828 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7734 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z780 u14 14),(R Z4687 u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5439 u117 117),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2576,Z6811,Z2576,Z2576⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z4764 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1823,(R Z5469 u117 117),Z1823,Z1823⟩,⟨Z2648,Z6862,Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z4887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5601 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z7153,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4222 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R (R Z5732 u102 102) u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3263 u125 125),Z7539,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4514 u102 102),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5256 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z5864 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3531,Z7798,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u26 Z881 26),Z4801,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1839,(R Z5497 u114 114),Z1839,Z1839⟩,⟨Z2668,Z6890,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R Z4006 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,(R (R (R Z5066 u20 20) u84 84) u86 86),Z1184,Z1184⟩,⟨(R Z2053 u56 56),Z5646,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,(R Z7261 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z484 78),Z4316,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1469 u30 30),(R (R Z5171 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2259,Z5763,Z2259,Z2259⟩,⟨Z3355,Z7613,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4575 u117 117),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u1 Z1668 1),(R Z5285 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,Z6733,Z2461,Z2461⟩,⟨Z3574,(R Z7828 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,Z4826,Z956,Z956⟩,⟨(R Z1870 u108 108),(R Z5526 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2745,Z6953,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4131 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2105 u43 43),(R Z5681 u114 114),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7338,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4362,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,(R Z5210 u86 86),Z1560,Z1560⟩,⟨Z2320,(R Z5784 u117 117),Z2320,Z2320⟩,⟨Z3415,Z7660,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4646,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1725,(R (R Z5308 u86 86) u117 117),Z1725,Z1725⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6772,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z4854 u102 102),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z1931,(R (R Z5573 u114 114) u117 117),Z1931,Z1931⟩,⟨Z2868,Z7010,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4169 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R (R Z5122 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2151,(R Z5703 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7497 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z575,Z4439,Z575,Z575⟩,⟨Z1590,(R Z5234 u86 86),Z1590,Z1590⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3471,(R Z7742 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z787 78),Z4706,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1787 u43 43),Z5447,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6822,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4771 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5482 u114 114),Z1827,Z1827⟩,⟨Z2655,Z6868,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4893 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z7172,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4228 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5149 u20 20) u84 84),Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5737 u102 102),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,Z7544,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z635 78),(R Z4528 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1637,(R (R Z5261 u86 86) u102 102),Z1637,Z1637⟩,⟨(R u107 Z2439 107),(R Z6363 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,(R Z7804 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z4806,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1850,Z5502,Z1850,Z1850⟩,⟨(R (R Z2689 u20 20) u56 56),Z6894,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4022,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5071 u20 20) u84 84) u86 86),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2061,(R (R Z5657 u102 102) u114 114),Z2061,Z2061⟩,⟨(R u57 Z3029 57),(R Z7274 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,Z4330,Z499,Z499⟩,⟨Z1484,(R (R Z5176 u20 20) u84 84),Z1484,Z1484⟩,⟨(R Z2266 u43 43),(R Z5768 u114 114),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3373,(R Z7629 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z4583,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5290 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z6741,Z2469,Z2469⟩,⟨Z3589,(R Z7844 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z4834 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R Z5532 u102 102),Z1885,Z1885⟩,⟨Z2840,(R Z6972 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4138 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5105 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z5686,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7358 u28 28) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4371,Z547,Z547⟩,⟨Z1569,(R Z5215 u86 86),Z1569,Z1569⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3425,Z7676,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4658 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5420 u102 102),Z1734,Z1734⟩,⟨(R u57 Z2515 57),Z6786,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3633⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨Z1082,(R Z4862 u114 114),Z1082,Z1082⟩,⟨(R Z1945 u54 54),(R Z5582 u117 117),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7038,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,(R (R Z5128 u20 20) u84 84),Z1374,Z1374⟩,⟨(R Z2160 u58 58),(R Z5710 u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,Z7506,Z3231,Z3231⟩⟩,⟨⟨Z583,Z4464,Z583,Z583⟩,⟨Z1595,(R Z5239 u86 86),Z1595,Z1595⟩,⟨Z2411,(R Z5842 u114 114),Z2411,Z2411⟩,⟨Z3501,(R (R Z7750 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4719 u117 117),Z794,Z794⟩,⟨(R Z1791 u43 43),Z5453,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,(R Z6835 u108 108),Z2619,Z2619⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z799 78),(R (R Z4756 u20 20) u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 Z1808 107),(R (R Z5460 u102 102) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,(R Z6846 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z4877 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5590,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u118 Z2916 118) 120),Z7075,(R u120 (R u118 Z2916 118) 120),(R u120 (R u118 Z2916 118) 120)⟩⟩,⟨⟨Z387,(R Z4196 u86 86),Z387,Z387⟩,⟨Z1381,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1381,Z1381⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5716 u102 102),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3254,Z7516,Z3254,Z3254⟩⟩,⟨⟨(R Z595 u108 108),Z4474,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1602,(R Z5246 u86 86),Z1602,Z1602⟩,⟨(R Z2427 u43 43),(R Z5849 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,(R (R Z7765 u28 28) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3755,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4777 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5488 u114 114),Z1832,Z1832⟩,⟨Z2660,(R Z6880 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3980 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5616,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4246 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1443 u90 90),(R (R Z5155 u20 20) u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2241 107),(R Z5745 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3333,Z7558,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z680 78),(R Z4546 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5269 u86 86),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u107 Z2446 107),Z6717,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3563,(R Z7813 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z4813,Z917,Z917⟩,⟨Z1860,(R Z5515 u114 114),Z1860,Z1860⟩,⟨(R u120 Z2709 120),Z6899,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4036 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2075 120),Z5665,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7320,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4343,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5182 u20 20) u84 84) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2302,(R Z5774 u114 114),Z2302,Z2302⟩,⟨Z3384,(R Z7646 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4625 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5296 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z6755,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z4843 u114 114),Z1032,Z1032⟩,⟨(R (R Z1920 u102 102) u117 117),Z5543,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2850 u56 56),(R Z6982 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1358,Z1358⟩,⟨Z2136,Z5692,Z2136,Z2136⟩,⟨(R (R Z3119 u122 122) u128 128),Z7416,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z555,(R Z4408 u117 117),Z555,Z555⟩,⟨Z1581,(R Z5222 u86 86),Z1581,Z1581⟩,⟨(R Z2347 u125 125),(R (R Z5824 u114 114) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7713,Z3441,Z3441⟩⟩,⟨⟨Z777,Z4671,Z777,Z777⟩,⟨(R Z1760 u102 102),(R Z5432 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2547 121),Z6799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z803,(R (R Z4761 u20 20) u84 84),Z803,Z803⟩,⟨Z1820,Z5466,Z1820,Z1820⟩,⟨Z2645,Z6858,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4883 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5597,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z7141 u108 108),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4215 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R (R Z5728 u102 102) u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7527 u28 28) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4489 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1606,(R Z5251 u86 86),Z1606,Z1606⟩,⟨Z2431,(R (R Z5858 u114 114) u117 117),Z2431,Z2431⟩,⟨Z3527,Z7777,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z4782 u86 86),Z859,Z859⟩,⟨Z1836,Z5493,Z1836,Z1836⟩,⟨Z2664,Z6887,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),Z3992,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5062 u20 20) u84 84) u86 86) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2032,Z5636,Z2032,Z2032⟩,⟨(R u121 Z2962 121),(R Z7248 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4251 u86 86),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1447,(R (R Z5167 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2256,(R Z5752 u102 102),Z2256,Z2256⟩,⟨Z3351,(R (R Z7593 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4564,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1659,(R (R Z5273 u86 86) u117 117),Z1659,Z1659⟩,⟨Z2456,Z6724,Z2456,Z2456⟩,⟨Z3569,Z7824,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4819,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨(R Z2740 u54 54),Z6939,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4123 u20 20) u84 84) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),Z7335,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4350,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1554,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1554,Z1554⟩,⟨Z2316,(R Z5779 u117 117),Z2316,Z2316⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4632,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R (R Z5303 u86 86) u117 117),Z1720,Z1720⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6760 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨Z1049,Z4848,Z1049,Z1049⟩,⟨Z1925,(R Z5560 u114 114),Z1925,Z1925⟩,⟨(R u120 Z2858 120),(R (R Z6997 u28 28) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R Z5117 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,(R Z5697 u114 114),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7457 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z564,Z4418,Z564,Z564⟩,⟨Z1586,(R Z5227 u86 86),Z1586,Z1586⟩,⟨(R u62 Z2360 62),Z5830,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,(R Z7735 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z782 u14 14),(R Z4688 u114 114),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5443 u102 102),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6814 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4766 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨Z2649,Z6864,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z4888,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R (R Z5602 u102 102) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z7154 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4224 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z5733 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3318,Z7541,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z629 78),(R Z4515 u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5257 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,(R Z5865 u117 117),Z2435,Z2435⟩,⟨Z3533,(R Z7799 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z882 26),(R Z4802 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1845,(R Z5498 u114 114),Z1845,Z1845⟩,⟨Z2669,(R Z6891 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),Z4010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5067 u20 20) u84 84) u86 86) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u56 56),(R Z5653 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),Z7267,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4318,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1470 u30 30),(R (R (R Z5172 u20 20) u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2260,(R Z5764 u117 117),Z2260,Z2260⟩,⟨Z3357,(R Z7614 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4576 u117 117),Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R Z5286 u86 86) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z6738 u28 28),Z2463,Z2463⟩,⟨Z3575,(R Z7829 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z4828,Z958,Z958⟩,⟨Z1871,(R Z5528 u117 117),Z1871,Z1871⟩,⟨Z2825,(R Z6955 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4132 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R (R Z5102 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5682,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z538 107),Z4366,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1562,(R (R Z5211 u86 86) u102 102),Z1562,Z1562⟩,⟨Z2332,(R Z5785 u117 117),Z2332,Z2332⟩,⟨Z3417,(R Z7663 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R Z4650 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5309 u86 86) u117 117),Z1726,Z1726⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,Z3616⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z4857 u102 102),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z1935,(R Z5576 u114 114),Z1935,Z1935⟩,⟨Z2869,(R Z7012 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4170 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R (R Z5125 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2154,(R Z5704 u117 117),Z2154,Z2154⟩,⟨(R u62 Z3182 62),(R Z7502 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z577,Z4443,Z577,Z577⟩,⟨Z1591,(R Z5235 u86 86),Z1591,Z1591⟩,⟨Z2403,(R Z5838 u114 114),Z2403,Z2403⟩,⟨Z3472,(R (R Z7744 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z788 78),(R Z4714 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1788,(R Z5448 u114 114),Z1788,Z1788⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6825 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4772 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5483,Z1828,Z1828⟩,⟨Z2656,(R Z6870 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z247,Z3895,Z247,Z247⟩,⟨(R u71 Z1161 71),Z4897,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z5611 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7176,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R (R Z4232 u86 86) u114 114),Z436,Z436⟩,⟨Z1430,(R (R Z5150 u20 20) u84 84),Z1430,Z1430⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5738 u102 102) u114 114),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3325,Z7545,Z3325,Z3325⟩⟩,⟨⟨Z641,(R (R Z4530 u102 102) u114 114),Z641,Z641⟩,⟨Z1638,(R (R Z5263 u86 86) u102 102),Z1638,Z1638⟩,⟨(R u107 Z2440 107),Z6371,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,Z7806,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4807 u114 114),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1851,(R Z5504 u117 117),Z1851,Z1851⟩,⟨(R (R Z2691 u20 20) u56 56),Z6895,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4027 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5072 u20 20) u84 84) u86 86),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),(R (R Z5659 u102 102) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),Z7276,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4332,Z514,Z514⟩,⟨Z1485,(R (R Z5177 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4585,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5291 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6743,Z2472,Z2472⟩,⟨Z3591,(R Z7845 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4837,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5534 u102 102),Z1893,Z1893⟩,⟨Z2842,Z6973,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4139 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5107 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5687 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7364,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4379 u102 102),Z548,Z548⟩,⟨Z1574,(R (R Z5216 u86 86) u114 114),Z1574,Z1574⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5819 u117 117),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,(R (R Z7693 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z4659 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z5425 u114 114),Z1735,Z1735⟩,⟨(R u57 Z2516 57),(R Z6789 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3635⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,⟨Z1088,Z4863,Z1088,Z1088⟩,⟨(R Z1948 u54 54),(R Z5583 u117 117),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u120 (R u118 Z2908 118) 120),(R Z7043 u28 28),(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4182 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,(R (R Z5130 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2161 u58 58),(R (R Z5711 u102 102) u114 114),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3232 u64 64),(R Z7508 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z584,Z4466,Z584,Z584⟩,⟨Z1597,(R Z5240 u86 86),Z1597,Z1597⟩,⟨Z2417,(R Z5843 u117 117),Z2417,Z2417⟩,⟨Z3503,(R (R Z7755 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z795 78),Z4730,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u107 Z1796 107),(R Z5454 u102 102),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2620,(R Z6839 u28 28),Z2620,Z2620⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39068 ok39068)
